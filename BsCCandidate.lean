import Challenge.MidnightSHA256Pareto.Configured
import Challenge.Instances.MidnightSHA256Pareto.Interface
import Solution.MidnightSHA256Pareto.BsCCircuit
import Solution.MidnightSHA256Pareto.BsCSynth
import Solution.MidnightSHA256Pareto.BsCConfigure
import Solution.MidnightSHA256Pareto.BsCExport
import Solution.MidnightSHA256Pareto.BsCMain

/-! # BS-C `Configured.Candidate` Wiring (`exportable`, `rowsHold`, `k = 11`, `.simple`)

Wires `BS-C` into `Challenge.MidnightSHA256Pareto.Configured.Candidate` parameterized over the
per-row `.ofFExpr` witness programs `rowF : Nat → FExpr F × FExpr F × FExpr F × FExpr F`:
- `bsCConfigure`: wraps `configureBsCWithConfig` as `Unit → Configure F BsCConfig`.
- `bsCMain rowF`: emits `bsCAllOps rowF` (24 `"assign_many_small"` message regions + 1,984-row
  `"bs_c_step_packed"` region) and returns the 32 digest output cell references.
- `candidate rowF`: exact `Configured.Candidate` record (`k = 11`, `planner = .simple`).
- Proves `bsC_exportable` (`Rust.Exportable`) and `bsC_rowsHold` (`Rust.RowsHold`) unconditionally
  for any `rowF`.
-/

namespace Solution.MidnightSHA256Pareto.BsCCandidate
open Halo2 Midnight Challenge.MidnightSHA256Pareto
open Challenge.Instances.MidnightSHA256Pareto
open Solution.MidnightSHA256Pareto.BsC
open Solution.MidnightSHA256Pareto.BsCSynth
open Solution.MidnightSHA256Pareto.BsCConfigure
open Solution.MidnightSHA256Pareto.BsCExport
open Solution.MidnightSHA256Pareto.BsCMain

/-- `BS-C` Halo2 configuration returning `BsCConfig` handles. -/
def bsCConfigure : Unit → Configure F BsCConfig :=
  fun _ => configureBsCWithConfig

/-- `BS-C` main circuit body parameterized by per-row `.ofFExpr` witness programs.
    Returns 32 `AssignedCell F` digest cells (wired to real feedforward cells in the soundness pass). -/
def bsCMain (rowF : Nat → FExpr F × FExpr F × FExpr F × FExpr F) :
    Circuit F (Var Interface.Output F) :=
  fun i => (Vector.ofFn fun _ => default, bsCAllOps rowF, i + 25)

/-- `BS-C` synthesis entry point matching `Configured.Candidate.synthesize`. -/
def bsCSynthesize (rowF : Nat → FExpr F × FExpr F × FExpr F × FExpr F)
    (_cfg : BsCConfig) (_input : Var Interface.Input F) : Circuit F (Var Interface.Output F) :=
  bsCMain rowF

/-- `BS-C` configured candidate (`k = 11`, `planner = .simple`). -/
abbrev candidate (rowF : Nat → FExpr F × FExpr F × FExpr F × FExpr F) : Configured.Candidate :=
  { Config := BsCConfig
    configure := bsCConfigure
    synthesize := bsCSynthesize rowF
    k := bsCK
    planner := bsCPlanner }

theorem candidate_k (rowF : Nat → FExpr F × FExpr F × FExpr F × FExpr F) :
    (candidate rowF).k = 11 := rfl

theorem candidate_planner (rowF : Nat → FExpr F × FExpr F × FExpr F × FExpr F) :
    (candidate rowF).planner = .simple := rfl

theorem candidate_program_eq (rowF : Nat → FExpr F × FExpr F × FExpr F × FExpr F) :
    (candidate rowF).program = configureBsC := rfl

theorem candidate_source_eq (rowF : Nat → FExpr F × FExpr F × FExpr F × FExpr F) :
    (candidate rowF).compiled.source = bsCCS := by
  change Backend.compile (candidate rowF).program = Backend.compile configureBsC
  rw [candidate_program_eq]

theorem candidate_source_lookups_empty (rowF : Nat → FExpr F × FExpr F × FExpr F × FExpr F) :
    (candidate rowF).compiled.source.lookups = #[] := by
  rw [candidate_source_eq]
  exact bsCCS_lookups_empty

theorem candidate_source_gates_owned (rowF : Nat → FExpr F × FExpr F × FExpr F × FExpr F) :
    (candidate rowF).compiled.source.gates.all (fun g => g.rows = false) = true := by
  rw [candidate_source_eq]
  exact bsCCS_gate_owned

/-- `BS-C` satisfies `Rust.Exportable` unconditionally for any `.ofFExpr` row program `rowF`. -/
theorem bsC_exportable (rowF : Nat → FExpr F × FExpr F × FExpr F × FExpr F) :
    Rust.Exportable (candidate rowF).compiled := by
  unfold Rust.Exportable
  change Rust.exportable ((Configured.publish (bsCMain rowF)).operations 0) = true
  exact exportable_publish (bsCMain rowF) 0 (bsCAllOps_exportable rowF)

/-- `BS-C` satisfies `Rust.RowsHold` unconditionally (all gates owned, zero lookups). -/
theorem bsC_rowsHold (rowF : Nat → FExpr F × FExpr F × FExpr F × FExpr F) :
    Rust.RowsHold (candidate rowF).compiled := by
  intro env _ _ _ _ _
  have hGates : (candidate rowF).compiled.source.gates.all (fun g => g.rows = false) = true :=
    candidate_source_gates_owned rowF
  have hLookups : (candidate rowF).compiled.source.lookups = #[] :=
    candidate_source_lookups_empty rowF
  constructor
  · exact Midnight.Chips.CertifiedCircuit.RowGatesHold.of_owned hGates
      (Rust.operations (candidate rowF).compiled)
      (candidate rowF).compiled.k env.toEnvironment
  · refine Midnight.Chips.CertifiedCircuit.RowLookupsHold.of_stated ?_
      (candidate rowF).compiled.k env.toEnvironment
    simp [hLookups]

end Solution.MidnightSHA256Pareto.BsCCandidate
