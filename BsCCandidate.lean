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

/-- `BS-C` satisfies `Rust.Exportable` unconditionally for any `.ofFExpr` row program `rowF`. -/
theorem bsC_exportable (rowF : Nat → FExpr F × FExpr F × FExpr F × FExpr F) :
    Rust.Exportable (candidate rowF).compiled := by
  unfold Rust.Exportable
  change Rust.exportable ((Configured.publish (bsCMain rowF)).operations 0) = true
  exact exportable_publish (bsCMain rowF) 0 (bsCAllOps_exportable rowF)

/-- Compiled BS-C source for `(candidate rowF).program` (independent of `rowF`). -/
def bsCCandidateSource : Keygen.CS :=
  Backend.compile (⟨fun counts => ((), (configureBsCWithConfig.plan counts).2)⟩ : Configure F Unit)

theorem bsCCandidateSource_lookups_empty : bsCCandidateSource.lookups = #[] := by decide +kernel
theorem bsCCandidateSource_gates_owned :
    bsCCandidateSource.gates.all (fun g => g.rows = false) = true := by decide +kernel

private theorem rowsHold_of_source (src : Keygen.CS) (ops : Operations F) (k : Nat)
    (env : ProverEnvironment F)
    (hGates : src.gates.all (fun g => g.rows = false) = true)
    (hLookups : src.lookups = #[]) :
    Midnight.Chips.CertifiedCircuit.RowGatesHold src ops k env.toEnvironment ∧
      Midnight.Chips.CertifiedCircuit.RowLookupsHold src ops k env.toEnvironment :=
  ⟨Midnight.Chips.CertifiedCircuit.RowGatesHold.of_owned hGates ops k env.toEnvironment,
   Midnight.Chips.CertifiedCircuit.RowLookupsHold.of_stated (by simp [hLookups]) ops k env.toEnvironment⟩

attribute [local irreducible] bsCMain bsCAllOps bsCStepBody bsCMsgOps in
theorem bsC_rowsHold (rowF : Nat → FExpr F × FExpr F × FExpr F × FExpr F) :
    Rust.RowsHold (candidate rowF).compiled := by
  intro env _ _ _ _ _
  exact rowsHold_of_source bsCCandidateSource
    (Rust.operations (candidate rowF).compiled)
    (candidate rowF).compiled.k env
    bsCCandidateSource_gates_owned bsCCandidateSource_lookups_empty

end Solution.MidnightSHA256Pareto.BsCCandidate
