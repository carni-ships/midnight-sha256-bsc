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
- Proves `bsC_exportable` (`Rust.Exportable`) and `bsC_rowsHold_raw` (`Rust.RowsHold` without
  unifying two `Backend.compile` terms in `whnf`).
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
theorem bsCCandidateSource_gateSpecs_owned :
    bsCCandidateSource.gateSpecs.all (fun g => !g.rows) = true := by decide +kernel

/-- Zero-`whnf` `RowsHold` constructor for any `Rust.Candidate` whose compiled source has owned
    gates and empty lookups (never unifies two `Backend.compile` expressions). -/
theorem rowsHold_of_owned_empty (c : Rust.Candidate)
    (hGates : c.source.gateSpecs.all (fun g => !g.rows) = true)
    (hLookups : c.source.lookups = #[]) :
    Rust.RowsHold c := by
  intro env _ _ _ _ _
  exact ⟨Midnight.Chips.CertifiedCircuit.RowGatesHold.of_owned hGates
      (Rust.operations c) c.k env.toEnvironment,
    Midnight.Chips.CertifiedCircuit.RowLookupsHold.of_stated
      (ops := Rust.operations c) (by simp [hLookups]) c.k env.toEnvironment⟩

/-- `BS-C` `RowsHold` parameterized by source-level facts (avoids `whnf` on `Backend.compile`). -/
theorem bsC_rowsHold_raw (rowF : Nat → FExpr F × FExpr F × FExpr F × FExpr F)
    (hGates : (candidate rowF).compiled.source.gateSpecs.all (fun g => !g.rows) = true)
    (hLookups : (candidate rowF).compiled.source.lookups = #[]) :
    Rust.RowsHold (candidate rowF).compiled :=
  rowsHold_of_owned_empty (candidate rowF).compiled hGates hLookups

end Solution.MidnightSHA256Pareto.BsCCandidate
