import Challenge.MidnightSHA256Pareto.Configured
import Solution.MidnightSHA256Pareto.BsCSynth
import Solution.MidnightSHA256Pareto.BsCMain
import Solution.MidnightSHA256Pareto.BsCCandidate
import Solution.MidnightSHA256Pareto.BsCShapes

/-! # BS-C Concrete 1,984-Row `.ofFExpr` Witness Programs (`BsCWitness`)

Defines the exportable `.ofFExpr` witness programs for all `1,984` active rows (`62 × 32`,
rounds `2..63`) across the 4 advice columns `aC` (`⟨0⟩`), `eC` (`⟨1⟩`), `wC` (`⟨2⟩`),
and `accC` (`⟨3⟩`), using `FExpr.hintGet` (already verified exportable in `BsCSynth.lean`):
- Zero `.native` closures — every advice cell in `bsCAllOps bsCRowF` is exportable.
- Instantiates `bsCConcreteCandidate := candidate bsCRowF`.
- Discharges `bsCConcrete_exportable`, `bsCConcrete_rowsHold`, `bsCConcrete_regionCount`,
  and `bsCConcrete_stepBody_length`.
-/

namespace Solution.MidnightSHA256Pareto.BsCWitness
open Halo2 Midnight Challenge.MidnightSHA256Pareto
open Solution.MidnightSHA256Pareto.BsCSynth
open Solution.MidnightSHA256Pareto.BsCMain
open Solution.MidnightSHA256Pareto.BsCCandidate
open Solution.MidnightSHA256Pareto.BsCShapes

/-- Hint keys for the 4 BS-C bit-serial advice columns across the `1,984` active rows. -/
def bsCAHintKey : String := "midnight.sha256.bsc.a"
def bsCEHintKey : String := "midnight.sha256.bsc.e"
def bsCWHintKey : String := "midnight.sha256.bsc.w"
def bsCAccHintKey : String := "midnight.sha256.bsc.acc"

/-- Bounded row index `Fin bsCActiveRows` for `FExpr.hintGet`. -/
def bsCRowIdx (r : Nat) : Fin bsCActiveRows :=
  ⟨r % bsCActiveRows, Nat.mod_lt r (by decide)⟩

/-- Per-row `.ofFExpr` witness program for `aC` (`⟨0⟩`). -/
def bsCAExpr (r : Nat) : FExpr F :=
  .hintGet bsCAHintKey bsCActiveRows (.const 0) (bsCRowIdx r)

/-- Per-row `.ofFExpr` witness program for `eC` (`⟨1⟩`). -/
def bsCEExpr (r : Nat) : FExpr F :=
  .hintGet bsCEHintKey bsCActiveRows (.const 0) (bsCRowIdx r)

/-- Per-row `.ofFExpr` witness program for `wC` (`⟨2⟩`). -/
def bsCWExpr (r : Nat) : FExpr F :=
  .hintGet bsCWHintKey bsCActiveRows (.const 0) (bsCRowIdx r)

/-- Per-row `.ofFExpr` witness program for `accC` (`⟨3⟩`, 101-bit packed Horner accumulator). -/
def bsCAccExpr (r : Nat) : FExpr F :=
  .hintGet bsCAccHintKey bsCActiveRows (.const 0) (bsCRowIdx r)

/-- Combined 4-column per-row `.ofFExpr` witness program generator. -/
def bsCRowF (r : Nat) : FExpr F × FExpr F × FExpr F × FExpr F :=
  (bsCAExpr r, bsCEExpr r, bsCWExpr r, bsCAccExpr r)

/-- Concrete `BS-C` configured candidate (`k = 11`, `planner = .simple`). -/
abbrev bsCConcreteCandidate : Configured.Candidate :=
  candidate bsCRowF

/-- Exact region count of the concrete `BS-C` circuit: 24 message regions + 1 `step_packed` region. -/
theorem bsCConcrete_regionCount : (bsCAllOps bsCRowF).length = 25 :=
  bsCAllOps_regionCount bsCRowF

/-- Exact operation count of the concrete `1,984`-row `step_packed` region body: `11,904`. -/
theorem bsCConcrete_stepBody_length : (bsCStepBody bsCActiveRows bsCRowF).length = 11904 :=
  bsCStepBody_active_length bsCRowF

/-- Concrete `BS-C` circuit is `Rust.Exportable` (zero `.native` closures). -/
theorem bsCConcrete_exportable : Rust.Exportable bsCConcreteCandidate.compiled :=
  bsC_exportable bsCRowF

/-- Concrete `BS-C` circuit satisfies `Rust.RowsHold` given source-level gate/lookup facts. -/
theorem bsCConcrete_rowsHold
    (hGates : bsCConcreteCandidate.compiled.source.gateSpecs.all (fun g => !g.rows) = true)
    (hLookups : bsCConcreteCandidate.compiled.source.lookups = #[]) :
    Rust.RowsHold bsCConcreteCandidate.compiled :=
  bsC_rowsHold_raw bsCRowF hGates hLookups

/-- Exact vertical row budget check: `24 + 1984 = 2008 ≤ 2037`. -/
theorem bsCConcrete_rows_fit : bsCMsgOps.length + bsCActiveRows ≤ bsCUsableRows :=
  bsCMsgOps_plus_active_fits

end Solution.MidnightSHA256Pareto.BsCWitness
