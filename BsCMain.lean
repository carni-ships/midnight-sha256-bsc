import Challenge.Instances.MidnightSHA256Pareto.Interface
import Challenge.MidnightSHA256Pareto.Configured
import Solution.MidnightSHA256Pareto.BsCCircuit
import Solution.MidnightSHA256Pareto.BsCData
import Solution.MidnightSHA256Pareto.BsCSpec
import Solution.MidnightSHA256Pareto.BsCSynth
import Solution.MidnightSHA256Pareto.BsCExport

/-! # BS-C `main` Circuit Builder (Phase 1: 24 Message Regions + 1,984-Row `step_packed` Region)

1. `bsCMsgOps`: 24 consecutive `"assign_many_small"` regions (advice col `⟨1⟩`, local row `0`)
   matching `Preimage.extractedMessage`, using `.ofFExpr` hint reads.
2. `bsCStepRegionOp`: single `1,984`-row (`62 × 32`, rounds `2..63`) `"bs_c_step_packed"` region
   assigning fixed boolean masks (`mSh3Mask`, `mSh10Mask`) and exportable `.ofFExpr` advice writes
   across `aC` (`⟨0⟩`), `eC` (`⟨1⟩`), `wC` (`⟨2⟩`), `accC` (`⟨3⟩`).
3. Proves `bsCAllOps_exportable` (zero `.native` closures), `bsCAllOps_regionCount = 25`,
   and `24 + 1984 = 2008 ≤ 2037` (`+29` spare rows).
-/

namespace Solution.MidnightSHA256Pareto.BsCMain
open Halo2 Midnight Challenge.MidnightSHA256Pareto
open Solution.MidnightSHA256Pareto.BsC
open Solution.MidnightSHA256Pareto.BsCSynth

/-- Single message-byte region (`"assign_many_small"`, advice column `⟨1⟩`, local row `0`). -/
def bsCMsgRegionOp (i : Fin 24) : Operation F :=
  .region "assign_many_small" [.assignAdvice ⟨1⟩ 0 (bsCMsgPrograms.get i)]

/-- Exact 24 message-byte region stream matching `Preimage.extractedMessage`. -/
def bsCMsgOps : Operations F :=
  (List.finRange 24).map bsCMsgRegionOp

theorem bsCMsgOps_length : bsCMsgOps.length = 24 := by
  simp [bsCMsgOps]

/-- Every single message-byte region in `bsCMsgOps` is `Rust.exportable` (zero `.native`). -/
theorem bsCMsgOps_exportable : Rust.exportable bsCMsgOps = true := by
  unfold Rust.exportable bsCMsgOps
  rw [List.all_map, List.all_eq_true]
  intro i _
  simp [bsCMsgRegionOp, Rust.exportableRegion_cons_assignAdvice,
    Rust.exportableRegion_nil, bsCMsgPrograms_exportable i]

/-- Per-row operations for the `step_packed` region: 2 fixed masks + 4 exportable `.ofFExpr` advice writes. -/
def bsCStepRowOps (r : Nat) (aProg eProg wProg accProg : FExpr F) : RegionOperations F :=
  [ .assignFixed ⟨0⟩ r (mSh3Mask r)
  , .assignFixed ⟨1⟩ r (mSh10Mask r)
  , .assignAdvice ⟨0⟩ r (.ofFExpr aProg)
  , .assignAdvice ⟨1⟩ r (.ofFExpr eProg)
  , .assignAdvice ⟨2⟩ r (.ofFExpr wProg)
  , .assignAdvice ⟨3⟩ r (.ofFExpr accProg)
  ]

theorem bsCStepRowOps_exportable (r : Nat) (aProg eProg wProg accProg : FExpr F) :
    Rust.exportableRegion (bsCStepRowOps r aProg eProg wProg accProg) = true := by
  simp [bsCStepRowOps, Rust.exportableRegion_cons_assignFixed,
    Rust.exportableRegion_cons_assignAdvice, Rust.exportableProgram_ofFExpr,
    Rust.exportableRegion_nil]

/-- Concatenate `exportableRegion` cleanly across `++`. -/
theorem exportableRegion_append (a b : RegionOperations F)
    (ha : Rust.exportableRegion a = true) (hb : Rust.exportableRegion b = true) :
    Rust.exportableRegion (a ++ b) = true := by
  unfold Rust.exportableRegion at ha hb ⊢
  rw [List.all_append, ha, hb]
  rfl

/-- Full `1,984`-row (`62 × 32`) `step_packed` region body (parameterized by per-row `.ofFExpr` witness programs). -/
def bsCStepBody (nRows : Nat) (rowF : Nat → FExpr F × FExpr F × FExpr F × FExpr F) :
    RegionOperations F :=
  (List.range nRows).flatMap fun r =>
    let p := rowF r
    bsCStepRowOps r p.1 p.2.1 p.2.2.1 p.2.2.2

theorem bsCStepBody_exportable (nRows : Nat)
    (rowF : Nat → FExpr F × FExpr F × FExpr F × FExpr F) :
    Rust.exportableRegion (bsCStepBody nRows rowF) = true := by
  unfold bsCStepBody Rust.exportableRegion
  rw [List.all_flatMap, List.all_eq_true]
  intro r _
  have h := bsCStepRowOps_exportable r (rowF r).1 (rowF r).2.1 (rowF r).2.2.1 (rowF r).2.2.2
  unfold Rust.exportableRegion at h
  exact h

/-- Combined `BS-C` operation stream: 24 message regions + 1 `step_packed` region. -/
def bsCAllOps (rowF : Nat → FExpr F × FExpr F × FExpr F × FExpr F) : Operations F :=
  bsCMsgOps ++ [.region "bs_c_step_packed" (bsCStepBody bsCActiveRows rowF)]

theorem bsCAllOps_regionCount (rowF : Nat → FExpr F × FExpr F × FExpr F × FExpr F) :
    (bsCAllOps rowF).length = 25 := by
  simp [bsCAllOps, bsCMsgOps_length]

theorem bsCAllOps_exportable (rowF : Nat → FExpr F × FExpr F × FExpr F × FExpr F) :
    Rust.exportable (bsCAllOps rowF) = true := by
  unfold Rust.exportable bsCAllOps
  rw [List.all_append]
  have hm : Rust.exportable bsCMsgOps = true := bsCMsgOps_exportable
  unfold Rust.exportable at hm
  rw [hm]
  simp [bsCStepBody_exportable]

/-- Exact row-budget check: `bsCMsgOps.length + bsCActiveRows ≤ bsCUsableRows` (`2008 ≤ 2037`). -/
theorem bsCMsgOps_plus_active_fits :
    bsCMsgOps.length + bsCActiveRows ≤ bsCUsableRows := by
  rw [bsCMsgOps_length]
  exact bsCTotalRows_le_usable

end Solution.MidnightSHA256Pareto.BsCMain
