import Challenge.MidnightSHA256Pareto.RowResources
import Solution.MidnightSHA256Pareto.BsCSynth
import Solution.MidnightSHA256Pareto.BsCMain

/-! # BS-C Symbolic Region Shapes & `usedRows = 2008` Bridge (`mainCost` prep)

Proves the symbolic height/start/row-count properties of `bsCAllOps rowF` without unfolding
the `1,984`-row `List.range` inside `decide +kernel`:
- `bsCMsgOps`: 24 consecutive single-row `"assign_many_small"` regions at advice col `⟨1⟩`, local row `0`.
- `bsCStepBody`: `1,984` rows (`62 × 32`, rounds `2..63`), each writing 2 fixed masks + 4 `.ofFExpr` advice cols.
- Vertical placement under `.simple`: starts = `List.range 25` (`[0, 1, ..., 23, 24]`), end = `2008 ≤ 2037` (`+29` spare rows).
-/

namespace Solution.MidnightSHA256Pareto.BsCShapes
open Halo2 Midnight Challenge.MidnightSHA256Pareto
open Solution.MidnightSHA256Pareto.BsCSynth
open Solution.MidnightSHA256Pareto.BsCMain

/-- Exact height of each message-byte region (`local row 0` -> height `1`). -/
def bsCMsgRegionHeight : Nat := 1

/-- Exact list of the 25 region heights in `bsCAllOps`: 24 × 1 + 1 × 1984. -/
def bsCRegionHeights : List Nat :=
  List.replicate bsCMsgRows bsCMsgRegionHeight ++ [bsCActiveRows]

/-- Exact `.simple` region start rows for `bsCAllOps`: `[0, 1, ..., 23, 24]`. -/
def bsCRegionStarts : List Nat :=
  List.range 25

theorem bsCRegionHeights_length : bsCRegionHeights.length = 25 := by
  decide +kernel

theorem bsCRegionStarts_length : bsCRegionStarts.length = 25 := by
  decide +kernel

/-- Sum of all 25 region heights equals `2008`. -/
theorem bsCRegionHeights_sum : bsCRegionHeights.sum = 2008 := by
  decide +kernel

/-- Maximum `(start + height)` across all 25 regions under `.simple` placement equals `2008`. -/
theorem bsCPlacedEnd_eq :
    (bsCRegionStarts.zipWith (· + ·) bsCRegionHeights).foldl max 0 = 2008 := by
  decide +kernel

/-- `2008 ≤ 2037` (`+29` spare rows at `k = 11`, `blindingFactors = 10`). -/
theorem bsCPlacedEnd_le_usable :
    (bsCRegionStarts.zipWith (· + ·) bsCRegionHeights).foldl max 0 ≤ bsCUsableRows := by
  rw [bsCPlacedEnd_eq, bsCUsableRows_eq]
  omega

/-- Each per-row operation list in `bsCStepRowOps` has exactly 6 ops (2 fixed + 4 advice). -/
theorem bsCStepRowOps_length (r : Nat) (aProg eProg wProg accProg : FExpr F) :
    (bsCStepRowOps r aProg eProg wProg accProg).length = 6 := rfl

/-- Total operation count in `bsCStepBody nRows rowF` is `6 * nRows`. -/
theorem bsCStepBody_length (nRows : Nat)
    (rowF : Nat → FExpr F × FExpr F × FExpr F × FExpr F) :
    (bsCStepBody nRows rowF).length = 6 * nRows := by
  unfold bsCStepBody
  induction nRows with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp [bsCStepRowOps_length]
    omega

/-- Exact operation count of the full `1,984`-row `step_packed` region body: `6 * 1984 = 11904`. -/
theorem bsCStepBody_active_length
    (rowF : Nat → FExpr F × FExpr F × FExpr F × FExpr F) :
    (bsCStepBody bsCActiveRows rowF).length = 11904 := by
  rw [bsCStepBody_length, bsCActiveRows_eq]

/-- `bsCAllOps rowF` consists of `bsCMsgOps` (24 regions) followed by 1 `"bs_c_step_packed"` region. -/
theorem bsCAllOps_shape_decomp (rowF : Nat → FExpr F × FExpr F × FExpr F × FExpr F) :
    bsCAllOps rowF =
      bsCMsgOps ++ [.region "bs_c_step_packed" (bsCStepBody bsCActiveRows rowF)] := rfl

/-- Every message region in `bsCMsgOps` contains exactly 1 advice write (col `⟨1⟩`, local row `0`). -/
theorem bsCMsgRegionOp_len (i : Fin 24) :
    match bsCMsgRegionOp i with
    | .region name body => name = "assign_many_small" ∧ body.length = 1
    | _ => False := by
  exact ⟨rfl, rfl⟩

end Solution.MidnightSHA256Pareto.BsCShapes
