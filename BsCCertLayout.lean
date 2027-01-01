import Midnight.Chips.CopyLawful
import Solution.MidnightSHA256Pareto.BsCSynth
import Solution.MidnightSHA256Pareto.BsCMain
import Solution.MidnightSHA256Pareto.BsCCertificate

/-! # BS-C `CopyLawful.NoDeferredConstants` & `ConstantsPlaced` Proofs

Proves directly (without unfolding `List.range 1984` in `decide +kernel`) that every region
in `bsCAllOps rowF` has zero deferred constants, discharging `CopyLawful.ConstantsPlaced`
under `.simple` placement with `constantColumn = none` and `usableRows = 2037`.
-/

namespace Solution.MidnightSHA256Pareto.BsCCertLayout
open Halo2 Midnight Midnight.Chips
open Solution.MidnightSHA256Pareto.BsCSynth
open Solution.MidnightSHA256Pareto.BsCMain
open Solution.MidnightSHA256Pareto.BsCCertificate

/-- Helper: `RegionNoDeferredConstants` holds for `a ++ b` when it holds for both halves. -/
theorem regionNoDeferredConstants_append {a b : RegionOperations F}
    (ha : CopyLawful.RegionNoDeferredConstants a)
    (hb : CopyLawful.RegionNoDeferredConstants b) :
    CopyLawful.RegionNoDeferredConstants (a ++ b) := by
  intro op hop
  rcases List.mem_append.mp hop with h | h
  · exact ha op h
  · exact hb op h

/-- Each message-byte region writes only `.assignAdvice`, so it has zero deferred constants. -/
theorem bsCMsgRegion_noDeferredConstants (i : Fin 24) :
    CopyLawful.RegionNoDeferredConstants [.assignAdvice ⟨1⟩ 0 (bsCMsgPrograms.get i)] := by
  intro op hop
  simp only [List.mem_singleton] at hop
  subst hop
  trivial

/-- Each row of `bsCStepRowOps` writes only `.assignFixed` and `.assignAdvice` (zero deferred constants). -/
theorem bsCStepRowOps_noDeferredConstants (r : Nat) (aProg eProg wProg accProg : FExpr F) :
    CopyLawful.RegionNoDeferredConstants (bsCStepRowOps r aProg eProg wProg accProg) := by
  intro op hop
  simp only [bsCStepRowOps, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl <;> trivial

/-- The full `nRows` `step_packed` body has zero deferred constants for any `rowF`. -/
theorem bsCStepBody_noDeferredConstants (nRows : Nat)
    (rowF : Nat → FExpr F × FExpr F × FExpr F × FExpr F) :
    CopyLawful.RegionNoDeferredConstants (bsCStepBody nRows rowF) := by
  intro op hop
  unfold bsCStepBody at hop
  rw [List.mem_flatMap] at hop
  rcases hop with ⟨r, _, hmem⟩
  exact bsCStepRowOps_noDeferredConstants r (rowF r).1 (rowF r).2.1 (rowF r).2.2.1 (rowF r).2.2.2 op hmem

/-- `bsCAllOps rowF` has zero deferred constants across all 25 regions (`24` msg + `1` step). -/
theorem bsCAllOps_noDeferredConstants
    (rowF : Nat → FExpr F × FExpr F × FExpr F × FExpr F) :
    CopyLawful.NoDeferredConstants (bsCAllOps rowF) := by
  intro name body hmem
  unfold bsCAllOps at hmem
  rcases List.mem_append.mp hmem with hmsg | hstep
  · unfold bsCMsgOps at hmsg
    rw [List.mem_map] at hmsg
    rcases hmsg with ⟨i, _, heq⟩
    simp only [bsCMsgRegionOp, Operation.region.injEq] at heq
    rcases heq with ⟨_, rfl⟩
    exact bsCMsgRegion_noDeferredConstants i
  · simp only [List.mem_singleton, Operation.region.injEq] at hstep
    rcases hstep with ⟨_, rfl⟩
    exact bsCStepBody_noDeferredConstants bsCActiveRows rowF

/-- `CopyLawful.ConstantsPlaced` holds for `bsCAllOps rowF` under `.simple` with `constantColumn = none`. -/
theorem bsCAllOps_constantsPlaced
    (rowF : Nat → FExpr F × FExpr F × FExpr F × FExpr F) :
    CopyLawful.ConstantsPlaced (bsCAllOps rowF) none bsCUsableRows .simple :=
  bsCAllOps_noDeferredConstants rowF

end Solution.MidnightSHA256Pareto.BsCCertLayout
