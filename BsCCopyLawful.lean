import Midnight.Chips.CopyLawful
import Solution.MidnightSHA256Pareto.BsCSynth
import Solution.MidnightSHA256Pareto.BsCMain
import Solution.MidnightSHA256Pareto.BsCShapes
import Solution.MidnightSHA256Pareto.BsCCertLayout

/-! # BS-C Full `CopyLawful.Lawful` Proof (`BsCCopyLawful.lean`)

Closes all 4 fields of `Midnight.Chips.CopyLawful.Lawful` for `bsCAllOps rowF`:
1. `registered`: `ops.KeygenRegistered gates lookups fixed (perm.map ColRef.toAny)`
   (given `⟨0⟩ ∈ fixed` and `⟨1⟩ ∈ fixed` for the two fixed mask columns `mSh3C`, `mSh10C`).
2. `laidOut`: `plannerLaidOut .simple (bsCAllOps rowF) = true`.
3. `constants`: `bsCAllOps_constantsPlaced` (from `BsCCertLayout`).
4. `endpoints`: `bsCAllOps_endpointsValid` (`operationDeclaredCopies` is empty).
-/

namespace Solution.MidnightSHA256Pareto.BsCCopyLawful
open Halo2 Midnight Midnight.Chips
open Solution.MidnightSHA256Pareto.BsCSynth
open Solution.MidnightSHA256Pareto.BsCMain
open Solution.MidnightSHA256Pareto.BsCShapes
open Solution.MidnightSHA256Pareto.BsCCertLayout

/-- Every op in `bsCStepRowOps` is `.assignFixed` or `.assignAdvice`, so `regionLaidOut` is `true`. -/
theorem bsCStepRowOps_regionLaidOut (region r : Nat) (aProg eProg wProg accProg : FExpr F) :
    (bsCStepRowOps r aProg eProg wProg accProg).all (CopyLawful.regionLaidOut region) = true := by
  simp [bsCStepRowOps, CopyLawful.regionLaidOut]

/-- The full `nRows` `step_packed` body passes `regionLaidOut`. -/
theorem bsCStepBody_regionLaidOut (region nRows : Nat)
    (rowF : Nat → FExpr F × FExpr F × FExpr F × FExpr F) :
    (bsCStepBody nRows rowF).all (CopyLawful.regionLaidOut region) = true := by
  unfold bsCStepBody
  rw [List.all_flatMap, List.all_eq_true]
  intro r _
  exact bsCStepRowOps_regionLaidOut region r (rowF r).1 (rowF r).2.1 (rowF r).2.2.1 (rowF r).2.2.2

/-- Helper: `CopyLawful.laidOut` holds on `l.map bsCMsgRegionOp ++ [.region stepName stepBody]`. -/
theorem laidOut_msg_append_step (l : List (Fin 24)) (k : Nat)
    (stepName : String) (stepBody : RegionOperations F)
    (hStep : ∀ r, stepBody.all (CopyLawful.regionLaidOut r) = true) :
    CopyLawful.laidOut k (l.map bsCMsgRegionOp ++ [.region stepName stepBody]) = true := by
  induction l generalizing k with
  | nil =>
    simp [CopyLawful.laidOut, hStep]
  | cons i rest ih =>
    simp only [List.map_cons, List.cons_append, bsCMsgRegionOp, CopyLawful.laidOut,
      Bool.and_eq_true]
    exact ⟨by simp [CopyLawful.regionLaidOut], ih (k + 1)⟩

/-- `bsCAllOps rowF` satisfies `plannerLaidOut .simple = true`. -/
theorem bsCAllOps_laidOut
    (rowF : Nat → FExpr F × FExpr F × FExpr F × FExpr F) :
    CopyLawful.plannerLaidOut .simple (bsCAllOps rowF) = true := by
  unfold CopyLawful.plannerLaidOut bsCAllOps bsCMsgOps
  exact laidOut_msg_append_step (List.finRange 24) 0 "step_packed"
    (bsCStepBody bsCActiveRows rowF) (fun r => bsCStepBody_regionLaidOut r bsCActiveRows rowF)

/-- Every op in `bsCStepRowOps` satisfies `KeygenRegistered` when `⟨0⟩ ∈ fixed` and `⟨1⟩ ∈ fixed`. -/
theorem bsCStepRowOps_registered
    (gates : List (Gate F)) (lookups : List (LookupArgument F))
    (fixed : List (Column .fixed)) (perm : List AnyColumn)
    (hFix0 : (⟨0⟩ : Column .fixed) ∈ fixed) (hFix1 : (⟨1⟩ : Column .fixed) ∈ fixed)
    (r : Nat) (aProg eProg wProg accProg : FExpr F) :
    (bsCStepRowOps r aProg eProg wProg accProg).Forall
      (RegionOperation.KeygenRegistered gates lookups fixed perm) := by
  rw [List.forall_iff_forall_mem]
  intro op hop
  unfold bsCStepRowOps at hop
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hFix0
  · exact hFix1
  · trivial
  · trivial
  · trivial
  · trivial

/-- The full `nRows` `step_packed` body satisfies `KeygenRegistered`. -/
theorem bsCStepBody_registered
    (gates : List (Gate F)) (lookups : List (LookupArgument F))
    (fixed : List (Column .fixed)) (perm : List AnyColumn)
    (hFix0 : (⟨0⟩ : Column .fixed) ∈ fixed) (hFix1 : (⟨1⟩ : Column .fixed) ∈ fixed)
    (nRows : Nat) (rowF : Nat → FExpr F × FExpr F × FExpr F × FExpr F) :
    (bsCStepBody nRows rowF).Forall
      (RegionOperation.KeygenRegistered gates lookups fixed perm) := by
  rw [List.forall_iff_forall_mem]
  intro op hop
  unfold bsCStepBody at hop
  rw [List.mem_flatMap] at hop
  rcases hop with ⟨r, _, hmem⟩
  exact List.forall_iff_forall_mem.mp
    (bsCStepRowOps_registered gates lookups fixed perm hFix0 hFix1 r
      (rowF r).1 (rowF r).2.1 (rowF r).2.2.1 (rowF r).2.2.2) op hmem

attribute [local irreducible] bsCStepBody in
/-- `bsCAllOps rowF` satisfies `Operations.KeygenRegistered` when `⟨0⟩, ⟨1⟩ ∈ fixed`. -/
theorem bsCAllOps_registered
    (gates : List (Gate F)) (lookups : List (LookupArgument F))
    (fixed : List (Column .fixed)) (perm : List AnyColumn)
    (hFix0 : (⟨0⟩ : Column .fixed) ∈ fixed) (hFix1 : (⟨1⟩ : Column .fixed) ∈ fixed)
    (rowF : Nat → FExpr F × FExpr F × FExpr F × FExpr F) :
    (bsCAllOps rowF).KeygenRegistered gates lookups fixed perm := by
  unfold Operations.KeygenRegistered
  rw [List.forall_iff_forall_mem]
  intro op hop
  unfold bsCAllOps bsCMsgOps at hop
  rw [List.mem_append] at hop
  rcases hop with hmsg | hstep
  · rw [List.mem_map] at hmsg
    rcases hmsg with ⟨i, _, rfl⟩
    simp only [bsCMsgRegionOp, Operation.KeygenRegistered, List.forall_iff_forall_mem,
      List.mem_singleton]
    intro ro hro
    subst hro
    trivial
  · simp only [List.mem_singleton] at hstep
    rw [hstep]
    exact bsCStepBody_registered gates lookups fixed perm hFix0 hFix1 bsCActiveRows rowF

/-- `bsCAllOps rowF` has zero declared copies, so `EndpointsValid` holds vacuously. -/
theorem bsCAllOps_endpointsValid
    (permutation : List Halo2.Layout.ColRef) (starts : List Nat) (usable : Nat)
    (rowF : Nat → FExpr F × FExpr F × FExpr F × FExpr F) :
    CopyLawful.EndpointsValid (bsCAllOps rowF) permutation starts usable := by
  unfold CopyLawful.EndpointsValid
  rw [List.forall_iff_forall_mem]
  intro c hc
  unfold operationDeclaredCopies bsCAllOps bsCMsgOps at hc
  rw [List.flatMap_append, List.mem_append] at hc
  rcases hc with hmsg | hstep
  · rw [List.mem_flatMap] at hmsg
    rcases hmsg with ⟨op, hop, hcop⟩
    rw [List.mem_map] at hop
    rcases hop with ⟨i, _, rfl⟩
    simp [bsCMsgRegionOp, regionDeclaredCopies, regionOperationDeclaredCopy?] at hcop
  · rw [List.mem_flatMap] at hstep
    rcases hstep with ⟨op, hop, hcop⟩
    simp only [List.mem_singleton] at hop
    subst hop
    simp only [regionDeclaredCopies, List.mem_filterMap] at hcop
    rcases hcop with ⟨ro, hro, hcro⟩
    have hro' : ∃ r ∈ List.range bsCActiveRows,
        ro ∈ bsCStepRowOps r (rowF r).1 (rowF r).2.1 (rowF r).2.2.1 (rowF r).2.2.2 := by
      unfold bsCStepBody at hro
      exact List.mem_flatMap.mp hro
    rcases hro' with ⟨r, _, hrmem⟩
    unfold bsCStepRowOps at hrmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrmem
    rcases hrmem with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [regionOperationDeclaredCopy?] at hcro

attribute [local irreducible] bsCStepBody in
/-- Full `Midnight.Chips.CopyLawful.Lawful` proof for `bsCAllOps rowF` under `.simple`. -/
def bsCAllOps_copyLawful
    (gates : List (Gate F)) (lookups : List (LookupArgument F))
    (fixed : List (Column .fixed)) (permutation : List Halo2.Layout.ColRef)
    (starts : List Nat)
    (hFix0 : (⟨0⟩ : Column .fixed) ∈ fixed) (hFix1 : (⟨1⟩ : Column .fixed) ∈ fixed)
    (rowF : Nat → FExpr F × FExpr F × FExpr F × FExpr F) :
    CopyLawful.Lawful (bsCAllOps rowF) gates lookups fixed permutation starts
      bsCUsableRows none .simple where
  registered := bsCAllOps_registered gates lookups fixed
    (permutation.map Halo2.Layout.ColRef.toAny) hFix0 hFix1 rowF
  laidOut := bsCAllOps_laidOut rowF
  constants := bsCAllOps_constantsPlaced rowF
  endpoints := bsCAllOps_endpointsValid permutation starts bsCUsableRows rowF

end Solution.MidnightSHA256Pareto.BsCCopyLawful
