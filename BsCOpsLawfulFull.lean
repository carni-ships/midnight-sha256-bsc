import Midnight.Chips.OperationsLawful
import Solution.MidnightSHA256Pareto.BsCSynth
import Solution.MidnightSHA256Pareto.BsCMain
import Solution.MidnightSHA256Pareto.BsCShapes
import Solution.MidnightSHA256Pareto.BsCCertOps
import Solution.MidnightSHA256Pareto.BsCCertRegions
import Solution.MidnightSHA256Pareto.BsCOpsLawful
import Solution.MidnightSHA256Pareto.BsCActivation

/-! # BS-C Full `OperationsLawful.Lawful` Proof (`bsCAllOps_lawful`)

Closes the entire `Midnight.Chips.OperationsLawful.Lawful` structure for `bsCAllOps rowF`:
- `bsCAllOps_tableValid`: every op is `.region` (no `.loadTable`), so `TableValid` holds trivially.
- `bsCAllOps_instanceCopies`: all 24 message regions + the 1,984-row `step_packed` region pass `instanceCopiesLocal`.
- `bsCAllOps_regionsValid`: all 25 indexed regions pass `RegionValid` (`region < 25`, `InstructionValid`, `ActivationClosed`).
- `bsCAllOps_lawful`: full `OperationsLawful.Lawful` proof for any `gates`, `lookups`, and `counts` with
  `numAdviceColumns = 4` and `numFixedColumns = 2`.
-/

namespace Solution.MidnightSHA256Pareto.BsCOpsLawfulFull
open Halo2 Midnight Midnight.Chips
open Solution.MidnightSHA256Pareto.BsCSynth
open Solution.MidnightSHA256Pareto.BsCMain
open Solution.MidnightSHA256Pareto.BsCShapes
open Solution.MidnightSHA256Pareto.BsCCertOps
open Solution.MidnightSHA256Pareto.BsCCertRegions
open Solution.MidnightSHA256Pareto.BsCOpsLawful
open Solution.MidnightSHA256Pareto.BsCActivation

/-- Every operation in `bsCAllOps rowF` is `.region`, so `TableValid` holds trivially. -/
theorem bsCAllOps_tableValid (counts : ConfigureCounts)
    (rowF : Nat → FExpr F × FExpr F × FExpr F × FExpr F) :
    (bsCAllOps rowF).Forall (OperationsLawful.TableValid counts bsCUsableRows) := by
  rw [List.forall_iff_forall_mem]
  intro op hop
  unfold bsCAllOps bsCMsgOps at hop
  rw [List.mem_append] at hop
  rcases hop with hmsg | hstep
  · rw [List.mem_map] at hmsg
    rcases hmsg with ⟨i, _, rfl⟩
    trivial
  · simp only [List.mem_singleton] at hstep
    subst hstep
    trivial

/-- `bsCRegionStarts.length = 25`. -/
theorem bsCRegionStarts_length : bsCRegionStarts.length = 25 := by decide

/-- Helper: `indexedRegions` on `l.map bsCMsgRegionOp ++ [.region name body]` satisfies `instanceCopiesLocal`. -/
theorem instanceCopies_msg_append_step (l : List (Fin 24)) (k : Nat)
    (stepName : String) (stepBody : RegionOperations F)
    (hStep : ∀ r, OperationsLawful.instanceCopiesLocal r stepBody = true) :
    (indexedRegions (l.map bsCMsgRegionOp ++ [.region stepName stepBody]) k).1.Forall
      (fun (region, body) => OperationsLawful.instanceCopiesLocal region body = true) := by
  induction l generalizing k with
  | nil =>
    simp [indexedRegions, hStep]
  | cons i rest ih =>
    simp only [List.map_cons, List.cons_append, bsCMsgRegionOp, indexedRegions, List.forall_cons]
    refine ⟨?_, ih (k + 1)⟩
    simp [bsCMsgRegionOp, OperationsLawful.instanceCopiesLocal, OperationsLawful.instanceCopyLocal]

/-- All 25 indexed regions of `bsCAllOps rowF` satisfy `instanceCopiesLocal`. -/
theorem bsCAllOps_instanceCopies
    (rowF : Nat → FExpr F × FExpr F × FExpr F × FExpr F) :
    (indexedRegions (bsCAllOps rowF) 0).1.Forall
      (fun (region, body) => OperationsLawful.instanceCopiesLocal region body = true) := by
  unfold bsCAllOps bsCMsgOps
  exact instanceCopies_msg_append_step (List.finRange 24) 0 "step_packed"
    (bsCStepBody bsCActiveRows rowF) (fun r => bsCStepBody_instanceCopiesLocal r bsCActiveRows rowF)

/-- Helper: `indexedRegions` on `l.map bsCMsgRegionOp ++ [.region name body]` satisfies `RegionValid`. -/
theorem regionsValid_msg_append_step (gates : List (Gate F)) (lookups : List (LookupArgument F))
    (counts : ConfigureCounts) (hAdv : counts.numAdviceColumns = 4) (hFix : counts.numFixedColumns = 2)
    (l : List (Fin 24)) (k : Nat)
    (hBound : k + l.length = 24)
    (hStarts : ∀ j, j < 24 → bsCRegionStarts.getD j 0 < bsCUsableRows)
    (stepName : String) (stepBody : RegionOperations F)
    (hStepInst : stepBody.Forall
      (OperationsLawful.InstructionValid counts (bsCRegionStarts.getD 24 0) bsCUsableRows))
    (hStepAct : OperationsLawful.ActivationClosed gates lookups stepBody) :
    (indexedRegions (l.map bsCMsgRegionOp ++ [.region stepName stepBody]) k).1.Forall
      (fun (region, body) =>
        OperationsLawful.RegionValid gates lookups counts bsCRegionStarts bsCUsableRows region body) := by
  induction l generalizing k with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at hBound
    subst hBound
    simp only [List.map_nil, List.nil_append, indexedRegions, List.forall_cons, List.forall_nil, and_true]
    refine ⟨?_, hStepInst, hStepAct⟩
    rw [bsCRegionStarts_length]
    omega
  | cons i rest ih =>
    have hk24 : k < 24 := by simp at hBound; omega
    simp only [List.map_cons, List.cons_append, bsCMsgRegionOp, indexedRegions, List.forall_cons]
    refine ⟨?_, ih (k + 1) (by simp at hBound ⊢; omega)⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [bsCRegionStarts_length]; omega
    · exact bsCMsgRegion_instructionValid counts (bsCRegionStarts.getD k 0) bsCUsableRows (by omega) i
    · exact bsCMsgRegion_activationClosed gates lookups i

/-- `bsCRegionStarts.getD 24 0 = bsCMsgRows`. -/
theorem bsCRegionStarts_step_start : bsCRegionStarts.getD 24 0 = bsCMsgRows := by decide

/-- All 24 message starts are strictly less than `bsCUsableRows`. -/
theorem bsCRegionStarts_msg_lt_usable (j : Nat) (hj : j < 24) :
    bsCRegionStarts.getD j 0 < bsCUsableRows := by
  have h : ∀ i : Fin 24, bsCRegionStarts.getD i.val 0 < bsCUsableRows := by decide
  exact h ⟨j, hj⟩

attribute [local irreducible] bsCStepBody in
/-- Full `Midnight.Chips.OperationsLawful.Lawful` proof for `bsCAllOps rowF`. -/
def bsCAllOps_lawful (gates : List (Gate F)) (lookups : List (LookupArgument F))
    (counts : ConfigureCounts)
    (hAdv : counts.numAdviceColumns = 4) (hFix : counts.numFixedColumns = 2)
    (rowF : Nat → FExpr F × FExpr F × FExpr F × FExpr F) :
    OperationsLawful.Lawful (bsCAllOps rowF) gates lookups counts bsCRegionStarts bsCUsableRows where
  regions := by
    unfold bsCAllOps bsCMsgOps
    apply regionsValid_msg_append_step gates lookups counts hAdv hFix (List.finRange 24) 0
      (by simp) bsCRegionStarts_msg_lt_usable
    · rw [bsCRegionStarts_step_start]
      exact bsC_active_instructionValid counts hAdv hFix rowF
    · exact bsC_active_activationClosed gates lookups rowF
  tables := bsCAllOps_tableValid counts rowF
  tablesDistinct := bsCAllOps_tablesDistinct rowF
  instanceCopies := bsCAllOps_instanceCopies rowF

end Solution.MidnightSHA256Pareto.BsCOpsLawfulFull
