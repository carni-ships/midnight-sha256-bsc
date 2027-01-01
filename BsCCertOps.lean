import Midnight.Chips.OperationsLawful
import Solution.MidnightSHA256Pareto.BsCSynth
import Solution.MidnightSHA256Pareto.BsCMain
import Solution.MidnightSHA256Pareto.BsCCertLayout

/-! # BS-C `OperationsLawful` Table & Instance-Copy Proofs (`bsCAllOps rowF`)

Proves symbolically (zero `List.range 1984` unfolding) that `bsCAllOps rowF` satisfies
the table and local-instance-copy fields of `Midnight.Chips.OperationsLawful.Lawful`:
- `bsCAllOps_tables`: every operation is a `.region` (zero `.loadTable` ops).
- `bsCAllOps_tableColumns_nil`: `tableColumns (bsCAllOps rowF) = []`.
- `bsCAllOps_tablesDistinct`: `(tableColumns (bsCAllOps rowF)).Nodup`.
- `bsCMsgRegion_instanceCopiesLocal`: zero `.constrainInstance` ops in message regions.
- `bsCStepBody_instanceCopiesLocal`: zero `.constrainInstance` ops in the `1,984`-row step body.
-/

namespace Solution.MidnightSHA256Pareto.BsCCertOps
open Halo2 Midnight Midnight.Chips
open Solution.MidnightSHA256Pareto.BsCSynth
open Solution.MidnightSHA256Pareto.BsCMain

/-- `bsCAllOps rowF` contains zero `.loadTable` operations, so `TableValid` holds trivially. -/
theorem bsCAllOps_tables (counts : ConfigureCounts) (usable : Nat)
    (rowF : Nat → FExpr F × FExpr F × FExpr F × FExpr F) :
    (bsCAllOps rowF).Forall (OperationsLawful.TableValid counts usable) := by
  rw [List.forall_iff_forall_mem]
  intro op hop
  unfold bsCAllOps at hop
  rcases List.mem_append.mp hop with hmsg | hstep
  · unfold bsCMsgOps at hmsg
    rw [List.mem_map] at hmsg
    rcases hmsg with ⟨i, _, heq⟩
    rw [← heq]
    trivial
  · simp only [List.mem_singleton] at hstep
    rw [hstep]
    trivial

/-- `bsCAllOps rowF` loads zero table columns. -/
theorem bsCAllOps_tableColumns_nil
    (rowF : Nat → FExpr F × FExpr F × FExpr F × FExpr F) :
    OperationsLawful.tableColumns (bsCAllOps rowF) = [] := by
  rw [OperationsLawful.tableColumns, List.filterMap_eq_nil_iff]
  intro op hop
  unfold bsCAllOps at hop
  rcases List.mem_append.mp hop with hmsg | hstep
  · unfold bsCMsgOps at hmsg
    rw [List.mem_map] at hmsg
    rcases hmsg with ⟨i, _, heq⟩
    rw [← heq]
    rfl
  · simp only [List.mem_singleton] at hstep
    rw [hstep]
    rfl

/-- `OperationsLawful.Lawful.tablesDistinct` holds trivially (`[]` is `Nodup`). -/
theorem bsCAllOps_tablesDistinct
    (rowF : Nat → FExpr F × FExpr F × FExpr F × FExpr F) :
    (OperationsLawful.tableColumns (bsCAllOps rowF)).Nodup := by
  rw [bsCAllOps_tableColumns_nil]
  exact List.nodup_nil

/-- Each message-byte region contains only `.assignAdvice`, so `instanceCopiesLocal` is `true`. -/
theorem bsCMsgRegion_instanceCopiesLocal (region : Nat) (i : Fin 24) :
    OperationsLawful.instanceCopiesLocal region
      [.assignAdvice ⟨1⟩ 0 (bsCMsgPrograms.get i)] = true := by
  simp [OperationsLawful.instanceCopiesLocal, OperationsLawful.instanceCopyLocal]

/-- Each row of `bsCStepRowOps` contains only `.assignFixed` and `.assignAdvice`. -/
theorem bsCStepRowOps_instanceCopyLocal (region : Nat) (assigned : Cell → Bool)
    (r : Nat) (aProg eProg wProg accProg : FExpr F) :
    (bsCStepRowOps r aProg eProg wProg accProg).all
      (OperationsLawful.instanceCopyLocal region assigned) = true := by
  simp [bsCStepRowOps, OperationsLawful.instanceCopyLocal]

/-- The full `nRows` `step_packed` body has zero `.constrainInstance` ops, so `instanceCopiesLocal` is `true`. -/
theorem bsCStepBody_instanceCopiesLocal (region nRows : Nat)
    (rowF : Nat → FExpr F × FExpr F × FExpr F × FExpr F) :
    OperationsLawful.instanceCopiesLocal region (bsCStepBody nRows rowF) = true := by
  unfold OperationsLawful.instanceCopiesLocal bsCStepBody
  rw [List.all_flatMap, List.all_eq_true]
  intro r _
  exact bsCStepRowOps_instanceCopyLocal region _ r (rowF r).1 (rowF r).2.1 (rowF r).2.2.1 (rowF r).2.2.2

end Solution.MidnightSHA256Pareto.BsCCertOps
