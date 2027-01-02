import Midnight.Chips.OperationsLawful
import Solution.MidnightSHA256Pareto.BsCSynth
import Solution.MidnightSHA256Pareto.BsCMain
import Solution.MidnightSHA256Pareto.BsCCertOps

/-! # BS-C `OperationsLawful.InstructionValid` & `ActivationClosed` Proofs

Proves symbolically (zero `List.range 1984` unfolding) that both the 24 message-byte regions
and the 1,984-row `bs_c_step_packed` region satisfy `InstructionValid` for `BS-C`'s exact
counts (`numAdviceColumns = 4`, `numFixedColumns = 2`, `start = 24`, `usable = 2037`), and
that `bsCMsgRegion` has empty `localActivations`.
-/

namespace Solution.MidnightSHA256Pareto.BsCCertRegions
open Halo2 Midnight Midnight.Chips
open Solution.MidnightSHA256Pareto.BsCSynth
open Solution.MidnightSHA256Pareto.BsCMain

/-- Each message-byte region writes only advice column `⟨1⟩` (`1 < 4`). -/
theorem bsCMsgRegion_instructionValid (counts : ConfigureCounts) (start usable : Nat)
    (hAdv : 1 < counts.numAdviceColumns) (i : Fin 24) :
    ([.assignAdvice ⟨1⟩ 0 (bsCMsgPrograms.get i)] : RegionOperations F).Forall
      (OperationsLawful.InstructionValid counts start usable) := by
  simp only [List.forall_iff_forall_mem, List.mem_singleton]
  intro op hop
  subst hop
  exact hAdv

/-- Each row of `bsCStepRowOps` writes fixed cols `⟨0⟩, ⟨1⟩` and advice cols `⟨0⟩..⟨3⟩`. -/
theorem bsCStepRowOps_instructionValid (counts : ConfigureCounts) (start usable r : Nat)
    (hAdv : 3 < counts.numAdviceColumns) (hFix : 1 < counts.numFixedColumns)
    (hRow : start + r < usable) (aProg eProg wProg accProg : FExpr F) :
    (bsCStepRowOps r aProg eProg wProg accProg).Forall
      (OperationsLawful.InstructionValid counts start usable) := by
  rw [List.forall_iff_forall_mem]
  intro op hop
  unfold bsCStepRowOps at hop
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨Nat.lt_trans Nat.zero_lt_one hFix, hRow⟩
  · exact ⟨hFix, hRow⟩
  · change 0 < counts.numAdviceColumns; exact Nat.lt_trans (by decide : 0 < 3) hAdv
  · change 1 < counts.numAdviceColumns; exact Nat.lt_trans (by decide : 1 < 3) hAdv
  · change 2 < counts.numAdviceColumns; exact Nat.lt_trans (by decide : 2 < 3) hAdv
  · exact hAdv

/-- Every operation in `bsCStepBody nRows rowF` satisfies `InstructionValid` when `start + nRows ≤ usable`. -/
theorem bsCStepBody_instructionValid (counts : ConfigureCounts) (start usable nRows : Nat)
    (hAdv : 3 < counts.numAdviceColumns) (hFix : 1 < counts.numFixedColumns)
    (hFit : start + nRows ≤ usable)
    (rowF : Nat → FExpr F × FExpr F × FExpr F × FExpr F) :
    (bsCStepBody nRows rowF).Forall
      (OperationsLawful.InstructionValid counts start usable) := by
  rw [List.forall_iff_forall_mem]
  intro op hop
  unfold bsCStepBody at hop
  rw [List.mem_flatMap] at hop
  rcases hop with ⟨r, hr, hmem⟩
  have hlt : r < nRows := List.mem_range.mp hr
  have hRow : start + r < usable := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hlt start) hFit
  have hAll := bsCStepRowOps_instructionValid counts start usable r hAdv hFix hRow
    (rowF r).1 (rowF r).2.1 (rowF r).2.2.1 (rowF r).2.2.2
  exact List.forall_iff_forall_mem.mp hAll op hmem

/-- Specialization of `bsCStepBody_instructionValid` to `BS-C`'s exact layout (`start = 24, nRows = 1984, usable = 2037`). -/
theorem bsC_active_instructionValid (counts : ConfigureCounts)
    (hAdv : counts.numAdviceColumns = 4) (hFix : counts.numFixedColumns = 2)
    (rowF : Nat → FExpr F × FExpr F × FExpr F × FExpr F) :
    (bsCStepBody bsCActiveRows rowF).Forall
      (OperationsLawful.InstructionValid counts bsCMsgRows bsCUsableRows) := by
  have h3 : 3 < counts.numAdviceColumns := hAdv ▸ (by decide : 3 < 4)
  have h1 : 1 < counts.numFixedColumns := hFix ▸ (by decide : 1 < 2)
  have hFit : bsCMsgRows + bsCActiveRows ≤ bsCUsableRows := by decide +kernel
  exact bsCStepBody_instructionValid counts bsCMsgRows bsCUsableRows bsCActiveRows h3 h1 hFit rowF

/-- A single `assignAdvice` region has zero selector activations. -/
theorem assignAdvice_activationClosed (gates : List (Gate F)) (lookups : List (LookupArgument F))
    (col : AdviceColumn) (row : Nat) (prog : FExpr F) :
    OperationsLawful.ActivationClosed gates lookups [.assignAdvice col row prog] := by
  unfold OperationsLawful.ActivationClosed OperationsLawful.localActivations Halo2.activations
  simp

/-- Each message-byte region has zero selector activations, so `ActivationClosed` holds vacuously. -/
theorem bsCMsgRegion_activationClosed (gates : List (Gate F)) (lookups : List (LookupArgument F))
    (i : Fin 24) :
    OperationsLawful.ActivationClosed gates lookups
      [.assignAdvice ⟨1⟩ 0 (bsCMsgPrograms.get i)] :=
  assignAdvice_activationClosed gates lookups ⟨1⟩ 0 (bsCMsgPrograms.get i)

end Solution.MidnightSHA256Pareto.BsCCertRegions
