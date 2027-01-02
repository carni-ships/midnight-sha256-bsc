import Midnight.Chips.OperationsLawful
import Solution.MidnightSHA256Pareto.BsCSynth
import Solution.MidnightSHA256Pareto.BsCMain
import Solution.MidnightSHA256Pareto.BsCShapes
import Solution.MidnightSHA256Pareto.BsCCertOps
import Solution.MidnightSHA256Pareto.BsCCertRegions

/-! # BS-C `OperationsLawful` Structural Helpers (`bsCStepBody_noEnable`, `indexedRegions`)

Advances `bsCAllOps rowF` to full `Midnight.Chips.OperationsLawful.Lawful`:
- `isEnableOp`: predicate identifying `.enableGate` / `.enableLookup`.
- `bsCStepRowOps_not_enable` / `bsCStepBody_noEnable`: zero selector-enable ops in `bsCStepBody`.
- `bsCMsgOps_indexedRegions_len`: `(indexedRegions bsCMsgOps k).1.length = 24`.
- `bsCAllOps_indexedRegions_len`: `(indexedRegions (bsCAllOps rowF) 0).1.length = 25`.
- `bsCMsgOps_all_instructionValid`: all 24 message-byte regions satisfy `InstructionValid`.
-/

namespace Solution.MidnightSHA256Pareto.BsCOpsLawful
open Halo2 Midnight Midnight.Chips
open Solution.MidnightSHA256Pareto.BsCSynth
open Solution.MidnightSHA256Pareto.BsCMain
open Solution.MidnightSHA256Pareto.BsCShapes
open Solution.MidnightSHA256Pareto.BsCCertOps
open Solution.MidnightSHA256Pareto.BsCCertRegions

/-- True iff a region operation enables a gate or lookup selector. -/
def isEnableOp : RegionOperation F → Bool
  | .enableGate _ _ => true
  | .enableLookup _ _ _ => true
  | _ => false

/-- Every operation in `bsCStepRowOps` is `.assignFixed` or `.assignAdvice` (never enables a selector). -/
theorem bsCStepRowOps_not_enable (r : Nat) (aProg eProg wProg accProg : FExpr F) :
    (bsCStepRowOps r aProg eProg wProg accProg).Forall (fun op => isEnableOp op = false) := by
  rw [List.forall_iff_forall_mem]
  intro op hop
  unfold bsCStepRowOps at hop
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The full `nRows` `step_packed` body contains zero selector-enable operations. -/
theorem bsCStepBody_noEnable (nRows : Nat)
    (rowF : Nat → FExpr F × FExpr F × FExpr F × FExpr F) :
    (bsCStepBody nRows rowF).Forall (fun op => isEnableOp op = false) := by
  rw [List.forall_iff_forall_mem]
  intro op hop
  unfold bsCStepBody at hop
  rw [List.mem_flatMap] at hop
  rcases hop with ⟨r, _, hmem⟩
  have hRow := bsCStepRowOps_not_enable r (rowF r).1 (rowF r).2.1 (rowF r).2.2.1 (rowF r).2.2.2
  exact List.forall_iff_forall_mem.mp hRow op hmem

/-- Helper: mapping `bsCMsgRegionOp` produces `l.length` indexed regions starting at `k`. -/
theorem indexedRegions_map_msg (l : List (Fin 24)) (k : Nat) :
    (indexedRegions (l.map bsCMsgRegionOp) k).1.length = l.length := by
  induction l generalizing k with
  | nil => rfl
  | cons i rest ih =>
    simp [indexedRegions, bsCMsgRegionOp, ih]

/-- `bsCMsgOps` contains exactly 24 indexed regions. -/
theorem bsCMsgOps_indexedRegions_len (k : Nat) :
    (indexedRegions bsCMsgOps k).1.length = 24 := by
  unfold bsCMsgOps
  rw [indexedRegions_map_msg]
  simp

/-- `indexedRegions` splits over `++` on region lists. -/
theorem indexedRegions_msg_append_step (l : List (Fin 24)) (k : Nat)
    (stepName : String) (stepBody : RegionOperations F) :
    (indexedRegions (l.map bsCMsgRegionOp ++ [.region stepName stepBody]) k).1.length =
      l.length + 1 := by
  induction l generalizing k with
  | nil => rfl
  | cons i rest ih =>
    simp [indexedRegions, bsCMsgRegionOp, ih]

attribute [local irreducible] bsCStepBody in
/-- `bsCAllOps rowF` contains exactly 25 indexed regions (`24` message + `1` step_packed). -/
theorem bsCAllOps_indexedRegions_len
    (rowF : Nat → FExpr F × FExpr F × FExpr F × FExpr F) :
    (indexedRegions (bsCAllOps rowF) 0).1.length = 25 := by
  unfold bsCAllOps bsCMsgOps
  rw [indexedRegions_msg_append_step]
  simp

/-- Every message region in `bsCMsgOps` satisfies `InstructionValid` when `1 < numAdviceColumns`. -/
theorem bsCMsgOps_all_instructionValid (counts : ConfigureCounts) (start usable : Nat)
    (hAdv : 1 < counts.numAdviceColumns) (i : Fin 24) :
    ([.assignAdvice ⟨1⟩ 0 (bsCMsgPrograms.get i)] : RegionOperations F).Forall
      (OperationsLawful.InstructionValid counts start usable) :=
  bsCMsgRegion_instructionValid counts start usable hAdv i

end Solution.MidnightSHA256Pareto.BsCOpsLawful
