import Challenge.Instances.MidnightSHA256Pareto.Interface
import Challenge.MidnightSHA256Pareto.Configured
import Solution.MidnightSHA256Pareto.BsCCircuit
import Solution.MidnightSHA256Pareto.BsCData
import Solution.MidnightSHA256Pareto.BsCSpec
import Solution.MidnightSHA256Pareto.BsCSynth
import Solution.MidnightSHA256Pareto.BsCExport

/-! # BS-C `main` Message-Byte Region Builder (Phase 1)

Emits the 24 consecutive `"assign_many_small"` regions read by `Preimage.extractedMessage`:
- Advice column `⟨1⟩`, local row offset `0`, one region per byte (`self + 0 .. self + 23`).
- Every witness program is `WitgenIROver.ofFExpr (.hintGet "midnight.sha256.preimage" 24 (.const 0) i)`.
- Proved `Rust.exportable` (zero `.native` closures).
- Combined with the 1,984-row `step_packed` region (`62 × 32`, rounds `0..1` folded):
  total vertical height = `24 + 1984 = 2008 ≤ 2037` (`+29` spare rows!).
-/

namespace Solution.MidnightSHA256Pareto.BsCMain
open Halo2 Midnight Challenge.MidnightSHA256Pareto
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

/-- Exact row-budget check: `bsCMsgOps.length + bsCActiveRows ≤ bsCUsableRows` (`2008 ≤ 2037`). -/
theorem bsCMsgOps_plus_active_fits :
    bsCMsgOps.length + bsCActiveRows ≤ bsCUsableRows := by
  rw [bsCMsgOps_length]
  exact bsCTotalRows_le_usable

end Solution.MidnightSHA256Pareto.BsCMain
