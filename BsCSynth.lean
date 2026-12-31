import Challenge.Instances.MidnightSHA256Pareto.Interface
import Challenge.MidnightSHA256Pareto.Configured
import Solution.MidnightSHA256Pareto.BsCCircuit
import Solution.MidnightSHA256Pareto.BsCData
import Solution.MidnightSHA256Pareto.BsCSpec

/-! # BS-C Synthesis & `Challenge.lean` Configuration Scaffold

Defines the `BS-C` domain parameters (`k = 11`, `usableRows = 2037`, `planner = .simple`):
- `bsCMsgRows = 24` (`"assign_many_small"` regions at advice col `⟨1⟩`, local row `0`, matching `Preimage.extractedMessage`).
- `bsCActiveRows = 62 * 32 = 1984` (rounds `0..1` folded; `W[0..15]` are input/padding words).
- `bsCTotalRows = 24 + 1984 = 2008 ≤ 2037` (`29` spare rows even stacked purely vertically!).
-/

namespace Solution.MidnightSHA256Pareto.BsCSynth
open Halo2 Midnight Challenge.MidnightSHA256Pareto
open Challenge.Instances.MidnightSHA256Pareto
open Midnight.SHA256.Semantics
open Solution.MidnightSHA256Pareto.BsC

/-- `BS-C` domain exponent: `2^11 = 2048` rows. -/
def bsCK : Nat := 11

/-- `BS-C` blinding factors (`max rots = 7` on `wC`). -/
def bsCBlinding : Nat := 10

/-- Usable rows at `k = 11` with `blindingFactors = 10`: `2048 - 11 = 2037`. -/
def bsCUsableRows : Nat := 2 ^ bsCK - (bsCBlinding + 1)

/-- 24 single-row `"assign_many_small"` regions read by `Preimage.extractedMessage`. -/
def bsCMsgRows : Nat := 24

/-- Active bit-serial rows (rounds `2..63` × `32` bits; rounds `0..1` folded). -/
def bsCActiveRows : Nat := 62 * 32

/-- Total worst-case vertical row budget including the 24 message-byte regions. -/
def bsCTotalRows : Nat := bsCMsgRows + bsCActiveRows

theorem bsCUsableRows_eq : bsCUsableRows = 2037 := by decide +kernel
theorem bsCActiveRows_eq : bsCActiveRows = 1984 := by decide +kernel
theorem bsCTotalRows_eq : bsCTotalRows = 2008 := by decide +kernel
theorem bsCTotalRows_le_usable : bsCTotalRows ≤ bsCUsableRows := by decide +kernel
theorem bsC_spareRows : bsCUsableRows - bsCTotalRows = 29 := by decide +kernel
theorem bsC_rows_cert : bsCBlinding + 3 ≤ 2 ^ bsCK := by decide +kernel

/-- Digest fits comfortably within usable rows (`32 ≤ 2037`). -/
theorem bsC_digest_fits : 32 ≤ bsCUsableRows := by decide +kernel

/-- `BS-C` uses `.simple` planner (`v1Stated` vacuous, `CertifiedCircuit.rowValuation` direct). -/
def bsCPlanner : Rust.Planner := .simple

theorem bsCPlanner_is_simple : bsCPlanner = .simple := rfl

theorem bsC_v1Stated_vacuous :
    bsCPlanner = .v1 → True := by
  intro h
  cases h

/-- Exportable witness programs reading the 24 private message bytes from the standard hint key. -/
def bsCMsgPrograms : Vector (WitgenIR F 1) 24 :=
  Preimage.privatePrograms

theorem bsCMsgPrograms_exportable (i : Fin 24) :
    Rust.exportableProgram (bsCMsgPrograms.get i) = true := by
  simp [bsCMsgPrograms, Preimage.privatePrograms, Rust.exportableProgram_ofFExpr]

/-- Empty region matching `nRegions` for `synthesizeFrom` off-empty `start`. -/
def bsCBlank (nRegions : Nat) : Circuit F (Var Interface.Output F) :=
  fun i => (Vector.ofFn fun _ => default, List.replicate nRegions (.region "" []), i + nRegions)

/-- `bsCBlank` contains zero advice writes, so it is trivially `Rust.exportable`. -/
theorem bsCBlank_exportable (nRegions : Nat) (i : RegionIndex) :
    Rust.exportable ((bsCBlank nRegions).operations i) = true := by
  change (List.replicate nRegions (.region "" [] : Operation F)).all _ = true
  simp [Rust.exportableRegion_nil]

/-- `synthesizeFrom` dispatch pattern (`ConfiguredBaseline.lean:29–36`). -/
def bsCSynthesizeFrom (main : Circuit F (Var Interface.Output F)) (nRegions : Nat)
    (start : ConfigureCounts) (_ : Var Interface.Input F) : Circuit F (Var Interface.Output F) :=
  if start = {} then main else bsCBlank nRegions

theorem bsCSynthesizeFrom_empty (main : Circuit F (Var Interface.Output F)) (nRegions : Nat)
    (input : Var Interface.Input F) :
    bsCSynthesizeFrom main nRegions {} input = main := by
  simp [bsCSynthesizeFrom]

theorem bsCSynthesizeFrom_of_ne (main : Circuit F (Var Interface.Output F)) (nRegions : Nat)
    {start : ConfigureCounts} (h : start ≠ {}) (input : Var Interface.Input F) :
    bsCSynthesizeFrom main nRegions start input = bsCBlank nRegions := by
  simp [bsCSynthesizeFrom, h]

end Solution.MidnightSHA256Pareto.BsCSynth
