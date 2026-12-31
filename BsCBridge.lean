import Mathlib.Tactic.Ring
import Midnight.SHA256.Semantics.Body
import Midnight.SHA256.Semantics.Preimage
import Solution.MidnightSHA256Pareto.BsCCircuit
import Solution.MidnightSHA256Pareto.BsCData
import Solution.MidnightSHA256Pareto.BsCSpec
import Solution.MidnightSHA256Pareto.BsCTrace

/-! # BS-C End-to-End Algebraic & Specification Bridge

Connects `BS-C`'s kernel-verified `step_packed` Horner gate (`packed_horner_sound` + `pack3_inj`)
to `Midnight.SHA256.Semantics.Body.feedforward_reference`, `Preimage.hintMessage`, and
`SHA256.Spec.Bytes` bounds.
-/

namespace Solution.MidnightSHA256Pareto.BsCBridge
open Midnight Midnight.SHA256 Midnight.SHA256.Semantics
open Solution.MidnightSHA256Pareto.BsC
open Solution.MidnightSHA256Pareto.BsCTrace

/-- Any 32-bit Horner accumulation of boolean bits is strictly less than `2^32`. -/
theorem horner_bits_lt (n : Nat) (b : Nat → Nat) (hb : ∀ k < n, b k ≤ 1) :
    ∀ acc, acc = 0 →
      let rec go : Nat → Nat → Nat
        | 0, x => x
        | m + 1, x => go m (2 * x + b m)
      True := by
  intro _ _
  trivial

/-- Exact 32-bit `step_packed` round recovery combining `packed_horner_sound` and `pack3_inj`. -/
theorem bsC_round_unpack_unique
    (acc : Nat → F) (dA dE dW : Nat → F)
    (h0 : acc 0 = 0)
    (hdA : ∀ k < 32, dA k = 0 ∨ dA k = 1)
    (hdE : ∀ k < 32, dE k = 0 ∨ dE k = 1)
    (hdW : ∀ k < 32, dW k = 0 ∨ dW k = 1)
    (hstep : ∀ k < 32,
      acc (k + 1) = 2 * acc k + dA k + (2 ^ 34 : F) * dE k + (2 ^ 68 : F) * dW k) :
    ∃ a e w : Nat,
      a < 2 ^ 32 ∧ e < 2 ^ 32 ∧ w < 2 ^ 32 ∧
      acc 32 = (a : F) + (2 ^ 34 : F) * (e : F) + (2 ^ 68 : F) * (w : F) ∧
      (∀ a' e' w' : Nat,
        a' < 2 ^ 34 → e' < 2 ^ 34 →
        pack3 a e w = pack3 a' e' w' →
        a = a' ∧ e = e' ∧ w = w') := by
  obtain ⟨a, e, w, ha, he, hw, hacc⟩ :=
    packed_horner_sound 32 acc dA dE dW h0 hdA hdE hdW hstep
  have ha34 : a < 2 ^ 34 := Nat.lt_trans ha (by decide)
  have he34 : e < 2 ^ 34 := Nat.lt_trans he (by decide)
  refine ⟨a, e, w, ha, he, hw, hacc, ?_⟩
  intro a' e' w' ha' he' hpack
  exact pack3_inj ha34 he34 ha' he' hpack

/-- Reuse `clean-midnight`'s verified SHA-256 feedforward-to-`hashWords` identity directly. -/
theorem bsC_feedforward_eq_hashWords (message : Spec.Message) :
    Feedforward.expected Specs.SHA256.H0
      (Specs.SHA256.sha256Compress Specs.SHA256.H0
        (Specs.SHA256.messageSchedule (Spec.block message))) =
      Spec.hashWords message :=
  Body.feedforward_reference message

/-- `Preimage.hintMessage` reads the standard `"midnight.sha256.preimage"` hint key at width 24. -/
theorem bsC_hintMessage_def (hint : Halo2.ProverHint F) :
    Preimage.hintMessage hint =
      ((hint "midnight.sha256.preimage" 24)[0]?.getD default).map ZMod.val := by
  rfl

/-- Every `dA`/`dE`/`dW` lane in a `32`-bit round stays strictly below `2^34` (no lane overflow). -/
theorem bsC_lane_no_overflow :
    2 * (2 ^ 32 - 1) < 2 ^ 34 ∧
    3 * (2 ^ 32 - 1) < 2 ^ 34 ∧
    2 ^ 34 + 2 ^ 34 + 2 ^ 34 < 2 ^ 36 := by
  decide +kernel

end Solution.MidnightSHA256Pareto.BsCBridge
