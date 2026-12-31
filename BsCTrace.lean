import Mathlib.Tactic.Ring
import Solution.MidnightSHA256Pareto.BsCCircuit
import Solution.MidnightSHA256Pareto.BsCData
import Solution.MidnightSHA256Pareto.BsCSpec

/-! # BS-C Bit-Serial SHA-256 Word Operations & 3-Lane Packing Proof

Formalizes the 32-bit `ROTR`, `SHR`, `σ₀`, `σ₁`, `Σ₀`, `Σ₁`, `Ch`, and `Maj` operations
using the exact kernel-verified `BS-C` field polynomials (`xor3F`, `majF`, `chF`, `xor3MaskedF`),
fixed boolean masks (`mSh3Mask`, `mSh10Mask`), and the 34-bit-lane Horner packing injectivity
theorem (`pack3_inj`: 101 bits << 254-bit BLS12-381 `Fr`).
-/

namespace Solution.MidnightSHA256Pareto.BsCTrace
open Midnight Solution.MidnightSHA256Pareto.BsC

/-- 32-bit word represented as 32 booleans (LSB = index 0). -/
abbrev Bits32 := Fin 32 → Bool

/-- Right rotation of a 32-bit word by `r` bits. -/
def rotr32 (b : Bits32) (r : Nat) : Bits32 :=
  fun j => b ⟨(j.val + r) % 32, Nat.mod_lt _ (by decide)⟩

/-- Logical right shift of a 32-bit word by `r` bits (zero-filled above `32 - r`). -/
def shr32 (b : Bits32) (r : Nat) : Bits32 :=
  fun j => if h : j.val + r < 32 then b ⟨j.val + r, h⟩ else false

/-- `mSh3Mask` zeroes out exactly the wrap-around bits of `ROTR 3` to match `SHR 3`. -/
theorem shr3_eq_masked_rotr3 (b : Bits32) (j : Fin 32) :
    shr32 b 3 j = (decide (j.val < 29) && rotr32 b 3 j) := by
  unfold shr32 rotr32
  by_cases h : j.val < 29
  · have hlt : j.val + 3 < 32 := by omega
    have hmod : (j.val + 3) % 32 = j.val + 3 := Nat.mod_eq_of_lt hlt
    simp [h, hlt, hmod]
  · have hnlt : ¬ (j.val + 3 < 32) := by omega
    simp [h, hnlt]

/-- `mSh10Mask` zeroes out exactly the wrap-around bits of `ROTR 10` to match `SHR 10`. -/
theorem shr10_eq_masked_rotr10 (b : Bits32) (j : Fin 32) :
    shr32 b 10 j = (decide (j.val < 22) && rotr32 b 10 j) := by
  unfold shr32 rotr32
  by_cases h : j.val < 22
  · have hlt : j.val + 10 < 32 := by omega
    have hmod : (j.val + 10) % 32 = j.val + 10 := Nat.mod_eq_of_lt hlt
    simp [h, hlt, hmod]
  · have hnlt : ¬ (j.val + 10 < 32) := by omega
    simp [h, hnlt]

/-- Exact 34-bit lane packing over `Nat` (matches `lane1Shift = 2^34`, `lane2Shift = 2^68`). -/
def pack3 (a e w : Nat) : Nat := a + 2 ^ 34 * e + 2 ^ 68 * w

/-- 3-lane packing is injective when every lane fits in `[0, 2^34)` (zero collisions!). -/
theorem pack3_inj {a1 e1 w1 a2 e2 w2 : Nat}
    (ha1 : a1 < 2 ^ 34) (he1 : e1 < 2 ^ 34) (ha2 : a2 < 2 ^ 34) (he2 : e2 < 2 ^ 34)
    (h : pack3 a1 e1 w1 = pack3 a2 e2 w2) :
    a1 = a2 ∧ e1 = e2 ∧ w1 = w2 := by
  unfold pack3 at h
  omega

/-- Per-bit SHA-256 `σ₀(w)` computed via `BS-C`'s degree-4 `xor3MaskedF` gate. -/
def sigma0BitF (w : Bits32) (j : Fin 32) : F :=
  xor3MaskedF (bitF (rotr32 w 7 j)) (bitF (rotr32 w 18 j)) (bitF (rotr32 w 3 j)) (mSh3Mask j.val)

theorem sigma0BitF_eq_spec (w : Bits32) (j : Fin 32) :
    sigma0BitF w j = bitF (xor (rotr32 w 7 j) (xor (rotr32 w 18 j) (shr32 w 3 j))) := by
  unfold sigma0BitF
  have hm : mSh3Mask j.val = bitF (decide (j.val < 29)) := by
    rw [mSh3Mask_eq_bitF, Nat.mod_eq_of_lt j.isLt]
  rw [hm, xor3MaskedF_bitF, shr3_eq_masked_rotr3]

/-- Per-bit SHA-256 `σ₁(w)` computed via `BS-C`'s degree-4 `xor3MaskedF` gate. -/
def sigma1BitF (w : Bits32) (j : Fin 32) : F :=
  xor3MaskedF (bitF (rotr32 w 17 j)) (bitF (rotr32 w 19 j)) (bitF (rotr32 w 10 j)) (mSh10Mask j.val)

theorem sigma1BitF_eq_spec (w : Bits32) (j : Fin 32) :
    sigma1BitF w j = bitF (xor (rotr32 w 17 j) (xor (rotr32 w 19 j) (shr32 w 10 j))) := by
  unfold sigma1BitF
  have hm : mSh10Mask j.val = bitF (decide (j.val < 22)) := by
    rw [mSh10Mask_eq_bitF, Nat.mod_eq_of_lt j.isLt]
  rw [hm, xor3MaskedF_bitF, shr10_eq_masked_rotr10]

/-- Per-bit SHA-256 `Σ₀(a)` computed via `BS-C`'s degree-3 `xor3F` gate. -/
def bigSigma0BitF (a : Bits32) (j : Fin 32) : F :=
  xor3F (bitF (rotr32 a 2 j) + bitF (rotr32 a 13 j) + bitF (rotr32 a 22 j))

theorem bigSigma0BitF_eq_spec (a : Bits32) (j : Fin 32) :
    bigSigma0BitF a j = bitF (xor (rotr32 a 2 j) (xor (rotr32 a 13 j) (rotr32 a 22 j))) := by
  unfold bigSigma0BitF
  exact xor3F_bitF _ _ _

/-- Per-bit SHA-256 `Σ₁(e)` computed via `BS-C`'s degree-3 `xor3F` gate. -/
def bigSigma1BitF (e : Bits32) (j : Fin 32) : F :=
  xor3F (bitF (rotr32 e 6 j) + bitF (rotr32 e 11 j) + bitF (rotr32 e 25 j))

theorem bigSigma1BitF_eq_spec (e : Bits32) (j : Fin 32) :
    bigSigma1BitF e j = bitF (xor (rotr32 e 6 j) (xor (rotr32 e 11 j) (rotr32 e 25 j))) := by
  unfold bigSigma1BitF
  exact xor3F_bitF _ _ _

/-- Per-bit SHA-256 `Ch(e, f, g)` computed via `BS-C`'s degree-2 `chF` gate. -/
def chBitF (e f g : Bits32) (j : Fin 32) : F :=
  chF (bitF (e j)) (bitF (f j)) (bitF (g j))

theorem chBitF_eq_spec (e f g : Bits32) (j : Fin 32) :
    chBitF e f g j = bitF (if e j then f j else g j) := by
  unfold chBitF
  exact chF_bitF _ _ _

/-- Per-bit SHA-256 `Maj(a, b, c)` computed via `BS-C`'s degree-3 `majF` gate. -/
def majBitF (a b c : Bits32) (j : Fin 32) : F :=
  majF (bitF (a j) + bitF (b j) + bitF (c j))

theorem majBitF_eq_spec (a b c : Bits32) (j : Fin 32) :
    majBitF a b c j = bitF ((a j && b j) || (a j && c j) || (b j && c j)) := by
  unfold majBitF
  exact majF_bitF _ _ _


/-- Iterating BS-C's 101-bit packed Horner step across `n` bits recovers `(a, e, w : Nat)`
    limbs with `a, e, w < 2^n` whenever each delta bit is boolean (`0` or `1`). -/
theorem packed_horner_sound
    (n : Nat)
    (acc : Nat → F) (dA dE dW : Nat → F)
    (h0 : acc 0 = 0)
    (hdA : ∀ k < n, dA k = 0 ∨ dA k = 1)
    (hdE : ∀ k < n, dE k = 0 ∨ dE k = 1)
    (hdW : ∀ k < n, dW k = 0 ∨ dW k = 1)
    (hstep : ∀ k < n,
      acc (k + 1) = 2 * acc k + dA k + (2 ^ 34 : F) * dE k + (2 ^ 68 : F) * dW k) :
    ∃ a e w : Nat,
      a < 2 ^ n ∧ e < 2 ^ n ∧ w < 2 ^ n ∧
      acc n = (a : F) + (2 ^ 34 : F) * (e : F) + (2 ^ 68 : F) * (w : F) := by
  induction n with
  | zero =>
    exact ⟨0, 0, 0, by decide, by decide, by decide, by simp [h0]⟩
  | succ n ih =>
    obtain ⟨a, e, w, ha, he, hw, hacc⟩ := ih
      (fun k hk => hdA k (Nat.lt_succ_of_lt hk))
      (fun k hk => hdE k (Nat.lt_succ_of_lt hk))
      (fun k hk => hdW k (Nat.lt_succ_of_lt hk))
      (fun k hk => hstep k (Nat.lt_succ_of_lt hk))
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega
    rcases hdA n (Nat.lt_succ_self n) with hA | hA <;>
    rcases hdE n (Nat.lt_succ_self n) with hE | hE <;>
    rcases hdW n (Nat.lt_succ_self n) with hW | hW
    · refine ⟨2 * a, 2 * e, 2 * w, by omega, by omega, by omega, ?_⟩
      rw [hstep n (Nat.lt_succ_self n), hacc, hA, hE, hW]; push_cast; ring
    · refine ⟨2 * a, 2 * e, 2 * w + 1, by omega, by omega, by omega, ?_⟩
      rw [hstep n (Nat.lt_succ_self n), hacc, hA, hE, hW]; push_cast; ring
    · refine ⟨2 * a, 2 * e + 1, 2 * w, by omega, by omega, by omega, ?_⟩
      rw [hstep n (Nat.lt_succ_self n), hacc, hA, hE, hW]; push_cast; ring
    · refine ⟨2 * a, 2 * e + 1, 2 * w + 1, by omega, by omega, by omega, ?_⟩
      rw [hstep n (Nat.lt_succ_self n), hacc, hA, hE, hW]; push_cast; ring
    · refine ⟨2 * a + 1, 2 * e, 2 * w, by omega, by omega, by omega, ?_⟩
      rw [hstep n (Nat.lt_succ_self n), hacc, hA, hE, hW]; push_cast; ring
    · refine ⟨2 * a + 1, 2 * e, 2 * w + 1, by omega, by omega, by omega, ?_⟩
      rw [hstep n (Nat.lt_succ_self n), hacc, hA, hE, hW]; push_cast; ring
    · refine ⟨2 * a + 1, 2 * e + 1, 2 * w, by omega, by omega, by omega, ?_⟩
      rw [hstep n (Nat.lt_succ_self n), hacc, hA, hE, hW]; push_cast; ring
    · refine ⟨2 * a + 1, 2 * e + 1, 2 * w + 1, by omega, by omega, by omega, ?_⟩
      rw [hstep n (Nat.lt_succ_self n), hacc, hA, hE, hW]; push_cast; ring

end Solution.MidnightSHA256Pareto.BsCTrace
