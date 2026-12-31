import Solution.MidnightSHA256Pareto.BsCCircuit
import Solution.MidnightSHA256Pareto.BsCData

/-! # BS-C Algebraic Bridge & Phase-Separated Gate Lemmas

Connects the kernel-verified field polynomials (`xor3F`, `majF`, `chF`, `xor3MaskedF`)
to boolean/bit-vector SHA-256 operations over `BLS12-381 Fr`, fully proved.
-/

namespace Solution.MidnightSHA256Pareto.BsC
open Midnight

/-- Boolean embedding into `BLS12-381 Fr`. -/
def bitF (b : Bool) : F := if b then 1 else 0

/-- Boolean constraint `x * (x - 1) = 0` holds iff `x = 0` or `x = 1`. -/
theorem bool_constraint_iff (x : F) :
    x * (x + (-1)) = 0 ↔ x = 0 ∨ x = 1 := by
  constructor
  · intro h
    have hmul : x = 0 ∨ x + (-1) = 0 := mul_eq_zero.mp h
    rcases hmul with hx | hx
    · exact Or.inl hx
    · refine Or.inr ?_
      have := congrArg (· + (1 : F)) hx
      simpa [add_assoc] using this
  · intro h
    rcases h with rfl | rfl <;> decide +kernel

/-- Range-4 constraint `range4F v = 0` holds iff `v ∈ {0, 1, 2, 3}`. -/
def range4F (v : F) : F :=
  v * (v + (-1)) * (v + (-2)) * (v + (-3))

theorem range4_constraint_iff (v : F) :
    range4F v = 0 ↔ v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by
  constructor
  · intro h
    unfold range4F at h
    rcases mul_eq_zero.mp h with h123 | h3
    · rcases mul_eq_zero.mp h123 with h12 | h2
      · rcases mul_eq_zero.mp h12 with h0 | h1
        · exact Or.inl h0
        · right; left
          have := congrArg (· + (1 : F)) h1
          simpa [add_assoc] using this
      · right; right; left
        have := congrArg (· + (2 : F)) h2
        simpa [add_assoc] using this
    · right; right; right
      have := congrArg (· + (3 : F)) h3
      simpa [add_assoc] using this
  · intro h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

/-- Exact 3-bit XOR over `bitF` inputs using `xor3F`. -/
theorem xor3F_bitF (a b c : Bool) :
    xor3F (bitF a + bitF b + bitF c) = bitF (xor a (xor b c)) := by
  cases a <;> cases b <;> cases c <;> decide +kernel

/-- Exact 3-bit majority over `bitF` inputs using `majF`. -/
theorem majF_bitF (a b c : Bool) :
    majF (bitF a + bitF b + bitF c) = bitF ((a && b) || (a && c) || (b && c)) := by
  cases a <;> cases b <;> cases c <;> decide +kernel

/-- Exact `ch` over `bitF` inputs using `chF`. -/
theorem chF_bitF (e f g : Bool) :
    chF (bitF e) (bitF f) (bitF g) = bitF (if e then f else g) := by
  cases e <;> cases f <;> cases g <;> decide +kernel

/-- Exact masked 3-way XOR over `bitF` inputs (`SHR` wrap-around masking). -/
theorem xor3MaskedF_bitF (a b c m : Bool) :
    xor3MaskedF (bitF a) (bitF b) (bitF c) (bitF m) = bitF (xor a (xor b (m && c))) := by
  cases a <;> cases b <;> cases c <;> cases m <;> decide +kernel

/-- Fixed mask predicates match SHA-256 `SHR^3` and `SHR^10` bit boundaries. -/
theorem mSh3Mask_eq_bitF (r : Nat) :
    mSh3Mask r = bitF (decide (r % 32 < 29)) := by
  unfold mSh3Mask bitF
  by_cases h : r % 32 < 29 <;> simp [h]

theorem mSh10Mask_eq_bitF (r : Nat) :
    mSh10Mask r = bitF (decide (r % 32 < 22)) := by
  unfold mSh10Mask bitF
  by_cases h : r % 32 < 22 <;> simp [h]

end Solution.MidnightSHA256Pareto.BsC
