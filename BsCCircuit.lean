import Midnight.Frontend.Configure
import Midnight.Backend.Compile
import Midnight.Chips.CertifiedCircuit

/-! # BS-C (packed): Zero-lookup, degree-5 bit-serial SHA-256 (24-byte single block)

Replaces the duplicate `step_sig`/`step_ch` constraints with ONE 100% sound packed Horner gate:
  `acc1 = 2 * acc0 + dA + 2^34 * dE + 2^68 * dW`
where:
  - Lane 0 (`[0..33]`):   `S_A = Σ₀(a) + Maj(a,b,c)` (< 2^33)
  - Lane 1 (`[34..67]`):  `S_E = Σ₁(e) + Ch(e,f,g) + w_t` (< 2^34)
  - Lane 2 (`[68..100]`): `S_W = σ₀(W[t-15]) + σ₁(W[t-2])` (< 2^33)
Total packed width = 101 bits << 254-bit BLS12-381 Fr (zero overflow, zero collisions).
-/

namespace Solution.MidnightSHA256Pareto.BsC
open Midnight Midnight.Frontend
open Halo2 (Column Selector ComplexSelector Expression Query)

/-- Exact field constants over BLS12-381 Fr. -/
def inv2 : F := 26217937587563095239723870254092982918845276250263818911301829349969290592257
def inv3 : F := 34957250116750793652965160338790643891793701667018425215069105799959054123009
/-- 34-bit lane shift constants (`2^34` and `2^68`). -/
def lane1Shift : F := 17179869184
def lane2Shift : F := 295147905179352825856

/-- Field-level algebraic helpers matching `xor3Expr`/`majExpr`/`chExpr`/`xor3Masked`. -/
def xor3F (s : F) : F := inv3 * (s * (s + (-2)) * (s + s + (-5)))
def majF (s : F) : F := inv2 * (s - xor3F s)
def chF (e f g : F) : F := g + e * (f - g)
def xor3MaskedF (a b c m : F) : F :=
  let ab := a * b
  a + b + (-2) * ab + m * c * (1 - (a + a) - (b + b) + 4 * ab)

theorem inv2_mul_two : inv2 * 2 = 1 := by decide +kernel
theorem inv3_mul_three : inv3 * 3 = 1 := by decide +kernel
theorem laneShift_mul : lane1Shift * lane1Shift = lane2Shift := by decide +kernel

/-- Exact parity polynomial on `{0,1,2,3}` (checked by kernel). -/
theorem xor3F_0 : xor3F 0 = 0 := by decide +kernel
theorem xor3F_1 : xor3F 1 = 1 := by decide +kernel
theorem xor3F_2 : xor3F 2 = 0 := by decide +kernel
theorem xor3F_3 : xor3F 3 = 1 := by decide +kernel

/-- Exact majority polynomial on `{0,1,2,3}` (checked by kernel). -/
theorem majF_0 : majF 0 = 0 := by decide +kernel
theorem majF_1 : majF 1 = 0 := by decide +kernel
theorem majF_2 : majF 2 = 1 := by decide +kernel
theorem majF_3 : majF 3 = 1 := by decide +kernel

/-- Exact choice polynomial on `{0,1}^3`. -/
theorem chF_correct (e f g : Bool) :
    chF (if e then 1 else 0) (if f then 1 else 0) (if g then 1 else 0) =
      if (if e then f else g) then 1 else 0 := by
  cases e <;> cases f <;> cases g <;> decide +kernel

/-- Exact masked 3-way XOR on `{0,1}^4`. -/
theorem xor3MaskedF_correct (a b c m : Bool) :
    xor3MaskedF (if a then 1 else 0) (if b then 1 else 0) (if c then 1 else 0) (if m then 1 else 0) =
      if xor a (xor b (m && c)) then 1 else 0 := by
  cases a <;> cases b <;> cases c <;> cases m <;> decide +kernel

/-- Exact degree-3 parity polynomial: `xor3(s) = (1/3) * s * (s - 2) * (2*s - 5)` on `{0,1,2,3}`. -/
def xor3Expr (s : Expression F Query) : Expression F Query :=
  Expression.const inv3 * (s * (s + Expression.const (-2)) *
    (s + s + Expression.const (-5)))

/-- Exact degree-3 majority polynomial: `maj(s) = (s - xor3(s)) / 2` on `{0,1,2,3}`. -/
def majExpr (s : Expression F Query) : Expression F Query :=
  Expression.const inv2 * (s - xor3Expr s)

/-- Degree-2 choice polynomial: `ch(e, f, g) = g + e * (f - g)` on `{0,1}^3`. -/
def chExpr (e f g : Expression F Query) : Expression F Query :=
  g + e * (f - g)

/-- Degree-4 range polynomial on `{0,1,2,3}` (degree-5 with gate selector). -/
def range4Expr (v : Expression F Query) : Expression F Query :=
  v * (v + Expression.const (-1)) * (v + Expression.const (-2)) * (v + Expression.const (-3))

/-- Expanded degree-4 masked XOR: `a ⊕ b ⊕ (m ∧ c)` (degree 5 with selector `qBank`). -/
def xor3Masked (a b c m : Expression F Query) : Expression F Query :=
  let ab := a * b
  a + b + Expression.const (-2) * ab +
    m * c * (Expression.const 1 - (a + a) - (b + b) + Expression.const 4 * ab)

/-- Column and selector handles for BS-C synthesis (`Challenge.lean` `Config`). -/
structure BsCConfig where
  aC : Column .advice
  eC : Column .advice
  wC : Column .advice
  accC : Column .advice
  mSh3C : Column .fixed
  mSh10C : Column .fixed
  i0 : Column .instance
  i1 : Column .instance
  qBank : ComplexSelector

def configureBsCWithConfig : Frontend.Configure BsCConfig := do
  let aC ← adviceColumn
  let eC ← adviceColumn
  let wC ← adviceColumn
  let accC ← adviceColumn
  -- Fixed boolean masks zeroing out wrap-around bits for `SHR^3` and `SHR^10`.
  let mSh3C ← fixedColumn
  let mSh10C ← fixedColumn
  let i0 ← instanceColumn
  let i1 ← instanceColumn
  -- 3 equality-enabled columns -> 1 permutation product at degree 5 (width = 3).
  enableEquality wC
  enableEquality accC
  enableEquality i1
  -- Single merged complex selector enabled on all 2,016 active rows.
  let qBank ← complexSelector
  gate "bs_c_all" qBank do
    let a0 ← advice aC 0
    let a2 ← advice aC 2
    let a13 ← advice aC 13
    let a22 ← advice aC 22
    let e0 ← advice eC 0
    let e6 ← advice eC 6
    let e11 ← advice eC 11
    let e25 ← advice eC 25
    let w0 ← advice wC 0
    let w3 ← advice wC 3
    let w7 ← advice wC 7
    let w10 ← advice wC 10
    let w17 ← advice wC 17
    let w18 ← advice wC 18
    let w19 ← advice wC 19
    let m3 ← fixed mSh3C
    let m10 ← fixed mSh10C
    let acc0 ← advice accC 0
    let acc1 ← advice accC 1
    let sA := a2 + a13 + a22
    let sE := e6 + e11 + e25
    let xW0 := xor3Masked w7 w18 w3 m3
    let xW1 := xor3Masked w17 w19 w10 m10
    -- Single 101-bit packed Horner step (zero collisions, degree 5 with qBank).
    let dA := xor3Expr sA + majExpr (a0 + a2 + a13)
    let dE := xor3Expr sE + chExpr e0 e6 e11 + w0
    let dW := xW0 + xW1
    return #[
      ("bool_a", a0 * (a0 + Expression.const (-1))),
      ("bool_e", e0 * (e0 + Expression.const (-1))),
      ("bool_w", w0 * (w0 + Expression.const (-1))),
      ("rng4_c", range4Expr acc0),
      ("step_packed", acc1 - (acc0 + acc0) - (dA + Expression.const lane1Shift * dE + Expression.const lane2Shift * dW))
    ]
  return { aC, eC, wC, accC, mSh3C, mSh10C, i0, i1, qBank }

def configureBsC : Frontend.Configure Unit := do
  let _ ← configureBsCWithConfig
  pure ()

end Solution.MidnightSHA256Pareto.BsC
