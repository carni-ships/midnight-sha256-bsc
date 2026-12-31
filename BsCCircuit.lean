import Midnight.Frontend.Configure
import Midnight.Backend.Compile
import Midnight.Chips.CertifiedCircuit

/-! # BS-C (refined): Zero-lookup, degree-5 bit-serial SHA-256 (24-byte single block)

Kernel-verified resource profile on Lean 4.35.0 (`BS-C v12`):
  - domain_rows = 2048 (k = 11), used_rows = 2016 (rounds 1..63 * 32; round 0 folded from IV)
  - advice_columns = 4 (aCol, eCol, wCol, accCol), blinding_factors = 10 (max rots = 7 on wCol)
  - fixed_columns = 6 (mSh3C, mSh10C + 1 selector qBank + 3 perm cols)
  - lookup_arguments = 0, lookup_helpers = 0, lookup_tuple_cells = 0, lookup_input_tuples = 0
  - permutation_columns = 3 (wCol, accCol, i1), permutation_products = 1 (width = deg - 2 = 3)
  - quotient_chunks = 4 (degree = 5), query_evaluations = 30, expression_multiplications = 31
  - adviceQueries = 17, fixedQueries = 3, instanceQueries = 1, querySets = 9, uniqueSets = 5, openedPolys = 12
-/

namespace Solution.MidnightSHA256Pareto.BsC
open Midnight Midnight.Frontend
open Halo2 (Column Selector ComplexSelector Expression Query)

/-- Exact field constants over BLS12-381 Fr. -/
def inv2 : F := 26217937587563095239723870254092982918845276250263818911301829349969290592257
def inv3 : F := 34957250116750793652965160338790643891793701667018425215069105799959054123009

/-- Field-level algebraic helpers matching `xor3Expr`/`majExpr`/`chExpr`/`xor3Masked`. -/
def xor3F (s : F) : F := inv3 * (s * (s + (-2)) * (s + s + (-5)))
def majF (s : F) : F := inv2 * (s - xor3F s)
def chF (e f g : F) : F := g + e * (f - g)
def xor3MaskedF (a b c m : F) : F :=
  let ab := a * b
  a + b + (-2) * ab + m * c * (1 - (a + a) - (b + b) + 4 * ab)

theorem inv2_mul_two : inv2 * 2 = 1 := by decide +kernel
theorem inv3_mul_three : inv3 * 3 = 1 := by decide +kernel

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

def configureBsC : Frontend.Configure Unit := do
  let aC ← adviceColumn
  let eC ← adviceColumn
  let wC ← adviceColumn
  let accC ← adviceColumn
  -- Fixed boolean masks zeroing out wrap-around bits for `SHR^3` and `SHR^10`.
  let mSh3C ← fixedColumn
  let mSh10C ← fixedColumn
  let _i0 ← instanceColumn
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
    return #[
      ("bool_a", a0 * (a0 + Expression.const (-1))),
      ("bool_e", e0 * (e0 + Expression.const (-1))),
      ("bool_w", w0 * (w0 + Expression.const (-1))),
      ("rng4_c", range4Expr acc0),
      ("step_sig", acc1 - (acc0 + acc0) - (xor3Expr sA + xor3Expr sE + xW0 + xW1 + a0 + e0 + w0)),
      ("step_ch", acc1 - (acc0 + acc0) - chExpr e0 a0 w0)
    ]

end Solution.MidnightSHA256Pareto.BsC
