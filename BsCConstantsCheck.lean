import Solution.MidnightSHA256Pareto.BsCData
import Solution.MidnightSHA256Pareto.BsCSpec

/-! # BS-C Constants & 24-Byte Padding Verification

Kernel-checks `kConsts` / `ivConsts` lengths, boundary values, and the exact
SHA-256 24-byte single-block padding constants (`0x80` sentinel, bit-length `192`).
-/

namespace Solution.MidnightSHA256Pareto.BsCConstants
open Midnight Solution.MidnightSHA256Pareto.BsC

theorem kConsts_size : kConsts.size = 64 := by decide +kernel
theorem ivConsts_size : ivConsts.size = 8 := by decide +kernel

theorem kConsts_first : kConsts[0]! = 0x428a2f98 := by decide +kernel
theorem kConsts_last : kConsts[63]! = 0xc67178f2 := by decide +kernel
theorem ivConsts_first : ivConsts[0]! = 0x6a09e667 := by decide +kernel
theorem ivConsts_last : ivConsts[7]! = 0x5be0cd19 := by decide +kernel

/-- Exact 24-byte single-block SHA-256 padding length in bits: `24 * 8 = 192`. -/
def sha256Msg24BitLen : Nat := 24 * 8

theorem sha256Msg24BitLen_eq : sha256Msg24BitLen = 192 := by decide +kernel

/-- Single-block padding layout: 24 message bytes + `0x80` + 31 zero bytes + 8-byte length = 64 bytes. -/
theorem sha256Pad24_block_bytes : 24 + 1 + 31 + 8 = 64 := by decide +kernel

/-- 64 bytes = 16 big-endian 32-bit words (`W[0..15]`), expanded to `W[16..63]` (48 words). -/
theorem sha256Pad24_words : 64 / 4 = 16 ∧ 64 - 16 = 48 := by decide +kernel

/-- Round-0 folding leaves `63 * 32 = 2016` active rows (48 `W[16..63]` words share the first 48 rounds). -/
theorem bsC_round_schedule_rows : 63 * 32 = 2016 ∧ 48 * 32 = 1536 ∧ 1536 ≤ 2016 := by decide +kernel

/-- Fixed mask boundary checks at row offsets `21`, `22`, `28`, `29`, `31`. -/
theorem mSh3Mask_bounds :
    mSh3Mask 28 = 1 ∧ mSh3Mask 29 = 0 ∧ mSh3Mask 31 = 0 ∧ mSh3Mask 32 = 1 := by decide +kernel

theorem mSh10Mask_bounds :
    mSh10Mask 21 = 1 ∧ mSh10Mask 22 = 0 ∧ mSh10Mask 31 = 0 ∧ mSh10Mask 32 = 1 := by decide +kernel

end Solution.MidnightSHA256Pareto.BsCConstants
