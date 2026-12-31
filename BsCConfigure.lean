import Midnight.SHA256.Semantics.Formal
import Solution.MidnightSHA256Pareto.BsCCircuit
import Solution.MidnightSHA256Pareto.BsCData
import Solution.MidnightSHA256Pareto.BsCSpec
import Solution.MidnightSHA256Pareto.BsCSynth

/-! # BS-C `Configure` & CleanMidnight Contract Bridge

Mirrors `Midnight/SHA256/Semantics/Formal.lean`'s `startCounts` / `configure` pattern
for `BS-C`, proving the exact `configure` metadata facts on `bsCSource` using `decide +kernel`.
-/

namespace Solution.MidnightSHA256Pareto.BsCConfigure
open Halo2 Midnight Midnight.Keygen Midnight.Frontend
open Midnight.SHA256.Semantics
open Solution.MidnightSHA256Pareto.BsC
open Solution.MidnightSHA256Pareto.BsCSynth

/-- `BS-C` compiled constraint system. -/
def bsCCS : CS := Frontend.compile configureBsC

/-- `BS-C` has zero lookup tables and zero lookup arguments. -/
theorem bsCCS_lookups_empty : bsCCS.lookups = #[] := by decide +kernel

/-- `BS-C` has exactly 1 owned gate (`bs_c_all`, `rows = false`). -/
theorem bsCCS_gate_count : bsCCS.gates.size = 1 := by decide +kernel

theorem bsCCS_gate_owned : bsCCS.gates.all (fun g => g.rows = false) = true := by
  decide +kernel

/-- `BS-C` enables equality on 3 columns (`wC`, `accC`, `i1`) -> 1 perm product at deg 5. -/
theorem bsCCS_perm_size : bsCCS.permutation.size = 3 := by decide +kernel

/-- `BS-C` column layout: 4 advice, 2 fixed masks, 1 complex selector, 2 instance. -/
theorem bsCCS_layout :
    bsCCS.numAdvice = 4 ∧ bsCCS.numFixed = 2 ∧ bsCCS.numSelectors = 1 ∧ bsCCS.numInstance = 2 := by
  decide +kernel

/-- `BS-C` domain support check at `k = 11`, `degree = 5`. -/
theorem bsCCS_domain_fits :
    2 ^ bsCK * Keygen.nextPowerOfTwo (bsCCS.degree - 1) ≤ 2 ^ 32 := by
  decide +kernel

/-- `BS-C` `startCounts` returns empty counts when run from `{}` (matches `Formal.lean`). -/
theorem bsC_startCounts_output (counts : ConfigureCounts) :
    Preimage.startCounts.output counts = counts := by
  rfl

/-- `BS-C` `Preimage.configure` preserves empty constants list. -/
theorem bsC_preimage_constants_empty :
    ((Preimage.configure ()).delta {}).constants = [] :=
  Preimage.configure_constants

end Solution.MidnightSHA256Pareto.BsCConfigure
