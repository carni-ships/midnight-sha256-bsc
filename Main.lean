import Challenge.MidnightSHA256Pareto.Resources
import Challenge.MidnightSHA256Pareto.QueryResources
import Challenge.MidnightSHA256Pareto.WorkResources
import Challenge.MidnightSHA256Pareto.RowResources
import Challenge.MidnightSHA256Pareto.Admitted
import Solution.MidnightSHA256Pareto.BsCCircuit
import Solution.MidnightSHA256Pareto.BsCData

/-! # BS-C v13: prove Admitted sub-obligations and bisect exact `expressionOps`

Zero-lookup, degree-5 bit-serial SHA-256 (24-byte single block).
Builds on BS-C v12 (all 20 CS/resource theorems green on Lean 4.35.0):
  - Adds `Admitted` sub-proofs directly on `bsCSource` (`supportedDomain`, `publicColumns`,
    `digestRows`, `lookupCounts`, `v1Stated`, `pointsDistinct`).
  - Bisects exact `expressionOps ∈ {97,98,99,100}` via `bsC_exprOps_le98`.
  - Compiles new algebraic soundness lemmas (`xor3F_0..3`, `majF_0..3`, `chF_correct`, `xor3MaskedF_correct`).
-/

namespace Solution.MidnightSHA256Pareto
open Midnight Midnight.Keygen Midnight.Frontend
open Solution.MidnightSHA256Pareto.BsC
open Challenge.MidnightSHA256Pareto

/-- Compiled BS-C constraint system. -/
def bsCSource : CS := Frontend.compile configureBsC

/-- Verified core CS structural counts. -/
theorem bsC_degree : bsCSource.degree = 5 := by decide +kernel
theorem bsC_blinding : bsCSource.blindingFactors = 10 := by decide +kernel
theorem bsC_adviceCols : bsCSource.numAdvice = 4 := by decide +kernel
theorem bsC_fixedCols : bsCSource.numFixed = 2 := by decide +kernel
theorem bsC_selectors : bsCSource.numSelectors = 1 := by decide +kernel
theorem bsC_gatesSize : bsCSource.gates.size = 1 := by decide +kernel
theorem bsC_lookupsSize : bsCSource.lookups.size = 0 := by decide +kernel
theorem bsC_permSize : bsCSource.permutation.size = 3 := by decide +kernel
theorem bsC_adviceQueries : bsCSource.finalize.adviceQueries.size = 17 := by decide +kernel
theorem bsC_fixedQueries : bsCSource.finalize.fixedQueries.size = 3 := by decide +kernel
theorem bsC_instanceQueries : bsCSource.finalize.instanceQueries.size = 1 := by decide +kernel

/-- Verified resource counts at k = 11 (2048 rows). -/
theorem bsC_queryEvals : QueryResources.queryEvaluations bsCSource 11 = 30 := by decide +kernel
theorem bsC_exprMuls : (WorkResources.counts bsCSource 11).expressionMultiplications = 31 := by decide +kernel
theorem bsC_querySets_exact : (QueryResources.querySets bsCSource 11).length = 9 := by decide +kernel
theorem bsC_eraseDups_exact : (QueryResources.querySets bsCSource 11).eraseDups.length = 5 := by decide +kernel
theorem bsC_openedPolys : (WorkResources.counts bsCSource 11).openedPolynomials = 12 := by decide +kernel

/-- Bisect exact `expressionOps ∈ {97, 98, 99, 100}`. -/
theorem bsC_exprOps_le98 : (Resources.measure bsCSource 11).expressionOps ≤ 98 := by decide +kernel

/-- Verify BS-C gate ownership and empty lookups. -/
theorem bsC_gatesOwned : bsCSource.gates.all (fun g => g.rows = false) = true := by decide +kernel
theorem bsC_lookupsEmpty : bsCSource.lookups.isEmpty = true := by decide +kernel

/-- Empty lookup list trivially satisfies row lookups. -/
theorem bsC_rowLookupsHold : ∀ l ∈ bsCSource.lookups.toList, l.inputs.size = 0 := by
  intro l hl
  have hNil : bsCSource.lookups.toList = [] := by
    apply List.eq_nil_of_length_eq_zero
    simpa [Array.length_toList] using bsC_lookupsSize
  rw [hNil] at hl
  cases hl

/-- Admitted sub-obligations for `bsCSource` at `k = 11` (`usableRows = 2037`). -/
theorem bsC_supportedDomain :
    2 ^ 11 * Keygen.nextPowerOfTwo (bsCSource.degree - 1) ≤ 2 ^ 32 := by decide +kernel

theorem bsC_publicColumns : bsCSource.numInstance = 2 := by decide +kernel

theorem bsC_digestRows : 32 ≤ 2 ^ 11 - (bsCSource.blindingFactors + 1) := by decide +kernel

theorem bsC_lookupCounts :
    bsCSource.lookups.all (fun lookup =>
      0 < lookup.inputs.size && (2 ^ 11 - (bsCSource.blindingFactors + 1)) * lookup.inputs.size < 2 ^ 32) = true := by
  decide +kernel

theorem bsC_v1Stated_gates :
    bsCSource.gateSpecs.all (fun g => !g.rows) = true := by decide +kernel

theorem bsC_points :
    (QueryResources.pointsDistinct 11 bsCSource.finalize.adviceQueries &&
     QueryResources.pointsDistinct 11 bsCSource.finalize.fixedQueries &&
     QueryResources.instanceSpanFits 11 (2 ^ 11 - (bsCSource.blindingFactors + 1))
       bsCSource.finalize.instanceQueries) = true := by
  decide +kernel

end Solution.MidnightSHA256Pareto
