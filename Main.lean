import Challenge.MidnightSHA256Pareto.Resources
import Challenge.MidnightSHA256Pareto.QueryResources
import Challenge.MidnightSHA256Pareto.WorkResources
import Challenge.MidnightSHA256Pareto.RowResources
import Challenge.MidnightSHA256Pareto.Admitted
import Solution.MidnightSHA256Pareto.BsCCircuit
import Solution.MidnightSHA256Pareto.BsCData
import Solution.MidnightSHA256Pareto.BsCSpec
import Solution.MidnightSHA256Pareto.BsCSynth
import Solution.MidnightSHA256Pareto.BsCConfigure
import Solution.MidnightSHA256Pareto.BsCExport
import Solution.MidnightSHA256Pareto.BsCConstantsCheck
import Solution.MidnightSHA256Pareto.BsCTrace
import Solution.MidnightSHA256Pareto.BsCMain

/-! # BS-C v25: wire `BsCMain.lean` (24 exportable `assign_many_small` message-byte regions)

All 9 prior modules verified green on Lean 4.35.0 (`step_packed`, `pack3_inj`, `.simple` planner,
`24 + 1984 = 2008 ≤ 2037`, degree = 5, 0 lookups, 4 advice cols, 30 queryEvaluations).
-/

namespace Solution.MidnightSHA256Pareto
open Midnight Midnight.Keygen Midnight.Frontend
open Solution.MidnightSHA256Pareto.BsC
open Solution.MidnightSHA256Pareto.BsCSynth
open Solution.MidnightSHA256Pareto.BsCConfigure
open Solution.MidnightSHA256Pareto.BsCExport
open Solution.MidnightSHA256Pareto.BsCConstants
open Solution.MidnightSHA256Pareto.BsCTrace
open Solution.MidnightSHA256Pareto.BsCMain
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

/-- Verified query/opening counts at k = 11 (2048 rows). -/
theorem bsC_queryEvals : QueryResources.queryEvaluations bsCSource 11 = 30 := by decide +kernel
theorem bsC_querySets_exact : (QueryResources.querySets bsCSource 11).length = 9 := by decide +kernel
theorem bsC_eraseDups_exact : (QueryResources.querySets bsCSource 11).eraseDups.length = 5 := by decide +kernel
theorem bsC_openedPolys : (WorkResources.counts bsCSource 11).openedPolynomials = 12 := by decide +kernel

/-- Bounds on `step_packed` arithmetic counts. -/
theorem bsC_exprMuls_le45 : (WorkResources.counts bsCSource 11).expressionMultiplications ≤ 45 := by decide +kernel
theorem bsC_exprOps_le130 : (Resources.measure bsCSource 11).expressionOps ≤ 130 := by decide +kernel

/-- Verify BS-C gate ownership and empty lookups. -/
theorem bsC_gatesOwned : bsCSource.gates.all (fun g => g.rows = false) = true := by decide +kernel
theorem bsC_lookupsEmpty : bsCSource.lookups.isEmpty = true := by decide +kernel

/-- Admitted sub-obligations for `bsCSource` at `k = 11` (`usableRows = 2037`). -/
theorem bsC_supportedDomain :
    2 ^ 11 * Keygen.nextPowerOfTwo (bsCSource.degree - 1) ≤ 2 ^ 32 := by decide +kernel
theorem bsC_publicColumns : bsCSource.numInstance = 2 := by decide +kernel
theorem bsC_digestRows : 32 ≤ 2 ^ 11 - (bsCSource.blindingFactors + 1) := by decide +kernel
theorem bsC_lookupCounts :
    bsCSource.lookups.all (fun lookup =>
      0 < lookup.inputs.size && (2 ^ 11 - (bsCSource.blindingFactors + 1)) * lookup.inputs.size < 2 ^ 32) = true := by
  decide +kernel
theorem bsC_v1Stated_gates : bsCSource.gateSpecs.all (fun g => !g.rows) = true := by decide +kernel
theorem bsC_points :
    (QueryResources.pointsDistinct 11 bsCSource.finalize.adviceQueries &&
     QueryResources.pointsDistinct 11 bsCSource.finalize.fixedQueries &&
     QueryResources.instanceSpanFits 11 (2 ^ 11 - (bsCSource.blindingFactors + 1))
       bsCSource.finalize.instanceQueries) = true := by
  decide +kernel

/-- Smoke-check `BsCMain` message-byte regions (`length = 24`, `exportable`, fits `2008 ≤ 2037`). -/
example : bsCMsgOps.length = 24 := bsCMsgOps_length
example : Rust.exportable bsCMsgOps = true := bsCMsgOps_exportable
example : bsCMsgOps.length + bsCActiveRows ≤ bsCUsableRows := bsCMsgOps_plus_active_fits
example : bsCPlanner = .simple := bsCPlanner_is_simple

end Solution.MidnightSHA256Pareto
