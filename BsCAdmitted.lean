import Challenge.MidnightSHA256Pareto.Admitted
import Solution.MidnightSHA256Pareto.BsCSynth
import Solution.MidnightSHA256Pareto.BsCCandidate
import Solution.MidnightSHA256Pareto.BsCShapes
import Solution.MidnightSHA256Pareto.BsCWitness

/-! # BS-C `Admitted` Sub-Obligations (`bsCCandidateSource`, `k = 11`, `usableRows = 2037`)

Discharges all kernel-decidable `Admitted` sub-obligations directly against `bsCCandidateSource`
(never unfolding `Backend.compile` twice in `whnf`):
- `supportedDomain`, `publicColumns`, `digestRows`, `lookupCounts`, `constantColumns = #[]`
- `points` (`pointsDistinct` on advice/fixed + `instanceSpanFits`)
- `fits` (`2008 ≤ 2037`, `+29` spare rows via `BsCShapes.bsCPlacedEnd_le_usable`)
- `v1Stated` (vacuous for `.simple` planner, plus `gateSpecs.all (!·.rows) = true`)
-/

namespace Solution.MidnightSHA256Pareto.BsCAdmitted
open Halo2 Midnight Challenge.MidnightSHA256Pareto
open Solution.MidnightSHA256Pareto.BsCSynth
open Solution.MidnightSHA256Pareto.BsCCandidate
open Solution.MidnightSHA256Pareto.BsCShapes
open Solution.MidnightSHA256Pareto.BsCWitness

theorem bsCCand_degree : bsCCandidateSource.degree = 5 := by decide +kernel
theorem bsCCand_blinding : bsCCandidateSource.blindingFactors = 10 := by decide +kernel
theorem bsCCand_usableRows : 2 ^ bsCK - (bsCCandidateSource.blindingFactors + 1) = 2037 := by
  decide +kernel

theorem bsCCand_supportedDomain :
    2 ^ bsCK * Keygen.nextPowerOfTwo (bsCCandidateSource.degree - 1) ≤ 2 ^ 32 := by
  decide +kernel

theorem bsCCand_publicColumns : bsCCandidateSource.numInstance = 2 := by
  decide +kernel

theorem bsCCand_digestRows :
    32 ≤ 2 ^ bsCK - (bsCCandidateSource.blindingFactors + 1) := by
  decide +kernel

theorem bsCCand_lookupCounts :
    bsCCandidateSource.lookups.all (fun lookup =>
      0 < lookup.inputs.size &&
        (2 ^ bsCK - (bsCCandidateSource.blindingFactors + 1)) * lookup.inputs.size < 2 ^ 32) = true := by
  decide +kernel

theorem bsCCand_constantColumns_empty :
    bsCCandidateSource.constantColumns = #[] := by
  decide +kernel

theorem bsCCand_constantsApart (ops : Operations F) :
    ∀ col ∈ bsCCandidateSource.constantColumns.toList,
      col ∉ ops.loadedTableColumns.map (·.index) ∧
        Rust.readsFixed bsCCandidateSource col = false ∧
        Rust.copiesUnwritten ops col = false := by
  intro col hcol
  simp [bsCCand_constantColumns_empty] at hcol

theorem bsCCand_points :
    (QueryResources.pointsDistinct bsCK bsCCandidateSource.finalize.adviceQueries &&
     QueryResources.pointsDistinct bsCK bsCCandidateSource.finalize.fixedQueries &&
     QueryResources.instanceSpanFits bsCK (2 ^ bsCK - (bsCCandidateSource.blindingFactors + 1))
       bsCCandidateSource.finalize.instanceQueries) = true := by
  decide +kernel

theorem bsCCand_fits :
    (bsCRegionStarts.zipWith (· + ·) bsCRegionHeights).foldl max 0 ≤
      2 ^ bsCK - (bsCCandidateSource.blindingFactors + 1) := by
  rw [bsCPlacedEnd_eq, bsCCand_usableRows]
  omega

theorem bsCCand_v1Stated_vacuous :
    bsCConcreteCandidate.planner = .v1 →
      bsCCandidateSource.gateSpecs.all (fun g => !g.rows) = true ∧
      bsCCandidateSource.lookups.toList.all (·.stated (Rust.operations bsCConcreteCandidate.compiled)) = true := by
  intro h
  cases h

theorem bsCCand_queryEvals : QueryResources.queryEvaluations bsCCandidateSource bsCK = 30 := by
  decide +kernel

theorem bsCCand_openedPolys : (WorkResources.counts bsCCandidateSource bsCK).openedPolynomials = 12 := by
  decide +kernel

/-- Bundle all source-level `Admitted` checks (everything except `admission` certificate). -/
theorem bsCCand_admitted_core :
    (2 ^ bsCK * Keygen.nextPowerOfTwo (bsCCandidateSource.degree - 1) ≤ 2 ^ 32) ∧
    bsCCandidateSource.numInstance = 2 ∧
    (32 ≤ 2 ^ bsCK - (bsCCandidateSource.blindingFactors + 1)) ∧
    bsCCandidateSource.lookups = #[] ∧
    bsCCandidateSource.constantColumns = #[] ∧
    bsCCandidateSource.gateSpecs.all (fun g => !g.rows) = true :=
  ⟨bsCCand_supportedDomain, bsCCand_publicColumns, bsCCand_digestRows,
   bsCCandidateSource_lookups_empty, bsCCand_constantColumns_empty,
   bsCCandidateSource_gateSpecs_owned⟩

end Solution.MidnightSHA256Pareto.BsCAdmitted
