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
import Solution.MidnightSHA256Pareto.BsCBridge
import Solution.MidnightSHA256Pareto.BsCElab
import Solution.MidnightSHA256Pareto.BsCCandidate
import Solution.MidnightSHA256Pareto.BsCShapes
import Solution.MidnightSHA256Pareto.BsCWitness
import Solution.MidnightSHA256Pareto.BsCAdmitted
import Solution.MidnightSHA256Pareto.BsCCertificate
import Solution.MidnightSHA256Pareto.BsCCertLayout
import Solution.MidnightSHA256Pareto.BsCCertOps
import Solution.MidnightSHA256Pareto.BsCCertRegions
import Solution.MidnightSHA256Pareto.BsCOpsLawful
import Solution.MidnightSHA256Pareto.BsCActivation
import Solution.MidnightSHA256Pareto.BsCOpsLawfulFull
import Solution.MidnightSHA256Pareto.BsCCopyLawful
import Solution.MidnightSHA256Pareto.BsCLayout
import Solution.MidnightSHA256Pareto.BsCWellFormed

/-! # BS-C v41: add `BsCCopyLawful.lean` (full `CopyLawful.Lawful` proof)

Single-target `Solution.MidnightSHA256Pareto.Main` build (`concurrency: cancel-in-progress: true`).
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
open Solution.MidnightSHA256Pareto.BsCBridge
open Solution.MidnightSHA256Pareto.BsCElab
open Solution.MidnightSHA256Pareto.BsCCandidate
open Solution.MidnightSHA256Pareto.BsCShapes
open Solution.MidnightSHA256Pareto.BsCWitness
open Solution.MidnightSHA256Pareto.BsCAdmitted
open Solution.MidnightSHA256Pareto.BsCCertificate
open Solution.MidnightSHA256Pareto.BsCCertLayout
open Solution.MidnightSHA256Pareto.BsCCertOps
open Solution.MidnightSHA256Pareto.BsCCertRegions
open Solution.MidnightSHA256Pareto.BsCOpsLawful
open Solution.MidnightSHA256Pareto.BsCActivation
open Solution.MidnightSHA256Pareto.BsCOpsLawfulFull
open Solution.MidnightSHA256Pareto.BsCCopyLawful
open Solution.MidnightSHA256Pareto.BsCLayout
open Solution.MidnightSHA256Pareto.BsCWellFormed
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

/-- Smoke-check all `BS-C` contract modules. -/
example (rowF : Nat → Halo2.FExpr F × Halo2.FExpr F × Halo2.FExpr F × Halo2.FExpr F) :
    (bsCAllOps rowF).length = 25 := bsCAllOps_regionCount rowF
example (rowF : Nat → Halo2.FExpr F × Halo2.FExpr F × Halo2.FExpr F × Halo2.FExpr F) :
    Rust.exportable (bsCAllOps rowF) = true := bsCAllOps_exportable rowF
example : bsCMsgOps.length + bsCActiveRows ≤ bsCUsableRows := bsCMsgOps_plus_active_fits
example : bsCPlanner = .simple := bsCPlanner_is_simple
example (m : Midnight.SHA256.Spec.Message) :
    Midnight.SHA256.Semantics.Feedforward.expected Specs.SHA256.H0
      (Specs.SHA256.sha256Compress Specs.SHA256.H0
        (Specs.SHA256.messageSchedule (Midnight.SHA256.Spec.block m))) =
      Midnight.SHA256.Spec.hashWords m := bsC_feedforward_eq_hashWords m

example (n : Nat) (self : Halo2.RegionIndex) :
    ((bsCBlank n).operations self).AdviceWritesDistinct := bsCBlank_adviceWritesDistinct n self
example (n : Nat) :
    Halo2.Operations.regionCount (List.replicate n (.region "" [] : Halo2.Operation F)) = n :=
  regionCount_replicate n

example (rowF : Nat → Halo2.FExpr F × Halo2.FExpr F × Halo2.FExpr F × Halo2.FExpr F) :
    Rust.Exportable (candidate rowF).compiled := bsC_exportable rowF
example : (bsCRegionStarts.zipWith (· + ·) bsCRegionHeights).foldl max 0 = 2008 := bsCPlacedEnd_eq
example : (bsCStepBody bsCActiveRows bsCRowF).length = 11904 := bsCConcrete_stepBody_length
example : Rust.Exportable bsCConcreteCandidate.compiled := bsCConcrete_exportable
example (hG : bsCConcreteCandidate.compiled.source.gateSpecs.all (fun g => !g.rows) = true)
    (hL : bsCConcreteCandidate.compiled.source.lookups = #[]) :
    Rust.RowsHold bsCConcreteCandidate.compiled := bsCConcrete_rowsHold hG hL
example :
    (2 ^ bsCK * Keygen.nextPowerOfTwo (bsCCandidateSource.degree - 1) ≤ 2 ^ 32) ∧
    bsCCandidateSource.numInstance = 2 ∧
    (32 ≤ 2 ^ bsCK - (bsCCandidateSource.blindingFactors + 1)) ∧
    bsCCandidateSource.lookups = #[] ∧
    bsCCandidateSource.constantColumns = #[] ∧
    bsCCandidateSource.gateSpecs.all (fun g => !g.rows) = true := bsCCand_admitted_core
example :
    (bsCCandidateSource.blindingFactors + 3 ≤ 2 ^ bsCK) ∧
    (Midnight.Chips.CertifiedCircuit.layoutConfig bsCCandidateSource bsCK).usableRows = 2037 ∧
    (Midnight.Chips.CertifiedCircuit.fixedColumns bsCCandidateSource).length = 2 ∧
    (Midnight.Chips.CertifiedCircuit.permutationColumns bsCCandidateSource).length = 3 ∧
    bsCCandidateSource.constantColumn = none := bsCCand_cert_scalar_bundle
example (rowF : Nat → Halo2.FExpr F × Halo2.FExpr F × Halo2.FExpr F × Halo2.FExpr F) :
    Midnight.Chips.CopyLawful.ConstantsPlaced (bsCAllOps rowF) none bsCUsableRows .simple :=
  bsCAllOps_constantsPlaced rowF
example (rowF : Nat → Halo2.FExpr F × Halo2.FExpr F × Halo2.FExpr F × Halo2.FExpr F) :
    (Midnight.Chips.OperationsLawful.tableColumns (bsCAllOps rowF)).Nodup :=
  bsCAllOps_tablesDistinct rowF
example (region : Nat) (rowF : Nat → Halo2.FExpr F × Halo2.FExpr F × Halo2.FExpr F × Halo2.FExpr F) :
    Midnight.Chips.OperationsLawful.instanceCopiesLocal region (bsCStepBody bsCActiveRows rowF) = true :=
  bsCStepBody_instanceCopiesLocal region bsCActiveRows rowF
attribute [local irreducible] bsCStepBody in
example (counts : Halo2.ConfigureCounts)
    (hAdv : counts.numAdviceColumns = 4) (hFix : counts.numFixedColumns = 2)
    (rowF : Nat → Halo2.FExpr F × Halo2.FExpr F × Halo2.FExpr F × Halo2.FExpr F) :
    (bsCStepBody bsCActiveRows rowF).Forall
      (Midnight.Chips.OperationsLawful.InstructionValid counts bsCMsgRows bsCUsableRows) :=
  bsC_active_instructionValid counts hAdv hFix rowF
attribute [local irreducible] bsCStepBody in
example (rowF : Nat → Halo2.FExpr F × Halo2.FExpr F × Halo2.FExpr F × Halo2.FExpr F) :
    (Halo2.indexedRegions (bsCAllOps rowF) 0).1.length = 25 :=
  bsCAllOps_indexedRegions_len rowF
attribute [local irreducible] bsCStepBody in
example (gates : List (Halo2.Gate F)) (lookups : List (Halo2.LookupArgument F))
    (rowF : Nat → Halo2.FExpr F × Halo2.FExpr F × Halo2.FExpr F × Halo2.FExpr F) :
    Midnight.Chips.OperationsLawful.ActivationClosed gates lookups
      (bsCStepBody bsCActiveRows rowF) :=
  bsC_active_activationClosed gates lookups rowF
attribute [local irreducible] bsCStepBody in
example (gates : List (Halo2.Gate F)) (lookups : List (Halo2.LookupArgument F))
    (counts : Halo2.ConfigureCounts)
    (hAdv : counts.numAdviceColumns = 4) (hFix : counts.numFixedColumns = 2)
    (rowF : Nat → Halo2.FExpr F × Halo2.FExpr F × Halo2.FExpr F × Halo2.FExpr F) :
    Midnight.Chips.OperationsLawful.Lawful (bsCAllOps rowF) gates lookups counts
      bsCRegionStarts bsCUsableRows :=
  bsCAllOps_lawful gates lookups counts hAdv hFix rowF
attribute [local irreducible] bsCStepBody in
example (gates : List (Halo2.Gate F)) (lookups : List (Halo2.LookupArgument F))
    (fixed : List (Halo2.Column .fixed)) (permutation : List Halo2.Layout.ColRef)
    (starts : List Nat)
    (hFix0 : (⟨0⟩ : Halo2.Column .fixed) ∈ fixed) (hFix1 : (⟨1⟩ : Halo2.Column .fixed) ∈ fixed)
    (rowF : Nat → Halo2.FExpr F × Halo2.FExpr F × Halo2.FExpr F × Halo2.FExpr F) :
    Midnight.Chips.CopyLawful.Lawful (bsCAllOps rowF) gates lookups fixed permutation
      starts bsCUsableRows none .simple :=
  bsCAllOps_copyLawful gates lookups fixed permutation starts hFix0 hFix1 rowF

attribute [local irreducible] bsCStepBody in
example
    (cfg : Midnight.Chips.Layout.Config)
    (permCols : List Halo2.Layout.ColRef)
    (hconst : cfg.constant = none)
    (hnumFixed : cfg.numFixed = 2)
    (husable_le : cfg.usableRows ≤ cfg.rows)
    (rowF : Nat → Halo2.FExpr F × Halo2.FExpr F × Halo2.FExpr F × Halo2.FExpr F)
    (hstep : Halo2.Layout.place (Midnight.Chips.Layout.simpleStarts (bsCAllOps rowF)) 24 +
      bsCActiveRows ≤ cfg.usableRows) :
    Midnight.Chips.Layout.CertifiedLayout (bsCAllOps rowF) permCols cfg .simple :=
  bsCAllOps_certifiedLayout cfg permCols hconst hnumFixed husable_le rowF hstep
example : Solution.MidnightSHA256Pareto.BsCCandidate.bsCCandidateSource.WellFormed :=
  Solution.MidnightSHA256Pareto.BsCWellFormed.bsCCand_wellFormed

end Solution.MidnightSHA256Pareto
