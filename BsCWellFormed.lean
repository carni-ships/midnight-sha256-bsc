import Midnight.Keygen.ConfigureLawful
import Solution.MidnightSHA256Pareto.BsCCandidate

/-!
# BS-C `CS.WellFormed` Certificate (`BsCWellFormed.lean`)

Discharges all 14 fields of `Midnight.Keygen.CS.WellFormed` directly on
`bsCCandidateSource` via kernel reduction (`decide +kernel`), closing the final
`configuration` field needed for `CertifiedCircuit.Certificate`.
-/

namespace Solution.MidnightSHA256Pareto.BsCWellFormed

open Midnight.Keygen
open Solution.MidnightSHA256Pareto.BsCCandidate

theorem bsCCand_source : bsCCandidateSource.selectorFixedStart = none := by
  decide +kernel

theorem bsCCand_noErrors : bsCCandidateSource.errors = #[] := by
  decide +kernel

theorem bsCCand_advice_alloc :
    QueryLayout.Allocated bsCCandidateSource.numAdvice bsCCandidateSource.adviceQueries := by
  decide +kernel

theorem bsCCand_fixed_alloc :
    QueryLayout.Allocated bsCCandidateSource.numFixed bsCCandidateSource.fixedQueries := by
  decide +kernel

theorem bsCCand_instance_alloc :
    QueryLayout.Allocated bsCCandidateSource.numInstance bsCCandidateSource.instanceQueries := by
  decide +kernel

set_option maxHeartbeats 800000 in
theorem bsCCand_gates_lawful :
    bsCCandidateSource.gateSpecs.Forall (GateSpec.Lawful bsCCandidateSource) := by
  haveI : DecidablePred (GateSpec.Lawful bsCCandidateSource) := fun g => by
    unfold GateSpec.Lawful
    infer_instance
  decide +kernel

theorem bsCCand_lookups_lawful :
    bsCCandidateSource.lookups.toList.Forall (BatchedLookup.Lawful bsCCandidateSource) := by
  rw [bsCCandidateSource_lookups_empty]
  simp

theorem bsCCand_permutation_lawful :
    bsCCandidateSource.permutation.toList.Nodup ∧
      bsCCandidateSource.permutation.toList.Forall bsCCandidateSource.RegistersPermutation := by
  decide +kernel

theorem bsCCand_trashComplex :
    bsCCandidateSource.trashcans.toList.Forall (fun g => g.selector.simple = false) := by
  decide +kernel

theorem bsCCand_trashNonempty :
    bsCCandidateSource.trashcans.toList.Forall (fun g => 0 < g.constraints.size) := by
  decide +kernel

theorem bsCCand_trashSelected :
    bsCCandidateSource.trashcans.toList.Forall (fun g => g.raw = false) := by
  decide +kernel

theorem bsCCand_selectorKinds :
    bsCCandidateSource.selectorUses.Forall (fun q =>
      bsCCandidateSource.selectorUses.Forall (fun r => q.index = r.index → q.simple = r.simple)) := by
  decide +kernel

theorem bsCCand_constants_wf : bsCCandidateSource.ConstantsWellFormed := by
  decide +kernel

set_option maxHeartbeats 800000 in
theorem bsCCand_validated : bsCCandidateSource.validate.isOk = true := by
  decide +kernel

/-- Complete `Midnight.Keygen.CS.WellFormed` certificate for `bsCCandidateSource`. -/
theorem bsCCand_wellFormed : bsCCandidateSource.WellFormed where
  source := bsCCand_source
  noErrors := bsCCand_noErrors
  advice := bsCCand_advice_alloc
  fixed := bsCCand_fixed_alloc
  instanceQueries := bsCCand_instance_alloc
  gates := bsCCand_gates_lawful
  lookups := bsCCand_lookups_lawful
  permutation := bsCCand_permutation_lawful
  trashComplex := bsCCand_trashComplex
  trashNonempty := bsCCand_trashNonempty
  trashSelected := bsCCand_trashSelected
  selectorKinds := bsCCand_selectorKinds
  constants := bsCCand_constants_wf
  validated := bsCCand_validated

end Solution.MidnightSHA256Pareto.BsCWellFormed
