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

private theorem bsCCand_gate_lawful_of_valid (g : GateSpec)
    (h1 : g.SelectorsAllocated bsCCandidateSource)
    (h2 : g.queries.toList.Forall (fun q => queryAtom q = true ∧ bsCCandidateSource.RegistersQuery q))
    (h3 : g.constraints.toList.Forall (fun c =>
      (g.rows || g.bodyValid c.2) = true ∧
        c.2.declared (g.queries.toList.map (fun q => (Halo2.Expression.var q : Halo2.Expression Halo2.Query))) = true)) :
    GateSpec.Lawful bsCCandidateSource g := by
  refine ⟨h1, h2, ?_⟩
  rw [List.forall_iff_forall_mem] at h3 ⊢
  intro c hc
  obtain ⟨hv, hd⟩ := h3 c hc
  exact ⟨hv, (Halo2.Expression.declared_iff c.2 _).mp hd⟩

set_option maxHeartbeats 800000 in
theorem bsCCand_gates_lawful :
    bsCCandidateSource.gateSpecs.Forall (GateSpec.Lawful bsCCandidateSource) := by
  rw [List.forall_iff_forall_mem]
  intro g hg
  apply bsCCand_gate_lawful_of_valid
  · exact List.forall_iff_forall_mem.mp (by decide +kernel : bsCCandidateSource.gateSpecs.Forall (·.SelectorsAllocated bsCCandidateSource)) g hg
  · exact List.forall_iff_forall_mem.mp (by decide +kernel : bsCCandidateSource.gateSpecs.Forall fun g => g.queries.toList.Forall (fun q => queryAtom q = true ∧ bsCCandidateSource.RegistersQuery q)) g hg
  · exact List.forall_iff_forall_mem.mp (by decide +kernel : bsCCandidateSource.gateSpecs.Forall fun g => g.constraints.toList.Forall (fun c => (g.rows || g.bodyValid c.2) = true ∧ c.2.declared (g.queries.toList.map (fun q => (Halo2.Expression.var q : Halo2.Expression Halo2.Query))) = true)) g hg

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

set_option maxHeartbeats 1600000 in
theorem bsCCand_validated : bsCCandidateSource.validate.isOk = true := by
  decide +kernel

set_option maxHeartbeats 400000 in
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
