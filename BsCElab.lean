import Challenge.MidnightSHA256Pareto.Configured
import Challenge.Instances.MidnightSHA256Pareto.Interface
import Solution.MidnightSHA256Pareto.BsCSynth

/-! # BS-C `ElaboratedCircuit` Helper Lemmas (`bsCBlank 25` branch)

Follows `ConfiguredBaseline.lean` directly to discharge the `start ≠ {}` branch of
`instance elaborated` (all 12 `where` fields) for `bsCSynthesizeFrom main 25`.
-/

namespace Solution.MidnightSHA256Pareto.BsCElab
open Halo2 Midnight Challenge.MidnightSHA256Pareto
open Challenge.Instances.MidnightSHA256Pareto
open Solution.MidnightSHA256Pareto.BsCSynth

/-- Every operation in `bsCBlank n` is an empty region `.region "" []`. -/
theorem mem_bsCBlank {n : Nat} {i : RegionIndex} {operation : Operation F}
    (h : operation ∈ (bsCBlank n).operations i) : operation = .region "" [] :=
  (List.mem_replicate.mp h).2

/-- `regionCount` of `n` replicated empty regions is `n`. -/
theorem regionCount_replicate (n : Nat) :
    Operations.regionCount (List.replicate n (.region "" [] : Operation F)) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, Operations.regionCount, ih]
    omega

/-- `n` empty regions satisfy `ConsumedCellsAssigned` with empty read list. -/
theorem replicate_consumedCellsAssigned (n : Nat) (self : RegionIndex) :
    Operations.ConsumedCellsAssigned (List.replicate n (.region "" [] : Operation F)) self [] := by
  induction n generalizing self with
  | zero => exact .nil self []
  | succ n ih =>
    rw [List.replicate_succ, Operations.ConsumedCellsAssigned, Operations.assignedFrom_region_iff]
    exact ⟨RegionOperations.AssignedFrom.nil _, ih (self + 1)⟩

/-- `bsCBlank n` writes zero advice cells, so its advice writes are trivially distinct. -/
theorem bsCBlank_adviceWritesDistinct (n : Nat) (self : RegionIndex) :
    ((bsCBlank n).operations self).AdviceWritesDistinct := by
  rw [Operations.AdviceWritesDistinct, List.forall_iff_forall_mem]
  intro operation hoperation
  rw [mem_bsCBlank hoperation]
  exact List.nodup_nil

/-- `bsCBlank n` has no fixed writes. -/
theorem bsCBlank_hasNoFixedWrites (n : Nat) (self : RegionIndex) :
    ((bsCBlank n).operations self).HasNoFixedWrites := by
  rw [Operations.HasNoFixedWrites, List.forall_iff_forall_mem]
  intro operation hoperation
  rw [mem_bsCBlank hoperation]
  trivial

/-- `bsCBlank n` is registered against any gate/lookup/fixed/perm lists. -/
theorem bsCBlank_keygenRegistered (n : Nat) (self : RegionIndex)
    (gates : List (Gate F)) (lookups : List (LookupArgument F))
    (fixed : List (Column .fixed)) (perms : List AnyColumn) :
    ((bsCBlank n).operations self).KeygenRegistered gates lookups fixed perms := by
  rw [Operations.KeygenRegistered, List.forall_iff_forall_mem]
  intro operation hoperation
  rw [mem_bsCBlank hoperation]
  trivial

/-- `bsCBlank n` has trivially well-formed lookup activations. -/
theorem bsCBlank_lookupActivationsWellFormed (n : Nat) (self : RegionIndex) :
    ((bsCBlank n).operations self).LookupActivationsWellFormed := by
  rw [Operations.LookupActivationsWellFormed, List.forall_iff_forall_mem]
  intro operation hoperation
  rw [mem_bsCBlank hoperation]
  trivial

end Solution.MidnightSHA256Pareto.BsCElab
