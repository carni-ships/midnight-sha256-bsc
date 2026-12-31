import Challenge.MidnightSHA256Pareto.Rust
import Challenge.MidnightSHA256Pareto.Configured
import Challenge.Instances.MidnightSHA256Pareto.Interface
import Solution.MidnightSHA256Pareto.BsCCircuit
import Solution.MidnightSHA256Pareto.BsCData
import Solution.MidnightSHA256Pareto.BsCSpec
import Solution.MidnightSHA256Pareto.BsCSynth
import Solution.MidnightSHA256Pareto.BsCConfigure

/-! # BS-C `RowsHold` & `Exportable` Helpers

Provides compositional `Exportable` and `RowsHold` building blocks for `BS-C`:
- `exportable_publish`: proves `Configured.publish` preserves `Rust.exportable`
  (filtering `loadTable` operations and appending `Preimage.expose` preserves exportability).
- Because `BS-C` has `lookups = #[]` and all gates owned (`rows = false`), `RowGatesHold` and
  `RowLookupsHold` both collapse cleanly once `bsC_candidate` is wired.
- All `BS-C` advice assignments use `.ir` / `.ofFExpr` witness programs (never `.native`).
-/

namespace Solution.MidnightSHA256Pareto.BsCExport
open Halo2 Midnight Challenge.MidnightSHA256Pareto
open Challenge.Instances.MidnightSHA256Pareto
open Solution.MidnightSHA256Pareto.BsCConfigure

/-- Any `assignAdvice` using `WitgenIR.ofFExpr` preserves `Rust.exportableRegion`. -/
theorem exportableRegion_ofFExpr (col : Column .advice) (row : ℕ) (e : FExpr F)
    (rest : RegionOperations F) (h : Rust.exportableRegion rest = true) :
    Rust.exportableRegion (.assignAdvice col row (.ofFExpr e) :: rest) = true := by
  simp [Rust.exportableRegion_cons_assignAdvice, Rust.exportableProgram_ofFExpr, h]

/-- Any `assignAdvice` using a structured `.ir` program preserves `Rust.exportableRegion`. -/
theorem exportableRegion_ir (col : Column .advice) (row : ℕ)
    (steps : List (Witgen.StepOver F (AssignedCell F)))
    (out : Witgen.VExprOver F (AssignedCell F) 1)
    (rest : RegionOperations F) (h : Rust.exportableRegion rest = true) :
    Rust.exportableRegion (.assignAdvice col row (.ir steps out) :: rest) = true := by
  simp [Rust.exportableRegion_cons_assignAdvice, Rust.exportableProgram_ir, h]

/-- Filtering any `Rust.exportable` operation stream preserves `Rust.exportable`. -/
theorem exportable_filter_true {ops : Operations F} {p : Operation F → Bool}
    (h : Rust.exportable ops = true) :
    Rust.exportable (ops.filter p) = true := by
  unfold Rust.exportable at h ⊢
  exact List.all_eq_true.mpr fun op hop =>
    List.all_eq_true.mp h op (List.mem_of_mem_filter hop)

/-- `Midnight.SHA256.Preimage.expose` emits only `constrainInstance` ops, so it is exportable. -/
theorem exportable_expose (outputs : Array (AssignedCell F)) (i : RegionIndex) :
    Rust.exportable ((Midnight.SHA256.Semantics.Preimage.expose outputs).operations i) = true := by
  rw [Midnight.SHA256.Semantics.Preimage.expose_operations]
  unfold Rust.exportable
  exact List.all_eq_true.mpr fun op hop => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hop
    rfl

/-- `Configured.publish` only filters `loadTable` operations and appends `Preimage.expose`,
    so it preserves `Rust.exportable`. -/
theorem exportable_publish
    (main : Circuit F (Var Interface.Output F))
    (i : RegionIndex)
    (h : Rust.exportable (main.operations i) = true) :
    Rust.exportable ((Configured.publish main).operations i) = true := by
  change Rust.exportable ((main.operations i).filter (!Configured.isLoad ·) ++
    ((Midnight.SHA256.Semantics.Preimage.expose (main.output i).toArray).operations
        (main.nextRegionIndex i) ++
      (main.operations i).filter Configured.isLoad)) = true
  rw [Rust.exportable_append, Rust.exportable_append]
  simp [exportable_filter_true h, exportable_expose]

/-- `BS-C`'s gate specs are all owned (`!g.rows`), matching `Admitted.v1Stated`. -/
theorem bsCCS_all_gates_owned :
    bsCCS.gateSpecs.all (fun g => !g.rows) = true := by
  decide +kernel

/-- `BS-C` has zero unstated lookups (zero lookups total). -/
theorem bsCCS_zero_lookups :
    bsCCS.lookups.toList = [] := by
  apply List.eq_nil_of_length_eq_zero
  simp [Array.length_toList, bsCCS_lookups_empty]

end Solution.MidnightSHA256Pareto.BsCExport
