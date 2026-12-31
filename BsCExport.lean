import Challenge.MidnightSHA256Pareto.Rust
import Solution.MidnightSHA256Pareto.BsCCircuit
import Solution.MidnightSHA256Pareto.BsCData
import Solution.MidnightSHA256Pareto.BsCSpec
import Solution.MidnightSHA256Pareto.BsCSynth
import Solution.MidnightSHA256Pareto.BsCConfigure

/-! # BS-C `RowsHold` & `Exportable` Helpers

Provides compositional `Exportable` and `RowsHold` building blocks for `BS-C`:
- Because `BS-C` has `lookups = #[]` and all gates owned (`rows = false`), `RowGatesHold` and
  `RowLookupsHold` both collapse cleanly once `bsC_candidate` is wired.
- All `BS-C` advice assignments use `.ir` / `.ofFExpr` witness programs (never `.native`).
-/

namespace Solution.MidnightSHA256Pareto.BsCExport
open Halo2 Midnight Challenge.MidnightSHA256Pareto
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
