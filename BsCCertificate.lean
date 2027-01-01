import Midnight.Chips.CertifiedCircuit
import Solution.MidnightSHA256Pareto.BsCSynth
import Solution.MidnightSHA256Pareto.BsCCandidate
import Solution.MidnightSHA256Pareto.BsCAdmitted

/-! # BS-C `CertifiedCircuit.Certificate` Sub-Obligations (`bsCCandidateSource`, `k = 11`, `.simple`)

Discharges the kernel-decidable fields of `Midnight.Chips.CertifiedCircuit.Certificate`
directly against `bsCCandidateSource`:
- `rows` (`10 + 3 = 13 ≤ 2048`)
- `planned` (`plannerFor bsCCandidateSource .simple` is `True`)
- `layoutConfig.usableRows = 2037`
- `fixedColumns.length = 2`, `permutationColumns.length = 3`, `constantColumn = none`
-/

namespace Solution.MidnightSHA256Pareto.BsCCertificate
open Halo2 Midnight Midnight.Chips
open Solution.MidnightSHA256Pareto.BsCSynth
open Solution.MidnightSHA256Pareto.BsCCandidate
open Solution.MidnightSHA256Pareto.BsCAdmitted

/-- `Certificate.rows`: `blindingFactors + 3 = 13 ≤ 2048 = 2^11`. -/
theorem bsCCand_rows :
    bsCCandidateSource.blindingFactors + 3 ≤ 2 ^ bsCK := by
  decide +kernel

/-- `Certificate.planned`: vacuous (`True`) under `.simple` planner. -/
theorem bsCCand_planned :
    CertifiedCircuit.plannerFor bsCCandidateSource .simple :=
  trivial

/-- `layoutConfig` usable rows matches `2037`. -/
theorem bsCCand_layoutConfig_usable :
    (CertifiedCircuit.layoutConfig bsCCandidateSource bsCK).usableRows = 2037 := by
  decide +kernel

/-- Exact fixed column count passed to `CopyLawful.Lawful`. -/
theorem bsCCand_fixedColumns_len :
    (CertifiedCircuit.fixedColumns bsCCandidateSource).length = 2 := by
  decide +kernel

/-- Exact equality-enabled column count passed to `CertifiedLayout` and `CopyLawful.Lawful`. -/
theorem bsCCand_permColumns_len :
    (CertifiedCircuit.permutationColumns bsCCandidateSource).length = 3 := by
  decide +kernel

/-- `BS-C` has no deferred constants column (`constantColumn = none`). -/
theorem bsCCand_constantColumn_none :
    bsCCandidateSource.constantColumn = none := by
  decide +kernel

/-- Exact `bsCCandidateSource.counts` summary (`4` advice, `2` fixed, `1` selector, `2` instance). -/
theorem bsCCand_counts_layout :
    bsCCandidateSource.counts.numAdviceColumns = 4 ∧
    bsCCandidateSource.counts.numFixedColumns = 2 ∧
    bsCCandidateSource.counts.numSelectors = 1 ∧
    bsCCandidateSource.counts.numInstanceColumns = 2 := by
  decide +kernel

/-- Exact `Certificate` configuration/row/layout/planned bundle. -/
theorem bsCCand_cert_scalar_bundle :
    (bsCCandidateSource.blindingFactors + 3 ≤ 2 ^ bsCK) ∧
    (CertifiedCircuit.layoutConfig bsCCandidateSource bsCK).usableRows = 2037 ∧
    (CertifiedCircuit.fixedColumns bsCCandidateSource).length = 2 ∧
    (CertifiedCircuit.permutationColumns bsCCandidateSource).length = 3 ∧
    bsCCandidateSource.constantColumn = none :=
  ⟨bsCCand_rows, bsCCand_layoutConfig_usable, bsCCand_fixedColumns_len,
   bsCCand_permColumns_len, bsCCand_constantColumn_none⟩

end Solution.MidnightSHA256Pareto.BsCCertificate
