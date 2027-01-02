import Midnight.Chips.OperationsLawful
import Solution.MidnightSHA256Pareto.BsCSynth
import Solution.MidnightSHA256Pareto.BsCMain
import Solution.MidnightSHA256Pareto.BsCCertRegions
import Solution.MidnightSHA256Pareto.BsCOpsLawful

/-! # BS-C `ActivationClosed` for the Full `1,984`-Row `step_packed` Region

Proves symbolically (zero `List.range 1984` unfolding) that any region body containing zero
`.enableGate` / `.enableLookup` operations has empty `OperationsLawful.localActivations`,
immediately closing `OperationsLawful.ActivationClosed` for `bsCStepBody bsCActiveRows rowF`.
-/

namespace Solution.MidnightSHA256Pareto.BsCActivation
open Halo2 Midnight Midnight.Chips
open Solution.MidnightSHA256Pareto.BsCSynth
open Solution.MidnightSHA256Pareto.BsCMain
open Solution.MidnightSHA256Pareto.BsCOpsLawful

/-- A region body with no `.enableGate` / `.enableLookup` operations has empty `localActivations`. -/
theorem activations_nil_of_noEnable (body : RegionOperations F)
    (h : body.Forall (fun op => isEnableOp op = false)) :
    OperationsLawful.localActivations body = [] := by
  induction body with
  | nil =>
    unfold OperationsLawful.localActivations Halo2.activations
    simp
  | cons op rest ih =>
    rw [List.forall_cons] at h
    rcases h with ⟨h1, h2⟩
    cases op <;> simp [isEnableOp] at h1
    all_goals
      unfold OperationsLawful.localActivations Halo2.activations at ih ⊢
      simpa using ih h2

/-- The full `nRows` `step_packed` body satisfies `ActivationClosed` vacuously. -/
theorem bsCStepBody_activationClosed (gates : List (Gate F)) (lookups : List (LookupArgument F))
    (nRows : Nat) (rowF : Nat → FExpr F × FExpr F × FExpr F × FExpr F) :
    OperationsLawful.ActivationClosed gates lookups (bsCStepBody nRows rowF) := by
  unfold OperationsLawful.ActivationClosed
  rw [activations_nil_of_noEnable (bsCStepBody nRows rowF) (bsCStepBody_noEnable nRows rowF)]
  trivial

attribute [local irreducible] bsCStepBody in
/-- Specialization of `bsCStepBody_activationClosed` to `bsCActiveRows = 1984`. -/
theorem bsC_active_activationClosed (gates : List (Gate F)) (lookups : List (LookupArgument F))
    (rowF : Nat → FExpr F × FExpr F × FExpr F × FExpr F) :
    OperationsLawful.ActivationClosed gates lookups (bsCStepBody bsCActiveRows rowF) :=
  bsCStepBody_activationClosed gates lookups bsCActiveRows rowF

end Solution.MidnightSHA256Pareto.BsCActivation
