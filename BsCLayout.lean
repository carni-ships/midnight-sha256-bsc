import Midnight.Chips.Layout
import Midnight.Chips.LayoutLawful
import Solution.MidnightSHA256Pareto.BsCMain
import Solution.MidnightSHA256Pareto.BsCSynth
import Solution.MidnightSHA256Pareto.BsCOpsLawful
import Solution.MidnightSHA256Pareto.BsCActivation
import Solution.MidnightSHA256Pareto.BsCShapes

/-!
# BS-C `Midnight.Chips.Layout.CertifiedLayout` Proof (`BsCLayout.lean`)

Discharges `Midnight.Chips.Layout.CertifiedLayout` for `bsCAllOps rowF` under `.simple`:
- `bsCAllOps_tableFixed_nil`: zero `.loadTable` ops so `tableFixed = []`.
- `bsCAllOps_sourceActivations_nil`: zero enable ops so `sourceActivations = []`.
- `bsCAllOps_regionAssignFixed_lawful`: every fixed write in `bsCStepRowOps` writes
  column `⟨0⟩` or `⟨1⟩` (`< 2`) at row `start + r < start + bsCActiveRows ≤ usable`.
- `bsCAllOps_certifiedLayout`: bundles `LayoutLawful.CertifiedFixed` into
  `Midnight.Chips.Layout.CertifiedLayout`.
-/

namespace Solution.MidnightSHA256Pareto.BsCLayout

open Midnight
open Midnight.Chips
open Halo2
open Solution.MidnightSHA256Pareto.BsCMain
open Solution.MidnightSHA256Pareto.BsCSynth
open Solution.MidnightSHA256Pareto.BsCOpsLawful
open Solution.MidnightSHA256Pareto.BsCActivation
open Solution.MidnightSHA256Pareto.BsCShapes

private theorem indexedRegions_msg_append_eq (l : List (Fin 24)) (k : Nat)
    (stepName : String) (stepBody : RegionOperations F) :
    (indexedRegions (l.map bsCMsgRegionOp ++ [.region stepName stepBody]) k).1 =
      (indexedRegions (l.map bsCMsgRegionOp) k).1 ++ [(k + l.length, stepBody)] := by
  induction l generalizing k with
  | nil => simp [indexedRegions]
  | cons i rest ih =>
    simp [indexedRegions, bsCMsgRegionOp, ih, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- `bsCAllOps rowF` emits zero `.loadTable` ops, so `tableFixed` is empty. -/
theorem bsCAllOps_tableFixed_nil (usable : Nat)
    (rowF : Nat → FExpr F × FExpr F × FExpr F × FExpr F) :
    Halo2.Layout.tableFixed scalarNat usable (bsCAllOps rowF) = [] := by
  unfold bsCAllOps bsCMsgOps
  have hmsg : ∀ (l : List (Fin 24)),
      Halo2.Layout.tableFixed scalarNat usable (l.map bsCMsgRegionOp) = [] := by
    intro l
    induction l with
    | nil => rfl
    | cons i rest ih =>
      simp only [List.map_cons, bsCMsgRegionOp, Halo2.Layout.tableFixed, ih]
  have happ : ∀ (xs ys : Operations F),
      Halo2.Layout.tableFixed scalarNat usable (xs ++ ys) =
        Halo2.Layout.tableFixed scalarNat usable xs ++
          Halo2.Layout.tableFixed scalarNat usable ys := by
    intro xs ys
    induction xs with
    | nil => rfl
    | cons x rest ih =>
      cases x with
      | loadTable tbl values =>
        simp only [List.cons_append, Halo2.Layout.tableFixed, ih, List.append_assoc]
      | region name body =>
        simp only [List.cons_append, Halo2.Layout.tableFixed, ih]
      | constrainInstance cell col row =>
        simp only [List.cons_append, Halo2.Layout.tableFixed, ih]
  rw [happ, hmsg]
  simp only [List.nil_append, Halo2.Layout.tableFixed]

private theorem activations_single_noEnable (starts : List Nat) (idx : Nat)
    (body : RegionOperations F)
    (h : body.Forall (fun op => isEnableOp op = false)) :
    Halo2.activations starts [(idx, body)] = [] := by
  induction body with
  | nil => simp [Halo2.activations]
  | cons op rest ih =>
    rw [List.forall_cons] at h
    rcases h with ⟨h1, h2⟩
    cases op <;> simp [isEnableOp] at h1
    all_goals
      simpa [Halo2.activations] using ih h2

attribute [local irreducible] bsCStepBody in
/-- `bsCAllOps rowF` emits zero selector activations under `.simple`. -/
theorem bsCAllOps_sourceActivations_nil
    (rowF : Nat → FExpr F × FExpr F × FExpr F × FExpr F) :
    Layout.sourceActivations (bsCAllOps rowF) none .simple = [] := by
  unfold Layout.sourceActivations bsCAllOps bsCMsgOps
  rw [indexedRegions_msg_append_eq]
  have hact_append : ∀ (starts : List Nat) (xs ys : List (Nat × RegionOperations F)),
      Halo2.activations starts (xs ++ ys) =
        Halo2.activations starts xs ++ Halo2.activations starts ys := by
    intro starts xs ys
    simp [Halo2.activations, List.flatMap_append]
  rw [hact_append]
  have hmsg_nil : ∀ (l : List (Fin 24)) (k : Nat) (starts : List Nat),
      Halo2.activations starts (indexedRegions (l.map bsCMsgRegionOp) k).1 = [] := by
    intro l k starts
    induction l generalizing k with
    | nil => rfl
    | cons i rest ih =>
      simp only [List.map_cons, bsCMsgRegionOp, indexedRegions, Halo2.activations,
        List.flatMap_cons, List.filterMap_cons, List.filterMap_nil, List.nil_append]
      exact ih (k + 1)
  rw [hmsg_nil, List.nil_append]
  exact activations_single_noEnable _ _ _ (bsCStepBody_noEnable bsCActiveRows rowF)

/-- Every fixed write in `bsCAllOps rowF` is in column `< 2` and row `< usable`
    whenever `place starts 24 + bsCActiveRows ≤ usable`. -/
theorem bsCAllOps_regionAssignFixed_lawful
    (starts : List Nat) (usable : Nat)
    (hstep : Halo2.Layout.place starts 24 + bsCActiveRows ≤ usable)
    (rowF : Nat → FExpr F × FExpr F × FExpr F × FExpr F) :
    LayoutLawful.WritesLawful usable 2
      (Halo2.Layout.regionAssignFixed scalarNat starts (indexedRegions (bsCAllOps rowF) 0).1) where
  bounds write hw := by
    unfold bsCAllOps bsCMsgOps at hw
    rw [indexedRegions_msg_append_eq] at hw
    unfold Halo2.Layout.regionAssignFixed at hw
    rw [List.flatMap_append, List.mem_append] at hw
    have hmsg_nil : ∀ (l : List (Fin 24)) (k : Nat),
        (indexedRegions (l.map bsCMsgRegionOp) k).1.flatMap
          (fun (idx, body) =>
            body.filterMap fun op =>
              match op with
              | .assignFixed col row v =>
                  some (col.index, Halo2.Layout.place starts idx + row, scalarNat v)
              | _ => none) = [] := by
      intro l k
      induction l generalizing k with
      | nil => rfl
      | cons i rest ih =>
        simp only [List.map_cons, bsCMsgRegionOp, indexedRegions, List.flatMap_cons,
          List.filterMap_cons, List.filterMap_nil, List.nil_append]
        exact ih (k + 1)
    rcases hw with hmsg | hstepw
    · exfalso
      rw [List.mem_flatMap] at hmsg
      rcases hmsg with ⟨pair, hpair, hwpair⟩
      have hmem_msg : ∀ (l : List (Fin 24)) (k : Nat),
          pair ∈ (indexedRegions (l.map bsCMsgRegionOp) k).1 →
            (pair.2.filterMap fun op =>
              match op with
              | .assignFixed col row v =>
                  some (col.index, Halo2.Layout.place starts pair.1 + row, scalarNat v)
              | _ => none) = [] := by
        intro l k hp
        induction l generalizing k with
        | nil => simp [indexedRegions] at hp
        | cons i rest ih =>
          simp only [List.map_cons, bsCMsgRegionOp, indexedRegions, List.mem_cons] at hp
          rcases hp with rfl | hrest
          · rfl
          · exact ih (k + 1) hrest
      rw [hmem_msg (List.finRange 24) 0 hpair] at hwpair
      exact List.not_mem_nil hwpair
    · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_filterMap] at hstepw
      rcases hstepw with ⟨op, hop, hwop⟩
      have hro : ∃ r ∈ List.range bsCActiveRows, op ∈ bsCStepRowOps r (rowF r).1 (rowF r).2.1 (rowF r).2.2.1 (rowF r).2.2.2 := by
        unfold bsCStepBody at hop
        exact List.mem_flatMap.mp hop
      rcases hro with ⟨r, hr, hrmem⟩
      have hrlt : r < bsCActiveRows := List.mem_range.mp hr
      unfold bsCStepRowOps at hrmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrmem
      rcases hrmem with rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [Option.some.injEq] at hwop
        subst hwop
        exact ⟨by simp, Nat.lt_of_lt_of_le (Nat.add_lt_add_left hrlt _) hstep⟩
      · simp only [Option.some.injEq] at hwop
        subst hwop
        exact ⟨by simp, Nat.lt_of_lt_of_le (Nat.add_lt_add_left hrlt _) hstep⟩
      · simp at hwop
      · simp at hwop
      · simp at hwop
      · simp at hwop

/-- Full `Midnight.Chips.Layout.CertifiedLayout` proof for `bsCAllOps rowF` under `.simple`,
    parameterized by the single layout config `cfg` with `constant = none`, `numFixed = 2`,
    `usableRows ≤ rows`, and `place (simpleStarts (bsCAllOps rowF)) 24 + bsCActiveRows ≤ cfg.usableRows`. -/
def bsCAllOps_certifiedLayout
    (cfg : Layout.Config)
    (permCols : List Halo2.Layout.ColRef)
    (hconst : cfg.constant = none)
    (hnumFixed : cfg.numFixed = 2)
    (husable_le : cfg.usableRows ≤ cfg.rows)
    (rowF : Nat → FExpr F × FExpr F × FExpr F × FExpr F)
    (hstep : Halo2.Layout.place (Layout.simpleStarts (bsCAllOps rowF)) 24 + bsCActiveRows ≤ cfg.usableRows) :
    Layout.CertifiedLayout (bsCAllOps rowF) permCols cfg .simple where
  fixedCertificate :=
    { sourceLawful :=
        { bounds := fun write hw => by
            have hmem := Layout.mem_sourceFixedWrites_none hconst hw
            rw [bsCAllOps_tableFixed_nil, List.nil_append] at hmem
            have hb := (bsCAllOps_regionAssignFixed_lawful
              (Layout.simpleStarts (bsCAllOps rowF)) cfg.usableRows hstep rowF).bounds write hmem
            rw [hnumFixed]
            exact hb }
      usable_le_rows := husable_le
      activationBounds := fun act hact => by
        rw [hconst, bsCAllOps_sourceActivations_nil] at hact
        simp at hact }

end Solution.MidnightSHA256Pareto.BsCLayout
