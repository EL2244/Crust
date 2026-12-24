import Mathlib
import Shared.ProofSystems.Expansion
/-!
# Naming sets of variables by false clauses

Razborov's encoding, in the form needed for Fourier concentration. From an assignment `y` one names a set of variables by
choosing some variables of the first false clause, giving them new values, and repeating. Two facts are proved. If the
clauses are narrow, few sets can be named from any one assignment (`sum_named_le`). If a subcube is so undecided that all of
its free variables have to be read, then they can be named from one of its points (`exists_named`).
-/
noncomputable section
namespace ProofSystems.Bazzi
open Finset
variable {V : Type} [DecidableEq V]

theorem holds_congr {C : Clause V} {x y : V → Bool} (h : ∀ v ∈ C.vars, x v = y v) : C.Holds x ↔ C.Holds y :=
  exists_congr fun l => and_congr_right fun hl => by
    rw [h l.1 (List.mem_toFinset.2 (List.mem_map_of_mem hl))]

/-- The assignment `x` with the variables of `F` flipped. -/
def flipSet (F : Finset V) (x : V → Bool) : V → Bool := fun v => if v ∈ F then !x v else x v

/-- `y` lies in the subcube through `x` whose free variables are `T`. -/
def InSubcube (T : Finset V) (x y : V → Bool) : Prop := ∀ v ∉ T, y v = x v

open Classical in
/-- The variables of the first clause that is false at `y`, and the empty set if there is none. -/
def firstFalse (y : V → Bool) : CNF V → Finset V
  | [] => ∅
  | C :: Φ => if Clause.Holds C y then firstFalse y Φ else Clause.vars C

theorem card_firstFalse_le {Φ : CNF V} {w : ℕ} (hw : ∀ C ∈ Φ, C.vars.card ≤ w) (y : V → Bool) :
    (firstFalse y Φ).card ≤ w := by
  induction Φ with
  | nil => simp [firstFalse]
  | cons C Φ ih =>
    rw [firstFalse]
    split_ifs
    · exact ih fun D hD => hw D (List.mem_cons_of_mem _ hD)
    · exact hw C List.mem_cons_self

/-- If `Φ` fails somewhere on `Q`, then some clause fails on `Q` and is the first false clause wherever it does. -/
theorem exists_firstFalse (Φ : CNF V) (Q : (V → Bool) → Prop) (h : ∃ z, Q z ∧ ¬Φ.Holds z) :
    ∃ C ∈ Φ, (∃ z, Q z ∧ ¬C.Holds z) ∧ ∀ y, Q y → ¬C.Holds y → firstFalse y Φ = C.vars := by
  induction Φ with
  | nil => obtain ⟨z, -, hz⟩ := h; exact (hz fun _ hC => by cases hC).elim
  | cons C Φ ih =>
    by_cases hC : ∃ z, Q z ∧ ¬Clause.Holds C z
    · exact ⟨C, List.mem_cons_self, hC, fun y _ hy => by rw [firstFalse, ite_eq_right hy]⟩
    · have hC' : ∀ z, Q z → Clause.Holds C z := fun z hz => by_contra fun h => hC ⟨z, hz, h⟩
      obtain ⟨z, hz, hΦ⟩ := h
      obtain ⟨D, hD, fails, first⟩ := ih ⟨z, hz, fun h => hΦ (List.forall_mem_cons.2 ⟨hC' z hz, h⟩)⟩
      exact ⟨D, List.mem_cons_of_mem _ hD, fails, fun y hy h => by rw [firstFalse, ite_eq_left (hC' y hy), first y hy h]⟩

/-- The sets of variables that can be named from an assignment. -/
inductive Named (Φ : CNF V) : (V → Bool) → Finset V → Prop
  | empty (y) : Named Φ y ∅
  | step {y U F T} : U ⊆ firstFalse y Φ → U ≠ ∅ → F ⊆ U → Disjoint U T → Named Φ (flipSet F y) T → Named Φ y (U ∪ T)

/-- Let `Deep T x` be a property of subcubes which says that all free variables have to be read: any of them can be fixed so
that it persists, and it forces `Φ` to take both values while a free variable remains. Then the free variables can be named
from a point of the subcube. -/
theorem exists_named {Φ : CNF V} {Deep : Finset V → (V → Bool) → Prop}
    (fix : ∀ T x, Deep T x → ∀ U ⊆ T, ∃ x', InSubcube U x x' ∧ Deep (T \ U) x')
    (both : ∀ T x, Deep T x → T ≠ ∅ → (∃ z, InSubcube T x z ∧ Φ.Holds z) ∧ ∃ z, InSubcube T x z ∧ ¬Φ.Holds z)
    {T : Finset V} {x : V → Bool} (h : Deep T x) : ∃ y, InSubcube T x y ∧ Named Φ y T := by
  induction hn : T.card using Nat.strong_induction_on generalizing T x with
  | _ n ih =>
  by_cases hT : T = ∅
  · exact ⟨x, fun _ _ => rfl, hT ▸ .empty x⟩
  obtain ⟨⟨s, hs, holds⟩, fails⟩ := both T x h hT
  obtain ⟨C, hC, ⟨z, hz, hCz⟩, first⟩ := exists_firstFalse Φ _ fails
  -- The first clause that fails somewhere has a free variable, because it also holds somewhere.
  have hU : C.vars ∩ T ≠ ∅ := fun e => hCz <| (holds_congr fun v hv => by
    have : v ∉ T := fun hvT => by simpa [e] using mem_inter.2 ⟨hv, hvT⟩
    rw [hs v this, hz v this]).1 (holds C hC)
  have hUT : C.vars ∩ T ⊆ T := inter_subset_right
  -- Fix its free variables, name the others, and then make the clause false again.
  obtain ⟨x', hx', deep⟩ := fix T x h _ hUT
  obtain ⟨y', hy', named⟩ := ih _ (hn ▸ card_lt_card (sdiff_ssubset hUT (nonempty_iff_ne_empty.2 hU))) deep rfl
  let y : V → Bool := fun v => if v ∈ C.vars ∩ T then z v else y' v
  have hy : InSubcube T x y := fun v hv => by
    have : v ∉ C.vars ∩ T := fun h => hv (hUT h)
    simp only [y, ite_eq_right this]
    rw [hy' v fun h => hv (mem_sdiff.1 h).1, hx' v this]
  have hCy : ¬C.Holds y := fun h => hCz <| (holds_congr fun v hv => by
    by_cases hvT : v ∈ T
    · exact ite_eq_left (mem_inter.2 ⟨hv, hvT⟩)
    · rw [hy v hvT, hz v hvT]).1 h
  have back : flipSet ((C.vars ∩ T).filter fun v => z v ≠ y' v) y = y' := by
    funext v
    simp only [flipSet, y, mem_filter]
    by_cases hv : v ∈ C.vars ∩ T <;> simp only [hv] <;> cases z v <;> cases y' v <;> simp
  refine ⟨y, hy, ?_⟩
  rw [← union_sdiff_of_subset hUT]
  exact .step (first y hy hCy ▸ inter_subset_left) hU (filter_subset _ _) disjoint_sdiff (back.symm ▸ named)

theorem sum_pow_card (S : Finset V) (a : ℝ) : ∑ U ∈ S.powerset, a ^ U.card = (1 + a) ^ S.card := by
  simpa [add_comm] using Finset.sum_pow_mul_eq_add_pow a 1 S

open Classical in
/-- Few sets can be named. The largest total weight `G` satisfies `G ≤ 1 + G / 2`, by looking at the first step. -/
theorem sum_named_le [Fintype V] {Φ : CNF V} {w : ℕ} (hw : ∀ C ∈ Φ, C.vars.card ≤ w) {δ : ℝ} (hδ : 0 ≤ δ)
    (small : (1 + 2 * δ) ^ w ≤ 3 / 2) (y : V → Bool) :
    ∑ T : Finset V, (if Named Φ y T then δ ^ T.card else 0) ≤ 2 := by
  let weight (y : V → Bool) (T : Finset V) : ℝ := if Named Φ y T then δ ^ T.card else 0
  have nonneg (y T) : 0 ≤ weight y T := by simp only [weight]; split_ifs <;> positivity
  obtain ⟨z, -, hz⟩ := exists_max_image univ (fun y => ∑ T, weight y T) ⟨y, mem_univ y⟩
  let choices := (firstFalse z Φ).powerset.erase ∅
  let term (T U F T' : Finset V) : ℝ := if T = U ∪ T' then δ ^ U.card * weight (flipSet F z) T' else 0
  have term_nonneg (T U F T') : 0 ≤ term T U F T' := by
    simp only [term]; split_ifs
    exacts [mul_nonneg (pow_nonneg hδ _) (nonneg _ _), le_rfl]
  have n₁ (T U F) : 0 ≤ ∑ T', term T U F T' := sum_nonneg fun _ _ => term_nonneg ..
  have n₂ (T U : Finset V) : 0 ≤ ∑ F ∈ U.powerset, ∑ T', term T U F T' := sum_nonneg fun _ _ => n₁ ..
  have n₃ (T) : 0 ≤ ∑ U ∈ choices, ∑ F ∈ U.powerset, ∑ T', term T U F T' := sum_nonneg fun _ _ => n₂ ..
  have first_step (T) : weight z T ≤ (if T = ∅ then 1 else 0) + ∑ U ∈ choices, ∑ F ∈ U.powerset, ∑ T', term T U F T' := by
    have n₀ : (0 : ℝ) ≤ if T = ∅ then 1 else 0 := by split_ifs <;> norm_num
    by_cases h : Named Φ z T
    · rw [show weight z T = δ ^ T.card from ite_eq_left h]
      cases h with
      | empty => simpa using n₃ ∅
      | @step _ U F T' hU ne hF disjoint named =>
        refine le_add_of_nonneg_of_le n₀ ?_
        refine le_trans ?_ (single_le_sum (fun U _ => n₂ _ U) (mem_erase.2 ⟨ne, mem_powerset.2 hU⟩))
        refine le_trans ?_ (single_le_sum (fun F _ => n₁ _ _ F) (mem_powerset.2 hF))
        refine le_trans ?_ (single_le_sum (fun T' _ => term_nonneg _ _ _ T') (mem_univ T'))
        simp [term, weight, named, card_union_of_disjoint disjoint, pow_add]
    · rw [show weight z T = 0 from ite_eq_right h]
      exact add_nonneg n₀ (n₃ T)
  have one_choice (U : Finset V) : ∑ T, ∑ F ∈ U.powerset, ∑ T', term T U F T' ≤ (2 * δ) ^ U.card * ∑ T, weight z T := by
    rw [sum_comm]
    calc _ = ∑ F ∈ U.powerset, δ ^ U.card * ∑ T', weight (flipSet F z) T' :=
          sum_congr rfl fun F _ => by rw [sum_comm, mul_sum]; simp [term]
      _ ≤ ∑ F ∈ U.powerset, δ ^ U.card * ∑ T, weight z T :=
          sum_le_sum fun F _ => mul_le_mul_of_nonneg_left (hz _ (mem_univ _)) (pow_nonneg hδ _)
      _ = _ := by simp [mul_pow, mul_assoc]
  have all_choices : ∑ U ∈ choices, (2 * δ) ^ U.card ≤ 1 / 2 := by
    have := add_sum_erase _ (fun U : Finset V => (2 * δ) ^ U.card) (empty_mem_powerset (firstFalse z Φ))
    rw [sum_pow_card] at this
    simp only [card_empty, pow_zero] at this
    linarith [pow_le_pow_right₀ (by linarith : 1 ≤ 1 + 2 * δ) (card_firstFalse_le hw z)]
  have total := sum_le_sum fun T (_ : T ∈ univ) => first_step T
  rw [sum_add_distrib, sum_comm (t := choices), sum_ite_eq', ite_eq_left (mem_univ _)] at total
  have rest := sum_le_sum fun U (_ : U ∈ choices) => one_choice U
  rw [← sum_mul] at rest
  have := mul_le_mul_of_nonneg_right all_choices (sum_nonneg fun T (_ : T ∈ univ) => nonneg z T)
  exact (hz y (mem_univ _)).trans (by linarith)

end ProofSystems.Bazzi
