import EvaluationWithoutOT.Background.Twins
import EvaluationWithoutOT.Attacks.Dialogue

/-!
# With nothing heavy, the views are nearly independent (Lemma 6.4)

This is the analysis of Barak and Mahmoody. Draw two executions with the same public record, and cross them: take
Alice's view from the first and Bob's from the second. The crossed views are independent given the record. By the
*product property*, crossing does not change probabilities, unless the crossed views share a private item. That is
unlikely if no item is heavy.

Here `ρ` is the law of a record and two views, and `items z v` is the set of the private items in a view. The paper
fixes the record, whereas our bounds hold on average over the `Good` records.
-/

noncomputable section
namespace EvaluationWithoutOT.Process
variable {ι Z U V : Type}

/-- A record and the two views. -/
abbrev Views (Z V : Type) := Z × (Party → V)

/-- Alice's view from `x` and Bob's from `y`. -/
def cross (x y : Views Z V) : Views Z V := (x.1, fun p => if p then y.2 p else x.2 p)

theorem cross_self (x : Views Z V) : cross x x = x := Prod.ext rfl (funext fun p => by cases p <;> rfl)

theorem cross_cross (x y : Views Z V) : cross (cross x y) (cross y x) = x :=
  Prod.ext rfl (funext fun p => by cases p <;> rfl)

section
variable (ρ : Law (Views Z V)) (Good : Z → Prop) (items : Z → V → Set ι)

/-- On the good records, the views are within `δ` of being independent. -/
def Decoupled (δ : ℝ) : Prop :=
  ∀ E : Views Z V → Prop, |(ρ.pr fun x => Good x.1 ∧ E x) - (twins ρ).pr fun u => Good u.1.1 ∧ E (cross u.1 u.2)| ≤ δ

/-- Nothing is heavy: from a good record, nobody can name one of a party's items with probability above `ε`. -/
def Light (ε : ℝ) : Prop := ∀ p (rule : Z → ι), (ρ.pr fun x => Good x.1 ∧ rule x.1 ∈ items x.1 (x.2 p)) ≤ ε

/-- The two views share no private item. -/
def Apart (x : Views Z V) : Prop := ∀ e ∈ items x.1 (x.2 alice), e ∉ items x.1 (x.2 bob)

/-- Neither way of crossing `x` and `y` gives the parties a common private item. -/
def Crossable (x y : Views Z V) : Prop := Apart items (cross x y) ∧ Apart items (cross y x)

/-- Definition 6.3 says that views without a common item have a probability of the form `w(a) w'(b)`. We use only the
consequence that the 2 × 2 minors vanish. -/
def ProductProperty : Prop :=
  ∀ x ∈ ρ.support, ∀ y ∈ ρ.support, x.1 = y.1 → Good x.1 → Crossable items x y →
    ρ.mass x * ρ.mass y = ρ.mass (cross x y) * ρ.mass (cross y x)

end

variable {ρ : Law (Views Z V)} {Good : Z → Prop} {items : Z → V → Set ι} {ε δ : ℝ} {N : ℕ}

/-- Twins that can be crossed are as likely as the result. -/
theorem ProductProperty.pr_cross_le (product : ProductProperty ρ Good items) (E : Views Z V → Views Z V → Prop) :
    ((twins ρ).pr fun u => Good u.1.1 ∧ Crossable items u.1 u.2 ∧ E (cross u.1 u.2) (cross u.2 u.1)) ≤
      (twins ρ).pr fun u => Good u.1.1 ∧ E u.1 u.2 := by
  let swap (u : Views Z V × Views Z V) := (cross u.1 u.2, cross u.2 u.1)
  have twice : Function.Involutive swap := fun _ => Prod.ext (cross_cross _ _) (cross_cross _ _)
  refine pr_le_of_injective _ twice.injective ?_
  rintro ⟨⟨z, a⟩, z', b⟩ hu ⟨good, crossable, e⟩
  obtain rfl : z = z' := twins_same_record hu
  obtain ⟨c, mass⟩ := twins_mass ρ z
  have minor := product _ (twins_mem hu).1 _ (twins_mem hu).2 rfl good crossable
  exact ⟨((mass _ _).trans ((congrArg (· * c) minor).trans (mass _ _).symm)).le, good, e⟩

/-- If nothing is heavy, then twins can usually be crossed. -/
theorem Light.pr_not_crossable_le [Nonempty ι] (light : Light ρ Good items ε)
    (few : ∀ x ∈ ρ.support, ∀ p, Few (items x.1 (x.2 p)) N) :
    ((twins ρ).pr fun u => Good u.1.1 ∧ ¬Crossable items u.1 u.2) ≤ 2 * (N * ε) := by
  have clash : ((twins ρ).pr fun u => Good u.1.1 ∧ ¬Apart items (cross u.1 u.2)) ≤ N * ε := by
    refine le_trans (Law.pr_mono_support _ fun u hu h => ?_) (twins_pr_hit_le ρ (fun x hx => few x hx alice)
      (Hit := fun y e => Good y.1 ∧ e ∈ items y.1 (y.2 bob)) (light bob))
    rw [← twins_same_record hu]
    by_contra no
    exact h.2 fun e ha hb => no ⟨e, ha, h.1, hb⟩
  have clash' := (twins_pr_swap ρ fun x y => Good x.1 ∧ ¬Apart items (cross x y)).trans_le clash
  rw [two_mul]
  refine le_trans (Law.pr_mono_support _ fun u hu h => ?_) ((Law.pr_or_le ..).trans (add_le_add clash clash'))
  exact (not_and_or.1 h.2).imp (⟨h.1, ·⟩) (⟨twins_same_record hu ▸ h.1, ·⟩)

/-- **Lemma 6.4(a).** -/
theorem ProductProperty.decoupled [Nonempty ι] (product : ProductProperty ρ Good items)
    (few : ∀ x ∈ ρ.support, ∀ p, Few (items x.1 (x.2 p)) N) (light : Light ρ Good items ε) :
    Decoupled ρ Good (2 * (N * ε)) := by
  have crossing (E : Views Z V → Views Z V → Prop) :
      ((twins ρ).pr fun u => Good u.1.1 ∧ E (cross u.1 u.2) (cross u.2 u.1)) ≤
        ((twins ρ).pr fun u => Good u.1.1 ∧ E u.1 u.2) + 2 * (N * ε) :=
    (Law.pr_le_add _ fun u h => (em (Crossable items u.1 u.2)).imp (⟨h.1, ·, h.2⟩) (⟨h.1, ·⟩)).trans
      (add_le_add (product.pr_cross_le E) (light.pr_not_crossable_le few))
  intro E
  have forth := crossing fun x _ => E x
  have back := crossing fun x y => E (cross x y)
  simp only [cross_cross] at back
  rw [← twins_pr_fst ρ, abs_le]
  constructor <;> linarith

namespace Decoupled

/-- **Lemma 6.4(b).** With `N` tries, a party is not much better than the public at naming the other's items. -/
theorem pr_hit_le [Nonempty ι] (h : Decoupled ρ Good δ) (light : Light ρ Good items ε) {f : Z → V → Set ι}
    (few : ∀ z v, Few (f z v) N) (p : Party) :
    (ρ.pr fun x => Good x.1 ∧ ∃ e ∈ f x.1 (x.2 p), e ∈ items x.1 (x.2 !p)) ≤ N * ε + δ := by
  have close := (abs_le.1 (h fun x => ∃ e ∈ f x.1 (x.2 p), e ∈ items x.1 (x.2 !p))).2
  have hit := twins_pr_hit_le ρ (fun x _ => few x.1 (x.2 p))
    (Hit := fun y e => Good y.1 ∧ e ∈ items y.1 (y.2 !p)) (light !p)
  refine (sub_le_iff_le_add'.1 close).trans (add_le_add (le_trans ?_ hit) le_rfl)
  cases p
  case' true => rw [← twins_pr_swap ρ fun x y => ∃ e ∈ f x.1 (x.2 true), Good y.1 ∧ e ∈ items y.1 (y.2 !true)]
  all_goals
    refine Law.pr_mono_support _ fun u hu ⟨good, e, ha, hb⟩ => ?_
    rw [← twins_same_record hu]
    exact ⟨e, ha, good, hb⟩

/-- **Lemma 6.7(c).** If the parties rarely both have something, then the public can name one who rarely has it. -/
theorem exists_owner (h : Decoupled ρ Good δ) (Has : Z → V → Prop) :
    ∃ owner : Z → Party, (ρ.pr fun x => Good x.1 ∧ Has x.1 (x.2 !owner x.1)) ^ 2 ≤
      (ρ.pr fun x => Good x.1 ∧ ∀ p, Has x.1 (x.2 p)) + δ := by
  let chance (z : Z) (p : Party) := (ρ.cond (·.1 = z)).pr fun x => Good z ∧ Has z (x.2 p)
  have likelier (z : Z) : ∃ o, chance z (!o) ^ 2 ≤ chance z alice * chance z bob := by
    rcases le_total (chance z alice) (chance z bob) with le | le
    · exact ⟨bob, (sq _).trans_le (mul_le_mul_of_nonneg_left le (by positivity))⟩
    · exact ⟨alice, (sq _).trans_le (mul_le_mul_of_nonneg_right le (by positivity))⟩
  choose owner likelier using likelier
  refine ⟨owner, le_trans ?_ (neg_le_sub_iff_le_add.1 (abs_le.1 (h fun x => ∀ p, Has x.1 (x.2 p))).1)⟩
  rw [← ex_pr_cond ρ, twins, Law.pr_bind]
  refine (Law.ex_sq_le ..).trans (Law.ex_mono_support _ fun z hz => ?_)
  calc _ = chance z (!owner z) ^ 2 :=
        congrArg (· ^ 2) (Law.pr_congr_support _ fun x hx => by rw [(mem_fiber hz hx).2])
    _ ≤ _ := likelier z
    _ = _ := (Law.pr_prod_and ..).symm
    _ ≤ _ := Law.pr_mono_support _ fun u hu ⟨⟨good, hers⟩, _, his⟩ => by
      obtain rfl := (mem_fiber hz (Law.mem_support_prod.1 hu).1).2
      exact ⟨good, Bool.forall_bool.2 ⟨hers, his⟩⟩

/-- Let a record come with a flag that says whether it is good. The public need not see the flag. -/
theorem nearlyIndep {ρ : Law (Views (Z × Prop) V)} (h : Decoupled ρ (·.2) δ) (f : V → U) :
    NearlyIndepGiven (δ + ρ.pr (¬·.1.2)) (ρ.map fun x => (x.1.1, f (x.2 alice), f (x.2 bob))) := by
  -- In the ideal law, each view is drawn as if the record were good.
  let given (z : Z) (p : Party) := (ρ.cond (·.1 = (z, True))).map fun x => f (x.2 p)
  refine ⟨_, ⟨(ρ.map Prod.fst).map Prod.fst, (given · alice), (given · bob), rfl⟩, close_of_pr_le fun E => ?_⟩
  have close := (abs_le.1 (h fun x => E (x.1.1, f (x.2 alice), f (x.2 bob)))).2
  have split : (ρ.pr fun x => E (x.1.1, f (x.2 alice), f (x.2 bob))) ≤
      (ρ.pr fun x => x.1.2 ∧ E (x.1.1, f (x.2 alice), f (x.2 bob))) + ρ.pr (¬·.1.2) :=
    ρ.pr_le_add fun x e => (em _).imp_left (⟨·, e⟩)
  rw [Law.pr_map, ← add_assoc]
  refine split.trans (add_le_add ((sub_le_iff_le_add'.1 close).trans (add_le_add ?_ le_rfl)) le_rfl)
  -- On a good record, that is the law of the crossed twins.
  rw [twins, Law.pr_bind, Law.pr_bind, Law.ex_map (ρ.map Prod.fst)]
  refine Law.ex_mono_support _ fun ⟨z, good⟩ hz => ?_
  have record {u} (hu : u ∈ ((ρ.cond (·.1 = (z, good))).prod (ρ.cond (·.1 = (z, good)))).support) : u.1.1 = (z, good) :=
    (mem_fiber hz (Law.mem_support_prod.1 hu).1).2
  by_cases hg : good
  · obtain rfl := eq_true hg
    simp only [given, Law.map_prod_map, Law.pr_map]
    exact Law.pr_mono_support _ fun u hu e => by simpa [cross, record hu] using e.2
  · exact (Law.pr_eq_zero_iff.2 fun u hu e => hg (by simpa [record hu] using e.1)).trans_le (Law.pr_nonneg ..)

end Decoupled
end EvaluationWithoutOT.Process
