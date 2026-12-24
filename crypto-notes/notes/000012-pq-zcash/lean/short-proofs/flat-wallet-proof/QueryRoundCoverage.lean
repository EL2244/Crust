import Support.SeededPinGenerators

/-! The query round: all q positions fall in a set T of fewer than a values. -/
open Finset
namespace SampledLists
open UniformProbability (Pr Pr_mono Pr_false Pr_nonneg)
variable {α S : Type} [DecidableEq α] [Fintype S] [DecidableEq S]

lemma Pr_all {O : S → Type} [∀ s, Fintype (O s)] (p : ∀ s, O s → Prop) :
    Pr (fun ω : ∀ s, O s => ∀ s, p s (ω s)) = ∏ s, Pr (p s) := by
  classical
  simp only [Pr_eq_Ex]
  rw [← Ex_pi]
  congr 1; funext ω
  rw [prod_boole]; simp

lemma Pr_mem (A T : Finset α) : Pr (fun x : A => x.1 ∈ T) = ((A ∩ T).card : ℚ) / A.card := by
  classical
  unfold Pr
  rw [Fintype.card_coe]
  congr 2
  refine card_bij (fun a _ => a.1) (fun a h => mem_inter.2 ⟨a.2, by simpa using h⟩)
    (fun _ _ _ _ e => Subtype.ext e) fun b hb =>
      ⟨⟨b, (mem_inter.1 hb).1⟩, by simpa using (mem_inter.1 hb).2, rfl⟩

/-- one query in each of q = |S| disjoint strata -/
theorem query_strat (A : S → Finset α) (hA : Pairwise fun s s' => Disjoint (A s) (A s'))
    (hq : 0 < Fintype.card S) {a : ℕ} (T : Finset α) (hT : T.card < a) :
    Pr (fun ω : ∀ s, A s => ∀ s, (ω s).1 ∈ T) ≤
      (((a - 1 : ℕ) : ℚ) / Fintype.card S) ^ Fintype.card S / ∏ s, ((A s).card : ℚ) := by
  rw [Pr_all (O := fun s => A s) fun s x => x.1 ∈ T]
  simp only [Pr_mem]
  rw [prod_div_distrib]
  refine div_le_div_of_nonneg_right (amgm _ (fun _ => by positivity) hq ?_) (by positivity)
  rw [mul_div_cancel₀ _ (by positivity)]
  norm_cast
  rw [← card_biUnion fun s _ s' _ e => (hA e).mono inter_subset_left inter_subset_left]
  have : univ.biUnion (fun s => A s ∩ T) ⊆ T := biUnion_subset.2 fun _ _ => inter_subset_right
  have := card_le_card this
  omega

/-- q = |S| independent queries in Dom -/
theorem query_iid (Dom : Finset α) {a : ℕ} (T : Finset α) (hT : T.card < a) :
    Pr (fun ω : S → Dom => ∀ s, (ω s).1 ∈ T) ≤ (((a - 1 : ℕ) : ℚ) / Dom.card) ^ Fintype.card S := by
  rw [Pr_all (O := fun _ => Dom) fun _ x => x.1 ∈ T, prod_const, card_univ, Pr_mem]
  gcongr
  have := card_le_card (inter_subset_right (s₁ := Dom) (s₂ := T))
  omega

/-- q distinct queries in Dom -/
theorem query_distinct (Dom : Finset α) (q : ℕ) {a : ℕ} (T : Finset α) (hT : T.card < a) :
    Pr (fun Q : powersetCard q Dom => Q.1 ⊆ T) ≤ ((a - 1).choose q : ℚ) / Dom.card.choose q := by
  have h1 := Pr_mem (powersetCard q Dom) (powersetCard q T)
  refine le_trans (le_trans (Pr_mono ?_) h1.le) ?_
  · rintro ⟨Q, hQ⟩ h
    exact mem_powersetCard.2 ⟨h, (mem_powersetCard.1 hQ).2⟩
  rw [card_powersetCard]
  gcongr
  refine (card_le_card inter_subset_right).trans ?_
  rw [card_powersetCard]
  exact Nat.choose_le_choose _ (by omega)
end SampledLists
#print axioms SampledLists.query_strat
#print axioms SampledLists.query_iid
#print axioms SampledLists.query_distinct
