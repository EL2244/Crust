import Vrf.Math.Ideal.Coefficient
/-! # Weak PRF: the chance that keys drawn at the end make an implied entry meet another (cases 3 and 4) -/
noncomputable section
namespace Vrf.Ring
open Common Classical Function Finset Vrf.Ideal
open scoped ENNReal
variable {A B K : Type} [AddCommGroup B] [AddCommGroup K] [Fintype K] {U : ℕ}

theorem key_hit (φ : K →+ B) (j : Fin U) (c : (Fin U → K) → B) (hc : ∀ k v, c (update k j v) = c k) :
    mean (unif (Fin U → K)) (fun k => ind (φ (k j) = c k)) ≤ (Nat.card φ.range : ℝ≥0∞)⁻¹ := by
  rw [mean_table_update j, mean_comm]
  simp only [update_self, hc]
  exact mean_le _ fun k _ => hom_hits φ _
theorem sum_le {ι : Type} (s : Finset ι) {F : ι → ℝ≥0∞} {c : ℝ≥0∞} {n : ℕ} (h : ∀ x ∈ s, F x ≤ c) (hn : s.card ≤ n) :
    ∑ x ∈ s, F x ≤ n * c := (sum_le_card_nsmul s F c h).trans (by rw [nsmul_eq_mul]; gcongr)
/-- The class of a block modulo the image of `φ`. -/
abbrev cls (φ : K →+ B) : B →+ B ⧸ φ.range := QuotientAddGroup.mk' φ.range
omit [Fintype K] in
theorem cls_key (φ : K →+ B) (k : K) : cls φ (φ k) = 0 := (QuotientAddGroup.eq_zero_iff _).2 ⟨k, rfl⟩

/-- Case 3: an implied input equals a queried input, or an implied input of another member. -/
theorem inputs_meet (i : K →+ B) (H : A → B) (X : Finset B) (E : Finset (Fin U × A)) (Lab : Finset A)
    (hE : ∀ p ∈ E, p.2 ∈ Lab) (h4 : ∀ c, (Lab.filter fun a => cls i (H a + 0) = c).card ≤ 4) {q : ℕ}
    (hq : X.card + E.card ≤ q) :
    mean (unif (Fin U → K)) (fun k => ind ((∃ x ∈ X, ∃ p ∈ E, H p.2 + i (k p.1) = x) ∨
      ∃ p' ∈ E, ∃ p ∈ E, p.1 ≠ p'.1 ∧ H p.2 + i (k p.1) = H p'.2 + i (k p'.1))) ≤
      q * (U * (4 * (Nat.card i.range : ℝ≥0∞)⁻¹)) := by
  have one : ∀ (J : Finset (Fin U)) (c : (Fin U → K) → B) (y : B ⧸ i.range), (∀ j ∈ J, ∀ k v, c (update k j v) = c k) →
      mean (unif (Fin U → K)) (fun k => ind (∃ j ∈ J, ∃ a ∈ Lab.filter fun a => cls i (H a + 0) = y,
        i (k j) = c k - H a)) ≤ U * (4 * (Nat.card i.range : ℝ≥0∞)⁻¹) := fun J c y hc =>
    (mean_ind_exists_le _ _ _).trans (sum_le _ (fun j hj => (mean_ind_exists_le _ _ _).trans
      (sum_le (n := 4) _ (fun a _ => key_hit i j (fun k => c k - H a) fun k v => by rw [hc j hj]) (h4 y)))
      (by simpa using card_le_univ J))
  refine (mean_ind_or_le _ _ _).trans (le_trans (add_le_add
    ((mean_ind_exists_le _ _ _).trans (sum_le _ (fun x _ => le_trans ?_ (one univ (fun _ => x) (cls i x) fun _ _ _ _ => rfl)) le_rfl))
    ((mean_ind_exists_le _ _ _).trans (sum_le _ (fun p' _ => le_trans ?_
      (one (univ.erase p'.1) (fun k => H p'.2 + i (k p'.1)) (cls i (H p'.2)) fun j hj k v => by
        rw [update_of_ne (mem_erase.1 hj).1.symm])) le_rfl))) ?_)
  · refine mean_ind_mono _ fun k _ ⟨p, hp, e⟩ => ⟨p.1, mem_univ _, p.2, mem_filter.2 ⟨hE p hp, ?_⟩, by rw [← e]; abel⟩
    rw [← e, map_add, map_add, cls_key, map_zero]
  · refine mean_ind_mono _ fun k _ ⟨p, hp, n, e⟩ =>
      ⟨p.1, mem_erase.2 ⟨n, mem_univ _⟩, p.2, mem_filter.2 ⟨hE p hp, ?_⟩, by rw [← e]; abel⟩
    have := congrArg (cls i) e
    rwa [map_add, map_add, cls_key, cls_key, add_zero, add_zero, ← add_zero (H p.2)] at this
  · rw [← add_mul, ← Nat.cast_add]; gcongr

/-- Case 4: an implied output equals a queried output. -/
theorem outputs_meet (o : K →+ B) (f : Fin U × A → B) (P : B → B) (X : Finset B) (E : Finset (Fin U × A))
    (h2 : ∀ c, (E.filter fun p => cls o (f p + 0) = c).card ≤ 2) {q : ℕ} (hq : X.card ≤ q) :
    mean (unif (Fin U → K)) (fun k => ind (∃ x ∈ X, ∃ p ∈ E, f p - o (k p.1) = P x)) ≤
      q * (2 * (Nat.card o.range : ℝ≥0∞)⁻¹) := by
  refine (mean_ind_exists_le _ _ _).trans (sum_le _ (fun x _ => ?_) hq)
  refine le_trans (mean_ind_mono (E' := fun k => ∃ p ∈ E.filter fun p => cls o (f p + 0) = cls o (P x),
    o (k p.1) = f p - P x) _ fun k _ ⟨p, hp, e⟩ => ⟨p, mem_filter.2 ⟨hp, ?_⟩, by rw [← e]; abel⟩) ?_
  · rw [← e, map_sub, cls_key, sub_zero, add_zero]
  · exact (mean_ind_exists_le _ _ _).trans (sum_le (n := 2) _ (fun p _ => key_hit o p.1 _ fun _ _ => rfl) (h2 _))

end Vrf.Ring
