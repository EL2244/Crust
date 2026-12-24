import CollisionMemory.Permutations.HybridStep

/-!
# Step 2: from distinct values to independent values

Once an eighth of the values are unused, we can free one position after another. A freed position changes nothing unless it
hits another of the distinct values. That makes a new pair, and a new pair can be planted with one of the unused values.
-/

noncomputable section
namespace CollisionMemory
open Finset Function
variable {Y : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] {M T S n : ℕ} {ζ : ℝ} {a : Multiset Y → ℝ}

/-- Two of the distinct values can be merged. -/
theorem merge_distinct (u : Unnoticed M T S ζ) (card : Fintype.card Y = M) (accepts : AcceptsBag T S n a)
    (blind : IgnoresLabels a) (many : M ≤ 2 * n + 1) (spare : 8 * n ≤ 7 * M) {q r : ℕ} (total : q + r + 2 = n) :
    (r + 1) * |profile (withFree (unif Y) r a) 1 (q + 1) - profile (withFree (unif Y) r a) 0 (q + 2)| ≤ ζ / 3 := by
  have large := u.large.1
  obtain ⟨R, -, used⟩ := exists_subset_card_eq (s := (univ : Finset Y)) (n := n) (by rw [card_univ]; omega)
  have rest := card_add_card_compl R
  have two : 2 ≤ #Rᶜ := by omega
  have hC : Rᶜ.Nonempty := card_pos.1 (by omega)
  let merge (q r : ℕ) := profile (withFree (unif Y) r a) 1 (q + 1) - profile (withFree (unif Y) r a) 0 (q + 2)
  have same : IsEffectWithFree (Law.pure ()) (fun _ => a) (fun _ (y : R) => y.val) id ((unifOn Rᶜ hC).map id)
      fun r => (1 - 1 / #Rᶜ) * merge (n - r - 2) r := by
    intro Q r total
    rw [Fintype.card_coe] at total
    have := (blind.withFree r).pairEffect_unused hC two (empty_subset (Q.map (Embedding.subtype _))) fun v hv mem => by
      obtain ⟨y, -, rfl⟩ := mem_map.1 mem
      exact mem_compl.1 hv y.2
    rw [card_map, empty_val, zero_add, show #Q = n - r - 2 by omega] at this
    rw [Law.map_id', Law.map_id']
    exact this
  have bound := same.le u ((Fintype.card_coe R).trans used) many (by omega) card.le (fun _ => accepts) (r := r) (by omega)
  rw [show n - r - 2 = q by omega] at bound
  have share : (1 / 8 : ℝ) ≤ #Rᶜ / Fintype.card Y := by
    have : (Fintype.card Y : ℝ) ≤ 8 * #Rᶜ := by exact_mod_cast (by omega : Fintype.card Y ≤ 8 * #Rᶜ)
    exact (le_div_iff₀ (Nat.cast_pos.2 Fintype.card_pos)).2 (by linarith)
  have := (mul_le_mul_of_nonneg_right share (by positivity)).trans bound
  refine (mul_le_mul_of_nonneg_left (abs_le_two_mul_abs two (merge q r)) (by positivity)).trans ?_
  linarith [u.nonneg]

theorem free_values (u : Unnoticed M T S ζ) (card : Fintype.card Y = M) (accepts : AcceptsBag T S n a)
    (blind : IgnoresLabels a) (many : M ≤ 2 * n + 1) (spare : 8 * n ≤ 7 * M) :
    |withFree (unif Y) n a 0 - profile a 0 n| ≤ ζ / 3 * Real.logb 2 M := by
  have large := u.large.1
  have ζ0 := u.nonneg
  have last : withFree (unif Y) n a 0 = profile (withFree (unif Y) n a) 0 0 := (blind.withFree n).eq_profile (Subset.refl ∅)
  suffices step : ∀ r < n, (r + 1) *
      |profile (withFree (unif Y) (r + 1) a) 0 (n - (r + 1)) - profile (withFree (unif Y) r a) 0 (n - r)| ≤ ζ / 3 by
    simpa only [last, Nat.sub_self, withFree_zero, Nat.sub_zero] using abs_sub_le_logb (M := M)
      (x := fun r => profile (withFree (unif Y) r a) 0 (n - r)) (by linarith) (by omega) (by omega) step
  intro r hr
  obtain ⟨Q, -, size⟩ := exists_subset_card_eq (s := (univ : Finset Y)) (n := n - (r + 1)) (by rw [card_univ]; omega)
  have freed := (blind.withFree (r + 1)).eq_profile (empty_subset Q)
  rw [card_empty, size, withFree_succ] at freed
  rw [← freed, ← le_div_iff₀' (by positivity)]
  refine Law.abs_ex_sub_const_le _ fun y => ?_
  by_cases hit : y ∈ Q
  · have := card_pos.2 ⟨y, hit⟩
    rw [(blind.withFree r).cons_single (empty_subset Q) hit (notMem_empty y), le_div_iff₀' (by positivity),
      show n - r = #Q - 1 + 2 by omega]
    have bound := merge_distinct u card accepts blind many spare (q := #Q - 1) (r := r) (by omega)
    rwa [Nat.sub_add_cancel this] at bound
  · rw [(blind.withFree r).cons_new (empty_subset Q) hit, card_empty, show #Q + 1 = n - r by omega, sub_self, abs_zero]
    positivity

/-- With `p ≥ M/8` pairs, distinct values are like independent ones. A pair of positions is queried as one position. -/
theorem free_pairs (u : Unnoticed M T S ζ) (card : Fintype.card Y = M) (accepts : AcceptsBag T S M a)
    (blind : IgnoresLabels a) {p : ℕ} (many : M ≤ 8 * p) (fit : 2 * p ≤ M) :
    |withPairs (unif Y) a p (M - 2 * p) 0 - profile a p (M - p)| ≤ ζ / 3 * Real.logb 2 M := by
  obtain ⟨P, -, size⟩ := exists_subset_card_eq (s := (univ : Finset (Fin (M - p)))) (n := p) (by simp; omega)
  have blocks : Accepts T S fun f : Fin (M - p) → Y => a (P.val.map f + bag f) := by
    refine ((accepts (P ⊕ Fin (M - p)) (by simp; omega)).substitute (Sum.elim Subtype.val id) fun _ y => y).of_eq fun f => ?_
    rw [bag_sum]
    exact congrArg (fun m => a (m + bag f)) (Multiset.attach_map_val' P.val f)
  obtain ⟨b, accepts', blind', value⟩ := blocks.exists_shuffled
  have independent := ex_repeat_on (unif Y) a P 0 0
  simp only [withFree_zero, zero_add] at independent
  rw [← unif_fun, ← withFree_all value, card_compl, size, Fintype.card_fin, show M - p - p = M - 2 * p by omega] at independent
  have distinct : profile b 0 (M - p) = profile a p (M - p) := by
    obtain ⟨e⟩ : Nonempty (Fin (M - p) ↪ Y) := Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; omega)
    have singles := blind'.eq_profile (empty_subset (univ.map e))
    rw [empty_val, zero_add, card_empty, card_map, card_univ, Fintype.card_fin] at singles
    refine singles.symm.trans ((value e).trans ((Law.ex_congr _ fun σ => ?_).trans (Law.ex_const _ _)))
    refine (Law.ex_congr _ fun τ => ?_).trans (Law.ex_const _ _)
    have pairs := blind.eq_profile
      ((map_subset_map (f := (Equiv.toEmbedding τ).trans (e.trans (Equiv.toEmbedding σ)))).2 (subset_univ P))
    rwa [card_map, card_map, size, card_univ, Fintype.card_fin] at pairs
  rw [Fintype.card_fin] at accepts'
  rw [← independent, ← distinct]
  exact free_values u card accepts' blind' (by omega) (by omega)

end CollisionMemory
