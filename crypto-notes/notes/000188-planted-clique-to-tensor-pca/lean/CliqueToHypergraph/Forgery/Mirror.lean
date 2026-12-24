import CliqueToHypergraph.Signs.Basic
import Shared.Probability.Birthday
import Shared.Probability.Concentration.Moments

/-!
# Negating a sum of fair signs while hardly changing them

A Gaussian vector can be reflected along one direction without moving in the others. This is the substitute for fair
signs. We flip just enough of the majority to negate the sum, and shuffle, so that the flips are spread evenly.
-/

noncomputable section

namespace CliqueToHypergraph.Forgery

open Finset

variable {ι : Type} [Fintype ι]

theorem ex_sum_sgn_sq : ((unif (ι → Bool)).ex fun e => (∑ j, sgn (e j)) ^ 2) = Fintype.card ι := by
  rw [unif_fun]
  exact (Law.ex_pi_sum_sq (μ := fun _ : ι => unif Bool) (S := univ) (X := fun _ => sgn)
    (by simp [ex_unif_bool])).trans (by simp)

theorem sum_sgn_mem [DecidableEq ι] (P : Finset ι) : ∑ j, sgn (j ∈ P) = 2 * P.card - Fintype.card ι := by
  have (j : ι) : sgn (j ∈ P) = (if j ∈ P then 2 else 0) - 1 := by by_cases h : j ∈ P <;> norm_num [h]
  simp only [this, sum_sub_distrib, sum_ite_mem, univ_inter, sum_const, card_univ, nsmul_eq_mul]
  ring

/-- Two strings of signs with the same sum differ by a permutation. -/
theorem exists_perm_of_sum_sgn_eq {e e' : ι → Bool} (h : ∑ j, sgn (e j) = ∑ j, sgn (e' j)) :
    ∃ σ : Equiv.Perm ι, ∀ j, e' (σ j) = e j := by
  cases isEmpty_or_nonempty ι
  · exact ⟨1, isEmptyElim⟩
  refine exists_perm_of_law_eq ?_
  rw [← randomSign_ex_sgn (law e), ← randomSign_ex_sgn (law e'), ex_law, ex_law, ex_unif, ex_unif, h]

/-- Flipping as many signs as the sum is large negates the sum. -/
theorem exists_flips (e : ι → Bool) : ∃ e' : ι → Bool, ∑ j, sgn (e' j) = -∑ j, sgn (e j) ∧
    ∑ j, (sgn (e' j) - sgn (e j)) ^ 2 ≤ 4 * |∑ j, sgn (e j)| := by
  classical
  obtain ⟨P, rfl⟩ : ∃ P : Finset ι, e = fun j => decide (j ∈ P) := ⟨univ.filter (e ·), by simp⟩
  obtain ⟨P', nested, size⟩ : ∃ P' : Finset ι, (P' ⊆ P ∨ P ⊆ P') ∧ P'.card = Fintype.card ι - P.card := by
    rcases le_total (Fintype.card ι - P.card) P.card with h | h
    · exact (exists_subset_card_eq h).imp fun _ h => ⟨.inl h.1, h.2⟩
    · exact (exists_superset_card_eq h (Nat.sub_le _ _)).imp fun _ h => ⟨.inr h.1, h.2⟩
  have negated : ∑ j, sgn (j ∈ P') = -∑ j, sgn (j ∈ P) := by
    rw [sum_sgn_mem, sum_sgn_mem, size, Nat.cast_sub (card_le_univ P)]; ring
  obtain ⟨s, hs, linear⟩ : ∃ s : ℝ, |s| = 2 ∧
      ∀ j, (sgn (j ∈ P') - sgn (j ∈ P)) ^ 2 = s * (sgn (j ∈ P) - sgn (j ∈ P')) := by
    rcases nested with h | h
    · exact ⟨2, by norm_num, fun j => by have := @h j; by_cases j ∈ P <;> by_cases j ∈ P' <;> simp_all; norm_num⟩
    · exact ⟨-2, by norm_num, fun j => by have := @h j; by_cases j ∈ P <;> by_cases j ∈ P' <;> simp_all; norm_num⟩
  refine ⟨fun j => j ∈ P', negated, (le_abs_self _).trans_eq ?_⟩
  simp only [linear]
  rw [← mul_sum, sum_sub_distrib, negated, sub_neg_eq_add, ← two_mul, abs_mul, abs_mul, hs, abs_two]
  ring

/-- The second moment of an inner product after one of the two vectors has been shuffled. -/
theorem ex_shuffled_sq_le [Nontrivial ι] (δ : ι → ℝ) {a : ι → ℝ} (ha : ∀ j, |a j| = 1) :
    ((unif (Equiv.Perm ι)).ex fun σ => (∑ j, δ (σ j) * a j) ^ 2)
      ≤ (∑ j, δ j) ^ 2 * ((∑ j, a j) / Fintype.card ι) ^ 2 + 2 * ∑ j, δ j ^ 2 := by
  classical
  set μ := unif (Equiv.Perm ι)
  obtain ⟨j₀, j₁, ne⟩ := exists_pair_ne ι
  have pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  -- By symmetry, the second moments have one value `d` on the diagonal and one value `o` off it.
  obtain ⟨d, hd, diagonal⟩ : ∃ d, d * Fintype.card ι = ∑ j, δ j ^ 2 ∧ ∀ j, (μ.ex fun σ => δ (σ j) * δ (σ j)) = d :=
    ⟨_, div_mul_cancel₀ _ pos.ne', fun j => by
      simpa only [ex_unif ι, pow_two] using ex_unif_comp (law_perm_apply j) fun j : ι => δ j * δ j⟩
  obtain ⟨o, off⟩ : ∃ o, ∀ j j', j ≠ j' → (μ.ex fun σ => δ (σ j) * δ (σ j')) = o :=
    ⟨_, fun j j' ne => congrArg (·.ex fun x => δ (x true) * δ (x false))
      (law_perm_comp (x := fun b => cond b j j') (by rintro (_ | _) (_ | _) <;> simp [ne, ne.symm]))⟩
  have moment (a : ι → ℝ) (ha : ∀ j, |a j| = 1) :
      (μ.ex fun σ => (∑ j, δ (σ j) * a j) ^ 2) = o * (∑ j, a j) ^ 2 + (d - o) * Fintype.card ι := by
    have entry (j j' : ι) : (μ.ex fun σ => δ (σ j) * a j * (δ (σ j') * a j'))
        = o * (a j * a j') + if j = j' then d - o else 0 := by
      simp only [mul_mul_mul_comm _ (a j), Law.ex_mul_const]
      split_ifs with h
      · rw [h, diagonal, ← abs_mul_abs_self (a j'), ha]; ring
      · rw [off j j' h, add_zero]
    simp only [Law.ex_sum_sq, entry, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ, nsmul_eq_mul,
      ← mul_sum, ← sum_mul]
    ring
  have dominant (s : ℝ) : 0 ≤ d + 2 * s * o + s ^ 2 * d := by
    have square (x y : ℝ) : (x + s * y) ^ 2 = x * x + 2 * s * (x * y) + s ^ 2 * (y * y) := by ring
    simpa only [square, Law.ex_add, Law.ex_const_mul, diagonal, off _ _ ne] using
      μ.ex_nonneg _ fun σ => sq_nonneg (δ (σ j₀) + s * δ (σ j₁))
  have total := moment (fun _ => 1) fun _ => abs_one
  simp only [mul_one, Equiv.sum_comp _ δ, Law.ex_const, sum_const, card_univ, nsmul_eq_mul] at total
  rw [moment a ha, total, ← hd]
  generalize (Fintype.card ι : ℝ) = M at *
  have cancel : o * (∑ j, a j) ^ 2 = o * M ^ 2 * ((∑ j, a j) / M) ^ 2 := by field_simp
  have h₁ : 0 ≤ (d - o) * M * ((∑ j, a j) / M) ^ 2 :=
    mul_nonneg (mul_nonneg (by linarith [dominant (-1)]) pos.le) (sq_nonneg _)
  have h₂ : 0 ≤ (d + o) * M := mul_nonneg (by linarith [dominant 1]) pos.le
  linarith

/-- **The mirror.** Fair signs can be coupled with fair signs of the opposite sum, so that their inner product with any
nearly balanced vector `a` hardly changes. -/
theorem exists_mirror (ι : Type) [Fintype ι] [Nontrivial ι] : ∃ π : Law ((ι → Bool) × (ι → Bool)),
    π.IsCoupling (unif _) (unif _) ∧ (∀ e ∈ π.support, ∑ j, sgn (e.2 j) = -∑ j, sgn (e.1 j)) ∧
      ∀ a : ι → ℝ, (∀ j, |a j| = 1) → (π.ex fun e => (∑ j, (sgn (e.2 j) - sgn (e.1 j)) * a j) ^ 2)
        ≤ 4 * (∑ j, a j) ^ 2 / Fintype.card ι + 8 * √(Fintype.card ι) := by
  classical
  choose flip negated few using exists_flips (ι := ι)
  have shuffled (f : Bool → Bool) (hf : Function.Involutive f) (φ : (ι → Bool) → ℝ) :
      ((unif (ι → Bool)).ex fun e => (unif (Equiv.Perm ι)).ex fun σ => φ fun j => f (e (σ j))) = (unif _).ex φ := by
    rw [Law.ex_comm, ← (unif (Equiv.Perm ι)).ex_const ((unif _).ex φ)]
    exact Law.ex_congr _ fun σ => ex_unif_equiv (σ.symm.arrowCongr hf.toPerm) φ
  refine ⟨(unif (ι → Bool)).bind fun e => law fun σ : Equiv.Perm ι => (fun j => e (σ j), fun j => flip e (σ j)),
    ⟨Law.ext' (shuffled id fun _ => rfl), Law.ext' fun φ => ?_⟩, fun x hx => ?_, fun a ha => ?_⟩
  · -- After shuffling, the flipped string cannot be told from the negated string.
    refine .trans (Law.ex_congr (unif _) fun e => ?_) (shuffled not Bool.not_not φ)
    obtain ⟨τ, hτ⟩ := exists_perm_of_sum_sgn_eq (e := flip e) (e' := fun j => !e j) (by simp [negated])
    simp only [ex_law, Law.ex_pure, ← hτ]
    exact ex_unif_comp (law_mul_left τ) fun σ => φ fun j => !e (σ j)
  · obtain ⟨e, -, hx⟩ := Law.mem_support_bind.1 hx
    obtain ⟨σ, rfl⟩ := mem_support_law.1 hx
    rw [Equiv.sum_comp σ fun j => sgn (flip e j), Equiv.sum_comp σ fun j => sgn (e j), negated]
  have pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have typical := (unif (ι → Bool)).ex_abs_le_sqrt_ex_sq fun e => ∑ j, sgn (e j)
  calc _ ≤ (unif (ι → Bool)).ex fun e =>
          4 * ((∑ j, a j) / Fintype.card ι) ^ 2 * (∑ j, sgn (e j)) ^ 2 + 8 * |∑ j, sgn (e j)| :=
        Law.ex_mono (unif _) fun e => (ex_shuffled_sq_le (fun j => sgn (flip e j) - sgn (e j)) ha).trans <| by
          rw [sum_sub_distrib, negated]; linarith [few e]
    _ ≤ _ := by
        simp only [Law.ex_add, Law.ex_const_mul, ex_sum_sgn_sq] at typical ⊢
        exact add_le_add (le_of_eq (by field_simp)) (by linarith)

end CliqueToHypergraph.Forgery
