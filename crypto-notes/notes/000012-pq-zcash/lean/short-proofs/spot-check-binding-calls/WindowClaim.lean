import Mathlib
/-! The claim of the window theorem (Theorem 5) for a fixed z and fixed database (DB) state: domination by c + Bin and
Markov on pp^θ. -/
open Finset Classical
namespace SpotCheckBinding.CascadePassMoment

/-- E g(Bin(m, 1/a)). -/
noncomputable def binE (m : ℕ) (a : ℝ) (g : ℕ → ℝ) : ℝ :=
  ∑ k ∈ range (m+1), m.choose k * ((1/a)^k * (1 - 1/a)^(m-k) * g k)

lemma bin_law {A : Type} [Fintype A] {n : ℕ} (S : Finset (Fin n)) (D : Fin n → A) [Nonempty A]
    (g : ℕ → ℝ) : ∑ ω : Fin n → A, g (S.filter fun i => ω i = D i).card
      = (Fintype.card A : ℝ)^n * binE S.card (Fintype.card A) g := by
  have hA : (0:ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hA1 : 1 ≤ Fintype.card A := Fintype.card_pos
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := S.powerset)
    (g := fun ω : Fin n → A => S.filter fun i => ω i = D i)
    (fun ω _ => mem_powerset.mpr (filter_subset _ _))]
  unfold binE
  simp only [← nsmul_eq_mul]
  rw [← sum_powerset_apply_card (fun k => (1/(Fintype.card A:ℝ))^k *
    (1 - 1/(Fintype.card A:ℝ))^(S.card-k) * g k), mul_sum]
  refine sum_congr rfl fun R hR => ?_
  have hR := mem_powerset.mp hR
  rw [sum_congr rfl (g := fun _ => g R.card) (fun ω hω => by rw [(mem_filter.mp hω).2]),
    sum_const, nsmul_eq_mul, ← mul_assoc]
  congr 1
  have : (univ.filter fun ω : Fin n → A => (S.filter fun i => ω i = D i) = R) =
      Fintype.piFinset fun i => if i ∈ R then {D i} else if i ∈ S \ R then univ.erase (D i) else univ := by
    ext ω
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, Finset.ext_iff]
    refine forall_congr' fun i => ?_
    by_cases h1 : i ∈ R
    · simp [h1, hR h1]
    · by_cases h2 : i ∈ S <;> simp [h1, h2]
  rw [this, Fintype.card_piFinset]
  have e : ∀ i, (((if i ∈ R then {D i} else if i ∈ S \ R then univ.erase (D i) else univ : Finset A).card : ℕ) : ℝ)
      = Fintype.card A * ((if i ∈ R then 1/(Fintype.card A:ℝ) else 1) *
        (if i ∈ S \ R then 1 - 1/(Fintype.card A:ℝ) else 1)) := by
    intro i
    by_cases h1 : i ∈ R
    · simp [h1]
    · by_cases h2 : i ∈ S
      · simp [h1, h2, Nat.cast_sub hA1]; field_simp
      · simp [h1, h2]
  rw [Nat.cast_prod, prod_congr rfl (fun i _ => e i), prod_mul_distrib, prod_mul_distrib,
    prod_ite_mem, prod_ite_mem, univ_inter, univ_inter, prod_const, prod_const, prod_const,
    card_sdiff_of_subset hR, card_univ, Fintype.card_fin]

variable {J : Type} [Fintype J] (n σ : J → ℕ)
/-- pp(z) = Π_s (fraction of right calls); a = answers already in DB, ω = fresh uniform answers. -/
noncomputable def pp (a : ∀ s, Fin (n s) → Option (Fin (2^σ s))) (D ω : ∀ s, Fin (n s) → Fin (2^σ s)) : ℝ :=
  ∏ s, ((univ.filter fun i => (a s i).getD (ω s i) = D s i).card : ℝ) / n s
noncomputable def cor (a : ∀ s, Fin (n s) → Option (Fin (2^σ s))) (D : ∀ s, Fin (n s) → Fin (2^σ s))
    (s : J) : ℕ := (univ.filter fun i => a s i = some (D s i)).card

/-- **Window theorem, claim.** Win = the strata s ≥ T. If Π_{s∈Win} E[((c_s+Bin(n_s-c_s,2^-σ_s))/n_s)^θ] ≤ δ·τ^θ
with c = current cor, then Pr_ω[pp > τ] ≤ δ. -/
theorem claim (a : ∀ s, Fin (n s) → Option (Fin (2^σ s))) (D : ∀ s, Fin (n s) → Fin (2^σ s))
    (Win : Finset J) (θ δ τ : ℝ) (hθ : 0 < θ) (hτ : 0 < τ)
    (hd : ∏ s ∈ Win, binE (n s - cor n σ a D s) (2^σ s)
      (fun k => (((cor n σ a D s : ℝ) + k) / n s) ^ θ) ≤ δ * τ ^ θ) :
    ((univ.filter fun ω => τ < pp n σ a D ω).card : ℝ)
      ≤ δ * Fintype.card (∀ s, Fin (n s) → Fin (2^σ s)) := by
  let S : ∀ s, Finset (Fin (n s)) := fun s => univ.filter fun i => ¬ a s i = some (D s i)
  have hS : ∀ s, (S s).card = n s - cor n σ a D s := fun s => by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin (n s))))
      (fun i => a s i = some (D s i))
    simp only [card_univ, Fintype.card_fin] at this
    unfold cor; simp only [S]; omega
  let G : ∀ s, (Fin (n s) → Fin (2^σ s)) → ℝ := fun s x => if s ∈ Win then
    (((cor n σ a D s : ℝ) + (((S s).filter fun i => x i = D s i).card : ℕ)) / n s) ^ θ else 1
  have G0 : ∀ s x, 0 ≤ G s x := fun s x => by simp only [G]; split_ifs <;> positivity
  have h1 : ∀ ω, pp n σ a D ω ^ θ ≤ ∏ s, G s (ω s) := by
    intro ω
    unfold pp
    rw [← Real.finset_prod_rpow _ _ (fun _ _ => by positivity)]
    refine prod_le_prod₀ (fun _ _ => by positivity) fun s _ => ?_
    simp only [G]
    split_ifs
    · apply Real.rpow_le_rpow (by positivity) _ hθ.le
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have : (univ.filter fun i => (a s i).getD (ω s i) = D s i).card
          ≤ cor n σ a D s + ((S s).filter fun i => ω s i = D s i).card := by
        refine le_trans (card_le_card ?_) (card_union_le _ _)
        intro i hi
        have hi := (mem_filter.mp hi).2
        simp only [S, mem_union, mem_filter, mem_univ, true_and]
        cases h : a s i <;> simp_all
      exact_mod_cast this
    · apply Real.rpow_le_one (by positivity) _ hθ.le
      apply div_le_one_of_le₀ _ (by positivity)
      have := card_le_univ (univ.filter fun i => (a s i).getD (ω s i) = D s i)
      rw [Fintype.card_fin] at this
      exact_mod_cast this
  have h2 : ∑ ω : (∀ s, Fin (n s) → Fin (2^σ s)), ∏ s, G s (ω s) = ∏ s, ∑ x, G s x := by
    rw [prod_univ_sum, Fintype.piFinset_univ]
  have h3 : ∀ s, ∑ x, G s x = (Fintype.card (Fin (n s) → Fin (2^σ s)) : ℝ) *
      (if s ∈ Win then binE (n s - cor n σ a D s) (2^σ s)
        (fun k => (((cor n σ a D s : ℝ) + k) / n s) ^ θ) else 1) := by
    intro s
    simp only [G]
    split_ifs
    · have := bin_law (S s) (D s) (fun k => (((cor n σ a D s : ℝ) + k) / n s) ^ θ)
      rw [hS] at this
      convert this <;> simp
    · simp
  rw [prod_congr rfl (fun s _ => h3 s), prod_mul_distrib, prod_ite_mem, univ_inter, ← Nat.cast_prod,
    ← Fintype.card_pi] at h2
  have h4 : ((univ.filter fun ω => τ < pp n σ a D ω).card : ℝ) * τ ^ θ
      ≤ ∑ ω : (∀ s, Fin (n s) → Fin (2^σ s)), ∏ s, G s (ω s) := by
    rw [← nsmul_eq_mul]
    refine le_trans (card_nsmul_le_sum _ _ _ fun ω hω => ?_) (sum_le_sum_of_subset_of_nonneg
      (filter_subset _ _) fun ω _ _ => prod_nonneg fun s _ => G0 s _)
    exact le_trans (Real.rpow_le_rpow hτ.le (mem_filter.mp hω).2.le hθ.le) (h1 ω)
  rw [h2] at h4
  have h5 := h4.trans (mul_le_mul_of_nonneg_left hd (by positivity))
  have : 0 < τ ^ θ := Real.rpow_pos_of_pos hτ θ
  apply le_of_mul_le_mul_right _ this
  refine h5.trans (le_of_eq ?_); ring

/-- Non-vacuity: one unanswered 3-bit call, moment 1/8 = (1/4)(1/2)^1. -/
example := claim (J := Unit) (fun _ => 1) (fun _ => 3) (fun _ _ => none) (fun _ _ => 0) univ 1 (1/4) (1/2)
  one_pos (by norm_num) (by simp [binE, cor, sum_range_succ]; norm_num)
#print axioms claim
end SpotCheckBinding.CascadePassMoment
