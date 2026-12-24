import CoinFlipping.Statements
import CoinFlipping.Teams.SpectralSample

/-!
# Graph properties (end of Section 7)

The spectral sample of a graph property is invariant under permutations of the vertices. A random permutation moves a
tuple of edges that covers many vertices to a tuple of small weight, so by Lemma 7.1 the sample is rarely nonempty and
smaller than about `log² v`. The paper averages the weights by convexity. We use Markov's inequality instead.
-/

noncomputable section

namespace CoinFlipping

open Equiv Finset Real

namespace Graphs

variable {v n j : ℕ}

/-- A random permutation sends distinct vertices to any given places with the same probability. -/
theorem pr_perm_le (a : Fin j ↪ Fin v) (b : Fin j → Fin v) :
    ((unif (Perm (Fin v))).pr fun ρ => ∀ k, ρ (a k) = b k) ≤ 1 / v.descFactorial j := by
  by_cases hb : b.Injective
  · have : Nonempty (Fin j ↪ Fin v) := ⟨a⟩
    have uniform : (law fun ρ : Perm (Fin v) => a.trans ρ.toEmbedding) = unif _ := law_eq_unif_of_symm fun c d => by
      obtain ⟨τ, hτ⟩ := Perm.exists_extending_pair _ _ d.injective c.injective
      exact ⟨Equiv.mulLeft τ, fun ρ => by simp [DFunLike.ext_iff, ← hτ]⟩
    simpa [DFunLike.ext_iff] using (pr_eq_of_unif uniform ⟨b, hb⟩).le
  · rw [Law.pr_eq_zero _ fun ρ h => hb fun k l e => a.injective (ρ.injective (by rw [h, h, e]))]
    positivity

/-- A permutation of the variables that preserves a function preserves its spectral sample. -/
theorem ex_spectralSample_map {f : (Fin n → Bool) → Bool} {σ : Perm (Fin n)} (hf : ∀ x, f (x ∘ σ) = f x)
    (φ : Finset (Fin n) → ℝ) : ((spectralSample f).ex fun S => φ (S.map σ.toEmbedding)) = (spectralSample f).ex φ := by
  rw [ex_spectralSample, ex_spectralSample, eq_comm, ← σ.finsetCongr.sum_comp]
  refine sum_congr rfl fun S _ => congrArg (· ^ 2 * φ (S.map σ.toEmbedding)) (Eq.symm ?_)
  rw [Cube.coeff, ← ex_unif_equiv (σ.symm.arrowCongr (.refl _))]
  exact Law.ex_congr _ fun x => congrArg₂ _ (congrArg _ (hf x)) (prod_map S σ.toEmbedding fun i => bitSign (x i)).symm

/-- The variables are the edges of a graph on `v` vertices, and the permutations of the vertices act on them. -/
structure Labeling (n v : ℕ) where
  ends : Fin n → Finset (Fin v)
  injective : ends.Injective
  card_ends : ∀ i, #(ends i) = 2
  act : Perm (Fin v) → Perm (Fin n)
  ends_act : ∀ ρ i, ends (act ρ i) = (ends i).map ρ.toEmbedding

variable (G : Labeling n v) (w : TupleWeights n j)

/-- A tuple of edges that covers `j` vertices is moved to one of small weight, on average. -/
theorem ex_weight_le {U : Fin j → Fin n} {a : Fin j ↪ Fin v} (covers : ∀ k, a k ∈ G.ends (U k)) :
    ((unif (Perm (Fin v))).ex fun ρ => w.weight (G.act ρ ∘ U)) ≤ 2 ^ j * (1 / v.descFactorial j) := by
  rw [← ex_law (fun ρ => G.act ρ ∘ U) w.weight, Law.ex_eq_sum]
  refine (sum_le_sum (g := fun U' => 2 ^ j * (1 / v.descFactorial j) * w.weight U') fun U' _ =>
    mul_le_mul_of_nonneg_right ?_ (w.pos U').le).trans ?_
  · rw [pr_law]
    refine ((Law.pr_exists_mem_le_card_mul _ (Fintype.piFinset fun k => G.ends (U' k)) fun b _ =>
      pr_perm_le a b).trans_eq ?_).trans' (Law.pr_mono _ fun ρ h => ⟨fun k => ρ (a k), ?_, fun _ => rfl⟩)
    · simp [G.card_ends]
    · exact Fintype.mem_piFinset.2 fun k => by rw [← h, Function.comp_apply, G.ends_act]; exact mem_map_of_mem _ (covers k)
  · rw [← mul_sum]
    exact mul_le_of_le_one_right (by positivity) w.total

/-- A set of `j²` edges is rare after a random permutation. -/
theorem le_ex_rarity {R : ℝ} (hj : 1 ≤ j) (few : 2 * j ≤ v) (R0 : 0 < R) (hR : 8 * R ^ 3 ≤ v) {S : Finset (Fin n)}
    (hS : j ^ 2 ≤ #S) : R / 2 ≤ (unif (Perm (Fin v))).ex fun ρ => w.rarity (S.map (G.act ρ).toEmbedding) := by
  have many : j ≤ #(S.biUnion G.ends) := by
    refine (Nat.pow_le_pow_iff_left two_ne_zero).1 (hS.trans (le_trans ?_ (Nat.choose_le_pow _ 2)))
    rw [← card_powersetCard]
    exact card_le_card_of_injOn G.ends
      (fun i hi => mem_coe.2 (mem_powersetCard.2 ⟨subset_biUnion_of_mem G.ends hi, G.card_ends i⟩)) G.injective.injOn
  obtain ⟨a⟩ : Nonempty (Fin j ↪ S.biUnion G.ends) := Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_fin, Fintype.card_coe])
  choose U hU covers using fun k => mem_biUnion.1 (a k).2
  have j0 : (0 : ℝ) < j := Nat.cast_pos.2 hj
  have v0 : (0 : ℝ) < v := lt_of_lt_of_le (by positivity) hR
  have mean : ((unif (Perm (Fin v))).ex fun ρ => w.weight (G.act ρ ∘ U)) * R ^ (3 * j) ≤ 1 / 2 := by
    have half : (v / 2 : ℝ) ^ j ≤ v.descFactorial j := by
      refine le_trans (pow_le_pow_left₀ (by positivity) ?_ j) (Nat.cast_le.2 (Nat.pow_sub_le_descFactorial v j)
        |>.trans' (Nat.cast_pow _ _).ge)
      rw [div_le_iff₀ two_pos]
      exact_mod_cast (by omega : v ≤ (v + 1 - j) * 2)
    calc _ ≤ 2 ^ j * (1 / (v / 2) ^ j) * R ^ (3 * j) := by
          grw [ex_weight_le G w (a := a.trans (.subtype _)) covers, half]
      _ = (4 * R ^ 3 / v) ^ j := by rw [pow_mul, one_div, ← inv_pow, ← mul_pow, ← mul_pow]; congr 1; field_simp; norm_num
      _ ≤ (1 / 2) ^ j := pow_le_pow_left₀ (by positivity) (by rw [div_le_iff₀ v0]; linarith) j
      _ ≤ 1 / 2 := pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
  have markov {t : ℝ} (ht : 0 < t) : R - R * (t * R ^ (3 * j)) ≤ t ^ (-(3 * j : ℝ)⁻¹) := by
    rcases le_total 1 (t * R ^ (3 * j)) with h | h
    · linarith [rpow_nonneg ht.le (-(3 * j : ℝ)⁻¹), le_mul_of_one_le_right R0.le h]
    · refine (sub_le_self R (by positivity)).trans ?_
      rw [rpow_neg ht.le, ← inv_rpow ht.le, le_rpow_inv_iff_of_pos R0.le (by positivity) (by positivity)]
      rw [← one_div, le_div_iff₀ ht, mul_comm]
      exact_mod_cast h
  refine le_trans ?_ (Law.ex_mono _ fun ρ => (markov (w.pos _)).trans
    (w.le_rarity (U := G.act ρ ∘ U) fun k => mem_map_of_mem _ (hU k)))
  rw [Law.ex_sub, Law.ex_const, Law.ex_const_mul, Law.ex_mul_const]
  linarith [mul_le_mul_of_nonneg_left mean R0.le]

variable {f : (Fin n → Bool) → Bool} (hf : ∀ ρ x, f (x ∘ G.act ρ) = f x)
include hf

/-- The spectral sample rarely has between `j²` and `4 j²` elements. -/
theorem pr_card_le {k : ℕ} {R : ℝ} (hj : j = 2 ^ k) (few : 2 * j ≤ v) (R0 : 0 < R) (hR : 8 * R ^ 3 ≤ v) :
    ((spectralSample f).pr fun S => j ^ 2 ≤ #S ∧ #S < 4 * j ^ 2) ≤ 2 * 2 ^ (15 * j) / R * totalInfluence (unif _) f := by
  obtain ⟨w, hw⟩ := exists_tuple_weights hj f
  have j1 : 1 ≤ j := hj ▸ Nat.one_le_two_pow
  have j0 : (0 : ℝ) < j := Nat.cast_pos.2 j1
  have moved : w.cost f = (spectralSample f).ex fun S => 2 ^ (-(3 * #S / j : ℝ)) *
      (unif (Perm (Fin v))).ex fun ρ => w.rarity (S.map (G.act ρ).toEmbedding) := by
    simp only [← Law.ex_const_mul]
    rw [Law.ex_comm, ← (unif (Perm (Fin v))).ex_const (w.cost f)]
    refine Law.ex_congr _ fun ρ => ?_
    simpa only [card_map, TupleWeights.cost] using (ex_spectralSample_map (hf ρ) fun S => 2 ^ (-(3 * #S / j : ℝ)) * w.rarity S).symm
  have lower : ((spectralSample f).pr fun S => j ^ 2 ≤ #S ∧ #S < 4 * j ^ 2) * (R / 2 / 2 ^ (12 * j)) ≤ w.cost f := by
    rw [moved, Law.pr_eq, ← Law.ex_mul_const]
    refine Law.ex_mono _ fun S => ?_
    split_ifs with h
    · rw [one_mul, div_eq_inv_mul (R / 2)]
      refine mul_le_mul ?_ (le_ex_rarity G w j1 few R0 hR h.1) (by positivity) (by positivity)
      rw [← rpow_natCast, ← rpow_neg two_pos.le]
      refine rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg ((div_le_iff₀ j0).2 ?_))
      have : (#S : ℝ) ≤ 4 * j ^ 2 := by exact_mod_cast h.2.le
      push_cast
      linarith
    · rw [zero_mul]
      exact mul_nonneg (by positivity) (Law.ex_nonneg _ _ fun _ => w.rarity_nonneg _)
  have I0 : 0 ≤ totalInfluence (unif _) f := sum_nonneg fun _ _ => influence_nonneg ..
  refine ((le_div_iff₀ (by positivity)).2 (lower.trans hw)).trans ?_
  calc _ = 2 * (5 ^ j * 2 ^ (12 * j)) / R * totalInfluence (unif _) f := by field_simp
    _ ≤ 2 * (8 ^ j * 2 ^ (12 * j)) / R * totalInfluence (unif _) f := by gcongr; norm_num
    _ = _ := by rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_mul, ← pow_add]; congr 4; ring

/-- The spectral sample is rarely nonempty, unless the total influence is of order `log² v`. -/
theorem pr_nonempty_le : ∃ J : ℕ, 1 ≤ J ∧ v < 2 ^ (120 * J) ∧
    (spectralSample f).pr (· ≠ ∅) ≤ 2 * totalInfluence (unif _) f / J ^ 2 := by
  have I0 : 0 ≤ totalInfluence (unif _) f := sum_nonneg fun _ _ => influence_nonneg ..
  have markov {m : ℕ} (hm : 0 < m) : ((spectralSample f).pr fun S => m ≤ #S) ≤ totalInfluence (unif _) f / m := by
    simpa [ex_card_spectralSample] using
      (spectralSample f).pr_ge_le (φ := fun S => #S) (fun _ => Nat.cast_nonneg _) (Nat.cast_pos.2 hm)
  rcases lt_or_ge v (2 ^ 60) with small | large
  · refine ⟨1, le_rfl, by omega, le_trans (Law.pr_mono _ fun S h => card_pos.2 (nonempty_iff_ne_empty.2 h))
      ((markov one_pos).trans (by norm_num; linarith))⟩
  obtain ⟨K, lower, upper⟩ : ∃ K, 2 ^ (60 * 2 ^ K) ≤ v ∧ v < 2 ^ (120 * 2 ^ K) := by
    have sixty : 60 ≤ Nat.log 2 v := Nat.le_log_of_pow_le one_lt_two large
    have lower := Nat.pow_log_le_self 2 (x := Nat.log 2 v / 60) (by omega)
    have upper := Nat.lt_pow_succ_log_self one_lt_two (Nat.log 2 v / 60)
    refine ⟨Nat.log 2 (Nat.log 2 v / 60), Nat.pow_le_of_le_log (by omega) (by omega),
      (Nat.lt_pow_succ_log_self one_lt_two v).trans_le (Nat.pow_le_pow_right two_pos ?_)⟩
    rw [Nat.pow_succ] at upper
    omega
  obtain ⟨J, hJ⟩ : ∃ J, J = 2 ^ K := ⟨_, rfl⟩
  have J1 : 1 ≤ J := hJ ▸ Nat.one_le_two_pow
  have J0 : (0 : ℝ) < J := Nat.cast_pos.2 J1
  rw [← hJ] at lower upper
  refine ⟨J, J1, upper, ?_⟩
  have scale (k) (hk : k ∈ range (K + 1)) : ((spectralSample f).pr fun S => (2 ^ k) ^ 2 ≤ #S ∧ #S < 4 * (2 ^ k) ^ 2) ≤
      4 / 32 ^ J * totalInfluence (unif _) f := by
    have le : 2 ^ k ≤ J := hJ ▸ Nat.pow_le_pow_right two_pos (Nat.lt_succ_iff.1 (mem_range.1 hk))
    refine (pr_card_le G hf (R := 2 ^ (20 * J) / 2) rfl (by have := Nat.lt_two_pow_self (n := 60 * J); omega)
      (by positivity) (le_trans (le_of_eq (by ring)) (show (2 : ℝ) ^ (60 * J) ≤ v by exact_mod_cast lower))).trans ?_
    calc _ ≤ 2 * 2 ^ (15 * J) / (2 ^ (20 * J) / 2) * totalInfluence (unif _) f := by gcongr; norm_num
      _ = _ := by rw [show (32 : ℝ) = 2 ^ 5 by norm_num, ← pow_mul]; field_simp; ring
  have cube : 4 * (J : ℝ) ^ 3 ≤ 32 ^ J := by
    exact_mod_cast calc
      4 * J ^ 3 ≤ 4 ^ J * (2 ^ J) ^ 3 := Nat.mul_le_mul (Nat.le_self_pow (by omega) 4)
        (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 3)
      _ = 32 ^ J := by rw [← pow_mul, mul_comm J, pow_mul, ← mul_pow]; norm_num
  have scales : ((K + 1 : ℕ) : ℝ) ≤ J := Nat.cast_le.2 (hJ ▸ Nat.lt_two_pow_self)
  calc _ ≤ ((spectralSample f).pr fun S => ∃ k ∈ range (K + 1), (2 ^ k) ^ 2 ≤ #S ∧ #S < 4 * (2 ^ k) ^ 2) +
        (spectralSample f).pr fun S => J ^ 2 ≤ #S := Law.pr_le_add _ fun S h => by
        have four (k : ℕ) : (2 ^ k) ^ 2 = 4 ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        have lower := Nat.pow_log_le_self 4 (card_ne_zero.2 (nonempty_iff_ne_empty.2 h))
        rcases le_total (Nat.log 4 #S) K with le | ge
        · exact .inl ⟨_, mem_range_succ_iff.2 le, by rwa [four],
            by rw [four, ← pow_succ']; exact Nat.lt_pow_succ_log_self (by norm_num) _⟩
        · exact .inr (by rw [hJ, four]; exact (Nat.pow_le_pow_right (by norm_num) ge).trans lower)
    _ ≤ J * (4 / (4 * J ^ 3) * totalInfluence (unif _) f) + totalInfluence (unif _) f / (J ^ 2 : ℕ) := by
        refine add_le_add ((Law.pr_exists_mem_le_card_mul _ _ scale).trans ?_) (markov (by positivity))
        rw [card_range]
        gcongr
    _ = _ := by push_cast; field_simp; ring

end Graphs

open Graphs in
theorem graphProperties : GraphProperties := by
  refine ⟨7200, fun v hv f hf => ?_⟩
  intro μ
  -- Number the edges.
  let e := (Fintype.equivFin (Edge v)).symm
  let move (ρ : Perm (Fin v)) : Perm (Edge v) := ρ.finsetCongr.subtypeEquiv fun _ => by simp
  let G : Labeling _ v := ⟨fun i => e i, Subtype.val_injective.comp e.injective, fun i => (e i).2,
    fun ρ => e.trans ((move ρ).trans e.symm), fun ρ i => by simp [move]⟩
  let read := e.arrowCongr (.refl Bool)
  obtain ⟨J, J1, few, rare⟩ := pr_nonempty_le G (f := fun y => f (read y)) fun ρ y =>
    (congrArg f (funext fun d => by simp [read, G, move, Edge.map])).trans (hf ρ (read y))
  have total : totalInfluence (unif _) (fun y => f (read y)) = totalInfluence μ f := by
    refine Fintype.sum_equiv e _ _ fun i => ?_
    rw [influence_singleton, influence_singleton, ← pr_unif_equiv read]
    refine Law.pr_congr _ fun y => iff_of_eq (congrArg (f · ≠ _) (funext fun d => ?_))
    obtain ⟨k, rfl⟩ := e.surjective d
    simp [read, Cube.flipAt, Function.update_apply]
  have empty : (spectralSample fun y => f (read y)).pr (· = ∅) = (1 - 2 * μ.pr (f · = true)) ^ 2 := by
    rw [← Law.mass_def, spectralSample, Law.mass_ofMass, Cube.coeff_empty, Law.ex_bitSign_bool,
      pr_unif_equiv read (f · = true)]
  have I0 : 0 ≤ totalInfluence μ f := sum_nonneg fun _ _ => influence_nonneg ..
  have log0 : 0 < logb 2 v := logb_pos one_lt_two (by exact_mod_cast hv)
  have log : logb 2 v ≤ 120 * J :=
    (logb_le_logb_of_le one_lt_two (by positivity) (by exact_mod_cast few.le)).trans_eq
      ((logb_two_two_pow (120 * J)).trans (by push_cast; rfl))
  rw [Law.pr_not, empty, total] at rare
  calc _ ≤ 7200 * totalInfluence μ f / (120 * J) ^ 2 := by
        rw [Law.variance_indicator, mul_pow]
        linarith [show 7200 * totalInfluence μ f / (120 ^ 2 * J ^ 2) = 2 * totalInfluence μ f / J ^ 2 / 4 by ring]
    _ ≤ _ := by gcongr

end CoinFlipping
