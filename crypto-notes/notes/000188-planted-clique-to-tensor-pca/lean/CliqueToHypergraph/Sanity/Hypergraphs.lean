import CliqueToHypergraph.Circuits.Tactic
import CliqueToHypergraph.Clique.Subsets
import Shared.LinearAlgebra.Binomial
import Shared.LinearAlgebra.GrowthTactic

/-!
# Which planted sets can be found

Theorem 1.5 is close to the threshold, as the introduction remarks: in a hypergraph of order `P`, a set of size a little
above `√n / |θ| ^ (1 / (P - 1))` is found by a circuit that counts the hyperedges at each vertex. And it is about
cost: circuits of unbounded size find the set as soon as `θ² s ^ (P - 1)` is a large constant times `ln n`.
-/

noncomputable section

namespace CliqueToHypergraph

open Complexity Filter Finset

variable {P n : ℕ}

/-- Planted clique is the planted dense subhypergraph problem of order 2 and bias 1. -/
theorem withDenseSubhypergraph_two_one (X : Finset (Fin n)) : withDenseSubhypergraph 2 1 X = withClique X := by
  rw [withDenseSubhypergraph_eq, withClique_eq]

namespace Degrees

/-- The sets of `P` vertices of `S` that contain `v`. -/
def edgesAt (P : ℕ) (v : Fin n) (S : Finset (Fin n)) : Finset (Edge P n) := univ.filter fun e => v ∈ e.1 ∧ e.1 ⊆ S

theorem card_edgesAt (k : ℕ) (v : Fin n) (S : Finset (Fin n)) :
    (edgesAt (k + 1) v S).card = if v ∈ S then (S.card - 1).choose k else 0 := by
  split_ifs with hv
  · rw [← card_map (.subtype _)]
    refine (congrArg card ?_).trans (card_filter_powersetCard_subset {v} S (k + 1) (by simpa) (by simp))
    ext
    simp [edgesAt]
    tauto
  · exact card_eq_zero.2 (filter_eq_empty_iff.2 fun e _ he => hv (he.2 he.1))

/-- The number of hyperedges at `v`, less the number of non-edges. -/
def degree (G : Hypergraph P n) (v : Fin n) : ℝ := ∑ e ∈ edgesAt P v univ, sgn (G e)

theorem ex_degree {θ : ℝ} (hθ : |θ| ≤ 1) (S : Finset (Fin n)) (v : Fin n) :
    (withDenseSubhypergraph P θ S).ex (degree · v) = (edgesAt P v S).card * θ := by
  simp only [degree, withDenseSubhypergraph_eq, planted_eq, Law.ex_sum, ex_signs_sgn, apply_ite clip, clip_zero,
    clip_of_abs_le hθ, ← sum_filter, edgesAt, filter_filter, subset_univ, and_true, sum_const, nsmul_eq_mul]

theorem subGaussian_degree (k : ℕ) (θ : ℝ) (S : Finset (Fin n)) (v : Fin n) :
    (withDenseSubhypergraph (k + 1) θ S).SubGaussian (degree · v) (n ^ k) := by
  have few : (edgesAt (k + 1) v univ).card ≤ n ^ k := by
    rw [card_edgesAt, ite_eq_left (mem_univ v), card_univ, Fintype.card_fin]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
  refine (Law.SubGaussian.pi_sum (X := fun _ => sgn) fun _ _ =>
    Law.subGaussian_of_abs_le fun b _ => (abs_sgn b).le).mono ?_
  rw [sum_const, one_pow, nsmul_eq_mul, mul_one]
  exact_mod_cast few

/-- The vertices whose degree is nearer to `M` than to 0. -/
def select (M : ℝ) (G : Hypergraph P n) (v : Fin n) : Bool := |degree G v - M| < |degree G v|

theorem hasCirc_select (P : ℕ) : ∃ K : ℕ, ∀ n ≥ 2, ∀ M, HasCirc (select M : Hypergraph P n → _) (n ^ K) := by
  apply Exists.intro
  intro n (hn : 2 ≤ n) M
  have few : Fintype.card (Edge P n) ≤ n ^ P := by
    rw [← Nat.card_eq_fintype_card, Set.powersetCard.card, Nat.card_fin]; exact Nat.choose_le_pow _ _
  apply HasCirc.mono
  · apply LocalCirc.hasCirc
    unfold select degree
    easy_rules
  · poly_size

/-- The selection is right unless some degree strays half way from its mean, which is `M` in `S` and 0 elsewhere. -/
theorem le_pr_select {k : ℕ} {θ M : ℝ} (hθ : |θ| ≤ 1) {S : Finset (Fin n)} (hM : (S.card - 1).choose k * θ = M) :
    1 - n * (2 * Real.exp (-((|M| / 2) ^ 2 / (2 * n ^ k))))
      ≤ (withDenseSubhypergraph (k + 1) θ S).pr fun G => ∀ v, select M G v ↔ v ∈ S := by
  have strays := Law.pr_exists_le_card_mul_const _ fun v =>
    (subGaussian_degree k θ S v).abs (t := |M| / 2) (by positivity)
  rw [Fintype.card_fin] at strays
  refine (sub_le_sub_left strays 1).trans <| (Law.pr_not _ _).ge.trans <| Law.pr_mono _ fun G none v => ?_
  have near := not_le.1 (not_exists.1 none v)
  have apart : |M| ≤ |degree G v| + |degree G v - M| := by simpa using abs_sub (degree G v) (degree G v - M)
  rw [ex_degree hθ, card_edgesAt] at near
  rw [select, decide_eq_true_eq]
  split_ifs at near with hv
  · rw [hM] at near
    exact iff_of_true (by linarith) hv
  · rw [Nat.cast_zero, zero_mul, sub_zero] at near
    exact iff_of_false (by linarith) hv

theorem pow_le_choose_pred {k s : ℕ} (hk : 1 ≤ k) (hs : 2 * k ≤ s) : s ^ k ≤ (2 * k) ^ k * (s - 1).choose k :=
  calc s ^ k ≤ (2 * (s - 1)) ^ k := Nat.pow_le_pow_left (by omega) k
    _ ≤ 2 ^ k * ((s - 1).choose k * k ^ k) := by
        rw [mul_pow]; exact Nat.mul_le_mul_left _ (Nat.pow_le_choose_mul_pow (by omega))
    _ = _ := by ring

end Degrees

/-- **Counting degrees.** Circuits of polynomial size find the planted set once `|θ| s ^ (P - 1)` is a large constant
times `√(n ^ (P - 1) ln n)`. -/
theorem large_subhypergraphs_findable (P : ℕ) (hP : 2 ≤ P) : ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∀ θ : ℝ, |θ| ≤ 1 → ∀ s ≤ n,
    C * √(n ^ (P - 1) * Real.log n) ≤ |θ| * s ^ (P - 1) → Findable n s (withDenseSubhypergraph P θ) (n ^ C) 0.95 := by
  obtain ⟨k, rfl⟩ : ∃ k, P = k + 1 := ⟨P - 1, by omega⟩
  obtain ⟨K, small⟩ := Degrees.hasCirc_select (k + 1)
  obtain ⟨C, constant, exponent⟩ : ∃ C, (2 * k) ^ k * 4 ≤ C ∧ K ≤ C := ⟨_, le_max_left _ _, le_max_right _ _⟩
  have estimates : ∀ᶠ n : ℕ in atTop, 40 ≤ n ∧ 1 ≤ Real.log n := by growth
  refine ⟨C, estimates.mono fun n ⟨hn, log⟩ θ hθ s hs large => ?_⟩
  rw [Nat.add_sub_cancel] at large
  have hn' : (40 : ℝ) ≤ n := by exact_mod_cast hn
  have spread : 1 ≤ n ^ k * Real.log n := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) log
  have enough : C ≤ s ^ k := by
    exact_mod_cast (le_mul_of_one_le_right C.cast_nonneg (Real.one_le_sqrt.2 spread)).trans <|
      large.trans (mul_le_of_le_one_left (by positivity) hθ)
  -- The mean degree inside the set is `4 √(ln n)` standard deviations or more.
  have signal : 4 * √(n ^ k * Real.log n) ≤ |(s - 1).choose k * θ| := by
    have edges := Degrees.pow_le_choose_pred (k := k) (s := s) (by omega)
      (le_of_pow_le_pow_left₀ (n := k) (by omega) s.zero_le (by omega))
    have pos : 0 < (2 * k) ^ k := Nat.pow_pos (by omega)
    generalize (2 * k) ^ k = c at *
    have constant : (c * 4 : ℝ) ≤ C := by exact_mod_cast constant
    have edges : (s ^ k : ℝ) ≤ c * (s - 1).choose k := by exact_mod_cast edges
    refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 pos)
    rw [abs_mul, Nat.abs_cast]
    linarith [mul_le_mul_of_nonneg_right constant (Real.sqrt_nonneg (n ^ k * Real.log n)),
      mul_le_mul_of_nonneg_left edges (abs_nonneg θ)]
  refine ⟨Degrees.select ((s - 1).choose k * θ), (small n (by omega) _).mono (Nat.pow_le_pow_right (by omega) exponent),
    Law.const_le_ex_support _ fun S hS =>
      le_trans ?_ (Degrees.le_pr_select hθ (by rw [card_of_mem_uniformSubset hs hS]))⟩
  generalize |(s - 1).choose k * θ| = M at *
  have square := pow_le_pow_left₀ (by positivity) signal 2
  rw [mul_pow, Real.sq_sqrt (by linarith)] at square
  have pos : (0 : ℝ) < n := by linarith
  have tail : n ^ 2 ≤ Real.exp ((M / 2) ^ 2 / (2 * n ^ k)) := by
    rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow, le_div_iff₀ (by positivity), Nat.cast_ofNat]
    linarith
  rw [le_sub_comm, Real.exp_neg, ← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  linarith [mul_le_mul_of_nonneg_right hn' pos.le]

namespace Search

/-- The sets of `P` vertices of `S`. -/
def edgesIn (P : ℕ) (S : Finset (Fin n)) : Finset (Edge P n) := univ.filter fun e => e.1 ⊆ S

theorem mem_edgesIn {S : Finset (Fin n)} {e : Edge P n} : e ∈ edgesIn P S ↔ e.1 ⊆ S := by simp [edgesIn]

theorem card_edgesIn (S : Finset (Fin n)) : (edgesIn P S).card = S.card.choose P := by
  rw [← card_map (.subtype _), ← card_powersetCard]
  congr 1
  ext
  simp [edgesIn]

/-- Each vertex of `S` that `S'` lacks has edges in `S` that `S'` lacks. -/
theorem le_card_edgesIn_sdiff (k : ℕ) (S S' : Finset (Fin n)) :
    (S \ S').card * (S.card - 1).choose k ≤ (edgesIn (k + 1) S \ edgesIn (k + 1) S').card * (k + 1) := by
  refine card_mul_le_card_mul (fun v e => v ∈ e.1) (fun v hv => ?_) fun e _ => ?_
  · rw [Finset.mem_sdiff] at hv
    rw [← ite_eq_left (c := v ∈ S) (t := (S.card - 1).choose k) (e := 0) hv.1, ← Degrees.card_edgesAt]
    refine card_le_card fun e he => ?_
    simp only [Degrees.edgesAt, edgesIn, mem_bipartiteAbove, Finset.mem_sdiff, mem_filter, mem_univ, true_and] at he ⊢
    exact ⟨⟨he.2, fun inside => hv.2 (inside he.1)⟩, he.1⟩
  · exact (card_le_card fun v hv => (mem_filter.1 hv).2).trans_eq e.2

/-- How well the set `S` explains the signs of `G`. -/
def fit (θ : ℝ) (G : Hypergraph P n) (S : Finset (Fin n)) : ℝ := ∑ e ∈ edgesIn P S, θ * sgn (G e)

/-- Another set of the same size rarely fits as well as the planted set. -/
theorem pr_fit_le {θ : ℝ} (hθ : |θ| ≤ 1) {S S' : Finset (Fin n)} (same : S'.card = S.card) :
    ((withDenseSubhypergraph P θ S).pr fun G => fit θ G S ≤ fit θ G S')
      ≤ Real.exp (-(θ ^ 2 * (edgesIn P S \ edgesIn P S').card / 4)) := by
  have balance : (edgesIn P S' \ edgesIn P S).card = (edgesIn P S \ edgesIn P S').card :=
    card_sdiff_comm (by rw [card_edgesIn, card_edgesIn, same])
  have tail (A : Finset (Edge P n)) (c : Edge P n → ℝ) : (withDenseSubhypergraph P θ S).SubGaussian
      (fun G => ∑ e ∈ A, c e * sgn (G e)) (∑ e ∈ A, c e ^ 2) :=
    Law.SubGaussian.pi_sum (X := fun e b => c e * sgn b) fun e _ => by
      simpa using Law.subGaussian_of_abs_le (X := fun b => c e * sgn b) (c := |c e|) fun b _ => by simp [abs_mul]
  let c (e : Edge P n) : ℝ := if e.1 ⊆ S then θ else -θ
  have split (f : Edge P n → ℝ) : ∑ e ∈ (edgesIn P S \ edgesIn P S').disjUnion _ disjoint_sdiff_sdiff, c e * f e
      = ∑ e ∈ edgesIn P S, θ * f e - ∑ e ∈ edgesIn P S', θ * f e := by
    rw [sum_disjUnion, ← sum_sdiff_sub_sum_sdiff, sub_eq_add_neg, ← sum_neg_distrib]
    congr 1 <;> refine sum_congr rfl fun e he => ?_
    · simp [c, mem_edgesIn.1 (Finset.mem_sdiff.1 he).1]
    · simp [c, mt mem_edgesIn.2 (Finset.mem_sdiff.1 he).2]
  have tail := (tail ((edgesIn P S \ edgesIn P S').disjUnion _ disjoint_sdiff_sdiff) c).lower
    (t := θ ^ 2 * (edgesIn P S \ edgesIn P S').card) (by positivity)
  have mean : ((withDenseSubhypergraph P θ S).ex fun G =>
      ∑ e ∈ (edgesIn P S \ edgesIn P S').disjUnion _ disjoint_sdiff_sdiff, c e * sgn (G e))
      = θ ^ 2 * (edgesIn P S \ edgesIn P S').card := by
    simp only [withDenseSubhypergraph_eq, planted_eq, Law.ex_sum, Law.ex_const_mul, ex_signs_sgn, apply_ite clip,
      clip_zero, clip_of_abs_le hθ]
    rw [sum_disjUnion, mul_comm, ← nsmul_eq_mul, ← sum_const, ← add_zero (∑ _ ∈ _, θ ^ 2)]
    congr 1
    · exact sum_congr rfl fun e he => by simp [c, sq, mem_edgesIn.1 (Finset.mem_sdiff.1 he).1]
    · exact sum_eq_zero fun e he => by simp [mt mem_edgesIn.2 (Finset.mem_sdiff.1 he).2]
  have spread : ∑ e ∈ (edgesIn P S \ edgesIn P S').disjUnion _ disjoint_sdiff_sdiff, c e ^ 2
      = 2 * (θ ^ 2 * (edgesIn P S \ edgesIn P S').card) := by
    rw [sum_congr rfl (g := fun _ => θ ^ 2) fun e _ => by simp only [c]; split_ifs <;> ring, sum_const, card_disjUnion,
      balance, nsmul_eq_mul]
    push_cast
    ring
  rw [mean, spread] at tail
  refine (Law.pr_mono _ fun G worse => ?_).trans (tail.trans_eq (congrArg (Real.exp <| -·) ?_))
  · rw [split, sub_self]
    exact sub_nonpos.2 worse
  · generalize θ ^ 2 * (edgesIn P S \ edgesIn P S').card = a
    obtain rfl | ne := eq_or_ne a 0
    · simp
    · field_simp
      norm_num

theorem sum_pow_card_symmDiff (q : ℝ) (S : Finset (Fin n)) : ∑ S', q ^ (symmDiff S' S).card = (1 + q) ^ n := by
  refine ((symmDiff_left_involutive S).bijective.sum_comp fun T => q ^ T.card).trans ?_
  simpa using (prod_one_add (f := fun _ => q) (univ : Finset (Fin n))).symm

end Search

open Search in
/-- **Exhaustive search** finds the planted set once `θ² s ^ (P - 1)` is a large constant times `ln n`. -/
theorem faint_sets_found_by_search (P : ℕ) (hP : 2 ≤ P) : ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∀ θ : ℝ, |θ| ≤ 1 → ∀ s ≤ n,
    C * Real.log n ≤ θ ^ 2 * s ^ (P - 1) → ∃ W, Findable n s (withDenseSubhypergraph P θ) W 0.95 := by
  obtain ⟨k, rfl⟩ : ∃ k, P = k + 1 := ⟨P - 1, by omega⟩
  have estimates : ∀ᶠ n : ℕ in atTop, 40 ≤ n ∧ 1 ≤ Real.log n := by growth
  refine ⟨(2 * k) ^ k * (16 * (k + 1)), estimates.mono fun n ⟨hn, log⟩ θ hθ s hs large => ?_⟩
  rw [Nat.add_sub_cancel] at large
  have hn' : (40 : ℝ) ≤ n := by exact_mod_cast hn
  have enough : (2 * k) ^ k * (16 * (k + 1)) ≤ s ^ k := by
    exact_mod_cast (le_mul_of_one_le_right (Nat.cast_nonneg _) log).trans <|
      large.trans (mul_le_of_le_one_left (by positivity) ((sq_le_one_iff_abs_le_one θ).2 hθ))
  have signal : 16 * (k + 1) * Real.log n ≤ θ ^ 2 * (s - 1).choose k := by
    have edges := Degrees.pow_le_choose_pred (k := k) (s := s) (by omega)
      (le_of_pow_le_pow_left₀ (n := k) (by omega) s.zero_le ((Nat.le_mul_of_pos_right _ (by omega)).trans enough))
    have pos : 0 < (2 * k) ^ k := Nat.pow_pos (by omega)
    generalize (2 * k) ^ k = c at *
    have edges : (s ^ k : ℝ) ≤ c * (s - 1).choose k := by exact_mod_cast edges
    push_cast at large
    refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 pos)
    linarith [mul_le_mul_of_nonneg_left edges (sq_nonneg θ)]
  choose best size is_best using fun G : Hypergraph (k + 1) n =>
    exists_max_image _ (fit θ G) (powersetCard_univ_nonempty hs)
  refine ⟨_, fun G v => v ∈ best G, .table _, Law.const_le_ex_support _ fun S hS => ?_⟩
  obtain rfl := card_of_mem_uniformSubset hs hS
  have each (S' : Finset (Fin n)) : ((withDenseSubhypergraph (k + 1) θ S).pr fun G =>
      S' ≠ S ∧ S'.card = S.card ∧ fit θ G S ≤ fit θ G S')
      ≤ (1 / n ^ 2 : ℝ) ^ (symmDiff S' S).card - if S' = S then 1 else 0 := by
    split_ifs with same
    · simp [same]
    by_cases equal : S'.card = S.card
    swap
    · simp [equal]
    refine (Law.pr_mono _ fun G h => h.2.2).trans ((pr_fit_le hθ equal).trans ?_)
    have apart : (symmDiff S' S).card = 2 * (S \ S').card := by
      rw [symmDiff_def, sup_eq_union, card_union_of_disjoint disjoint_sdiff_sdiff, card_sdiff_comm equal, two_mul]
    have many : ((S \ S').card * (S.card - 1).choose k : ℝ)
        ≤ (edgesIn (k + 1) S \ edgesIn (k + 1) S').card * (k + 1) := by exact_mod_cast le_card_edgesIn_sdiff k S S'
    rw [sub_zero, apart, ← Real.exp_log (show (0 : ℝ) < 1 / n ^ 2 by positivity), ← Real.exp_nat_mul, Real.exp_le_exp,
      one_div, Real.log_inv, Real.log_pow]
    push_cast
    refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < k + 1 by positivity)
    linarith [mul_le_mul_of_nonneg_left many (sq_nonneg θ), mul_le_mul_of_nonneg_left signal (S \ S').card.cast_nonneg]
  have rivals := ((withDenseSubhypergraph (k + 1) θ S).pr_exists_le _).trans (sum_le_sum fun S' _ => each S')
  rw [sum_sub_distrib, sum_pow_card_symmDiff, sum_ite_eq', ite_eq_left (mem_univ _)] at rivals
  have rare : (1 + 1 / n ^ 2 : ℝ) ^ n ≤ 1.05 :=
    calc _ ≤ Real.exp (1 / n ^ 2) ^ n := by gcongr; linarith [Real.add_one_le_exp (1 / n ^ 2 : ℝ)]
      _ ≤ Real.exp (1 / 40) := by
          rw [← Real.exp_nat_mul, Real.exp_le_exp, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
      _ ≤ _ := (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  refine le_trans (by linarith) <| (sub_le_sub_left rivals 1).trans <| (Law.pr_not _ _).ge.trans <|
    Law.pr_mono _ fun G alone v => decide_eq_true_iff.trans ?_
  rw [not_not.1 fun ne =>
    alone ⟨best G, ne, mem_powersetCard_univ.1 (size G), is_best G S (mem_powersetCard_univ.2 rfl)⟩]

end CliqueToHypergraph
