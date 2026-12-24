import GroupDiameter.Statements
import GroupDiameter.Tuples
import Shared.Algebra.Groups.Index
import Shared.Algebra.Groups.WordLength

/-! # Mixing a few points by brute force (Lemma 8.1)

A lazy random walk on a connected Schreier graph mixes in time polynomial in the size of the graph. We prove this for
any action on a finite set `X`, and then take the set of `t`-tuples for `X`. -/

noncomputable section

open Equiv Finset MulAction Real

namespace GroupDiameter

section SchreierGraph

variable {G X : Type} [Group G] [MulAction G X] [Fintype X] {S : Finset G} {f : X → ℝ}

local notation "N" => (Fintype.card X : ℝ)

/-- The mean of `f` after a step from `x`. -/
def afterStep (μ : Law G) (f : X → ℝ) (x : X) : ℝ := μ.ex fun g => f (g • x)

omit [Fintype X] in
theorem afterStep_mul (μ₁ μ₂ : Law G) (f : X → ℝ) : afterStep (μ₁ * μ₂) f = afterStep μ₂ (afterStep μ₁ f) := by
  funext x
  simpa only [afterStep, ex_mul, mul_smul] using μ₁.ex_comm μ₂ _

theorem sum_afterStep (μ : Law G) (f : X → ℝ) : ∑ x, afterStep μ f x = ∑ x, f x := by
  simp only [afterStep, ← Law.ex_sum, (MulAction.bijective (_ : G)).sum_comp f, Law.ex_const]

/-- On a connected graph, a function with sum 0 that changes little along every edge is small. -/
theorem sum_sq_le_of_edges [IsPretransitive (Subgroup.closure (S : Set G)) X] (hf : ∑ x, f x = 0) {δ : ℝ} (hδ : 0 ≤ δ)
    (edge : ∀ s ∈ S, ∀ x, |f (s • x) - f x| ≤ δ) : ∑ x, f x ^ 2 ≤ N ^ 3 * δ ^ 2 := by
  have along (x) (w : List (Subgroup.closure (S : Set G))) (hw : ∀ s ∈ w, s.1 ∈ S) :
      |f (w.prod • x) - f x| ≤ w.length * δ := by
    induction w with
    | nil => simp
    | cons s w ih =>
      rw [List.forall_mem_cons] at hw
      rw [List.prod_cons, mul_smul, List.length_cons, Nat.cast_succ, add_one_mul, add_comm]
      exact (abs_sub_le _ _ _).trans (add_le_add (edge s hw.1 (w.prod • x)) (ih hw.2))
  have close (x y) : |f y - f x| ≤ N * δ := by
    obtain ⟨w, short, hw, rfl⟩ := exists_list_smul_eq (Subgroup.closure_closure_coe_preimage (k := (S : Set G)))
      (Set.toFinite _) (mem_orbit_iff.2 (exists_smul_eq _ x y))
    rw [orbit_eq_univ, Set.ncard_univ, Nat.card_eq_fintype_card] at short
    exact (along x w hw).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 short.le) hδ)
  have small (x) : f x ^ 2 ≤ (N * δ) ^ 2 := by
    obtain ⟨y, -, hy⟩ := exists_le_of_sum_le (f := f) (g := fun _ => 0) ⟨x, mem_univ x⟩ (by simp [hf])
    obtain ⟨z, -, hz⟩ := exists_le_of_sum_le (f := fun _ => 0) (g := f) ⟨x, mem_univ x⟩ (by simp [hf])
    exact sq_le_sq' (by linarith [le_of_abs_le (close x z)]) (by linarith [le_of_abs_le (close y x)])
  exact (sum_le_sum fun x _ => small x).trans_eq (by rw [sum_const, card_univ, nsmul_eq_mul]; ring)

/-- A lazy step lowers the squared norm of a function that changes along some edge. -/
theorem edge_sq_le (one_mem : 1 ∈ S) {s : G} (hs : s ∈ S) (x : X) :
    (f (s • x) - f x) ^ 2 ≤ #S ^ 2 * (∑ x, f x ^ 2 - ∑ x, afterStep (unifOn S ⟨1, one_mem⟩) f x ^ 2) := by
  classical
  set μ := unifOn S ⟨1, one_mem⟩
  -- The loss is the total variance of `f (g • x)`. We keep one `x`, and the two steps `g = 1` and `g = s`.
  have loss : (μ.variance fun g => f (g • x)) ≤ ∑ x, f x ^ 2 - ∑ x, afterStep μ f x ^ 2 := by
    rw [← sum_afterStep μ (f · ^ 2), ← sum_sub_distrib]
    exact (single_le_sum (fun x _ => μ.variance_nonneg fun g => f (g • x)) (mem_univ x)).trans_eq
      (sum_congr rfl fun x _ => μ.variance_eq _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left loss (sq_nonneg _))
  obtain rfl | ne := eq_or_ne s 1
  · simpa using mul_nonneg (sq_nonneg (#S : ℝ)) (μ.variance_nonneg _)
  have pair : {s, 1} ⊆ S := insert_subset hs (singleton_subset_iff.2 one_mem)
  have two_le : (2 : ℝ) ≤ #S := by exact_mod_cast card_pair ne ▸ card_le_card pair
  calc (f (s • x) - f x) ^ 2 ≤ 2 * ∑ g ∈ ({s, 1} : Finset G), (f (g • x) - afterStep μ f x) ^ 2 := by
        rw [sum_pair ne, one_smul]; linarith [sq_nonneg (f (s • x) + f x - 2 * afterStep μ f x)]
    _ ≤ #S * ∑ g ∈ S, (f (g • x) - afterStep μ f x) ^ 2 := by gcongr
    _ = #S ^ 2 * μ.variance fun g => f (g • x) := by
        have : (μ.variance fun g => f (g • x)) = (∑ g ∈ S, (f (g • x) - afterStep μ f x) ^ 2) / #S := ex_unifOn ..
        rw [this, sq (#S : ℝ), mul_assoc, mul_div_cancel₀ _ (by linarith)]

variable [IsPretransitive (Subgroup.closure (S : Set G)) X] [Nonempty X] (one_mem : 1 ∈ S)

/-- The spectral gap: each step multiplies the squared norm of a function with sum 0 by at most
`exp (-1 / (|S|² N³))`. -/
theorem sum_sq_afterStep_pow_le (hf : ∑ x, f x = 0) (m : ℕ) :
    ∑ x, afterStep (unifOn S ⟨1, one_mem⟩ ^ m) f x ^ 2 ≤ exp (-m / (#S ^ 2 * N ^ 3)) * ∑ x, f x ^ 2 := by
  have S_pos : 0 < #S := card_pos.2 ⟨1, one_mem⟩
  have pos : 0 < #S ^ 2 * N ^ 3 := by positivity
  induction m generalizing f with
  | zero => simp [afterStep, show (1 : Law G) = .pure 1 from rfl]
  | succ m ih =>
    have gap := sum_sq_le_of_edges (S := S) hf (sqrt_nonneg _) fun s hs x => abs_le_sqrt (edge_sq_le one_mem hs x)
    rw [sq_sqrt ((sq_nonneg _).trans (edge_sq_le one_mem one_mem (Classical.arbitrary X))), ← mul_assoc,
      mul_comm (N ^ 3), ← div_le_iff₀' pos] at gap
    rw [pow_succ', afterStep_mul, Nat.cast_succ, neg_add, add_div, exp_add, mul_assoc]
    refine (ih ((sum_afterStep _ _).trans hf)).trans (mul_le_mul_of_nonneg_left ?_ (exp_nonneg _))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (add_one_le_exp _) (sum_nonneg fun _ _ => sq_nonneg _))
    rw [add_mul, div_mul_eq_mul_div, neg_one_mul, neg_div]
    linarith

/-- After `|S|² N⁴` steps, the total collision probability is at most 2. -/
theorem sum_pr_sq_le_two {m : ℕ} (long : #S ^ 2 * Fintype.card X ^ 4 ≤ m) :
    ∑ x : X, ∑ y, ((unifOn S ⟨1, one_mem⟩ ^ m).pr fun g => g • x = y) ^ 2 ≤ 2 := by
  classical
  have N_pos : 0 < N := Nat.cast_pos.2 Fintype.card_pos
  have S_pos : (0 : ℝ) < #S := Nat.cast_pos.2 (card_pos.2 ⟨1, one_mem⟩)
  have decay : exp (-m / (#S ^ 2 * N ^ 3)) ≤ N⁻¹ := by
    rw [neg_div, exp_neg]
    refine inv_anti₀ N_pos (le_trans (le_add_of_le_of_nonneg ?_ zero_le_one) (add_one_le_exp _))
    rw [le_div_iff₀ (by positivity)]
    linarith [(by exact_mod_cast long : #S ^ 2 * N ^ 4 ≤ m)]
  -- For a function with sum 1, subtracting the mean lowers the squared norm by `1 / N`.
  have centre {p : X → ℝ} (hp : ∑ x, p x = 1) : ∑ x, (p x - N⁻¹) ^ 2 = ∑ x, p x ^ 2 - N⁻¹ := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, hp, sum_const, card_univ, nsmul_eq_mul]
    field_simp; ring
  have column (y : X) : ∑ x, ((unifOn S ⟨1, one_mem⟩ ^ m).pr fun g => g • x = y) ^ 2 ≤ 2 * N⁻¹ := by
    let p (x : X) : ℝ := if x = y then 1 else 0
    have total : ∑ x, p x = 1 := by simp [p]
    have norm : ∑ x, p x ^ 2 = 1 := by simp [p]
    have shift (μ : Law G) (x) : afterStep μ (p · - N⁻¹) x = afterStep μ p x - N⁻¹ := by simp [afterStep, Law.ex_sub]
    have := sum_sq_afterStep_pow_le one_mem (f := (p · - N⁻¹)) (by simp [total]) m
    simp only [shift, centre total, centre ((sum_afterStep (_ : Law G) p).trans total), norm] at this
    simp only [Law.pr_eq]
    change ∑ x, afterStep _ p x ^ 2 ≤ _
    linarith [mul_pos (exp_pos (-m / (#S ^ 2 * N ^ 3))) (inv_pos.2 N_pos)]
  rw [sum_comm]
  exact (sum_le_sum fun y _ => column y).trans_eq (by rw [sum_const, card_univ, nsmul_eq_mul]; field_simp)

end SchreierGraph

/-- **Lemma 8.1**, for any number of steps from `|S|² n^(4t)` on. -/
theorem mixes_pow_of_transitive {n t m : ℕ} {S : Finset (Perm (Fin n))} (one_mem : 1 ∈ S) (ht : t ≤ n)
    (transitive : IsMultiplyPretransitive (Subgroup.closure (S : Set (Perm (Fin n)))) (Fin n) t)
    (long : #S ^ 2 * n ^ (4 * t) ≤ m) : Mixes (unifOn S ⟨1, one_mem⟩ ^ m) t := by
  refine ⟨ht, @sum_pr_sq_le_two _ (Tuple n t) _ _ _ S transitive ⟨Fin.castLEEmb ht⟩ one_mem m (le_trans ?_ long)⟩
  rw [pow_mul', Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.descFactorial_le_pow n t) 4)

theorem few_points_mix : FewPointsMix := fun _ _ _ one_mem ht transitive =>
  mixes_pow_of_transitive one_mem ht transitive le_rfl

/-- Discarding redundant generators leaves at most `log₂ n! < n²` of them. -/
theorem some_walk_mixes_few_points : SomeWalkMixesFewPoints := by
  intro n t S pos ht transitive
  obtain ⟨T, subset, generates, few⟩ := Subgroup.exists_finset_closure_eq S
  have few : #T < n ^ 2 := (Nat.pow_lt_pow_iff_right one_lt_two).1 <|
    calc 2 ^ #T ≤ Nat.card (Perm (Fin n)) := few.trans (Subgroup.card_le_card_group _)
      _ ≤ n ^ n := by simpa [Fintype.card_perm] using Nat.factorial_le_pow n
      _ < 2 ^ n ^ 2 := by rw [sq, pow_mul]; exact Nat.pow_lt_pow_left n.lt_two_pow_self (by omega)
  refine ⟨unifOn (insert 1 T) (insert_nonempty 1 T), ?_, mixes_pow_of_transitive (mem_insert_self 1 T) ht ?_ ?_⟩
  · rw [support_unifOn, coe_insert]
    exact Set.insert_subset_insert subset
  · rwa [coe_insert, Subgroup.closure_insert_one, generates]
  · calc #(insert 1 T) ^ 2 * n ^ (4 * t) ≤ (n ^ 2) ^ 2 * n ^ (4 * t) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ((card_insert_le 1 T).trans few) 2)
      _ = n ^ (4 * t + 4) := by ring

end GroupDiameter
