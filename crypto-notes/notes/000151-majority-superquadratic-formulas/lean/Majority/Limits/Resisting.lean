import Majority.Limits.InnerProduct
import Majority.Background.Xor
import Majority.Background.Restrictions
import Shared.LinearAlgebra.Estimates
import Shared.LinearAlgebra.Logb

/-!
# A function that resists at many rates

Remark 14.2. In an inner product, replace each variable by the parity of a block of about 1/p variables. A restriction
at the rate p does little more than undo the replacement, so this function does not shrink by more than p². We take the
OR of one such function for each power of two in a range of rates. Each term has a switch, the parity of one more large
block, with which we can turn off all terms but one. The paper takes the AND, and needs every term to stay non-constant.
-/

namespace Majority
open Complexity Finset Real

namespace Limits

/-- The term `j` has a switch `(j, none)`, and two blocks for each of its pairs. -/
abbrev Block (T N : ℕ) := Fin T × Option (Fin N × Bool)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {T N : ℕ} {p : ℝ} (owner : ι → Block T N) (pairs : Fin T → Finset (Fin N))

/-- The variables of a block. -/
def block (β : Block T N) : Finset ι := {i | owner i = β}

/-- The term `j`, as a function of the parities `y` of the blocks. -/
def term (j : Fin T) (y : Block T N → Bool) : Bool :=
  y (j, none) && parity (pairs j) fun k => y (j, some (k, false)) && y (j, some (k, true))

/-- The OR of the terms. -/
def resisting : BoolFn ι := fun x => ∃ j, term pairs j fun β => parity (block owner β) x

/-- A block is alive if one of its variables is free. -/
def Alive (B : Finset ι) (ρ : Restriction ι) : Prop := ∃ i ∈ B, ρ i = none

instance (B : Finset ι) (ρ : Restriction ι) : Decidable (Alive B ρ) := inferInstanceAs (Decidable (∃ i ∈ B, ρ i = none))

omit [DecidableEq ι] in
theorem pr_not_alive_le (h0 : 0 ≤ p) (h1 : p ≤ 1) {B : Finset ι} {a : ℝ} (ha : 0 < a) (large : a ≤ p * #B) :
    ((ℛ ι p).pr fun ρ => ¬Alive B ρ) ≤ 1 / a := by
  simp only [Alive, not_exists, not_and]
  have fixed : ((restrictionCell p).pr fun v => ¬v = none) = 1 - p := by simp [Law.pr, ex_restrictionCell h0 h1]
  rw [randomRestriction, Law.pr_pi_forall_mem _ B fun _ v => ¬v = none, prod_const, fixed, one_div]
  exact (one_sub_pow_le_inv h0 h1 #B).trans (inv_anti₀ ha (by linarith))

/-- If the switches are alive, then the restricted function contains the inner product of the living pairs of any
term. -/
theorem card_alive_le {ρ : Restriction ι} (switches : ∀ j, Alive (block owner (j, none)) ρ) (j : Fin T) :
    #{k ∈ pairs j | ∀ s, Alive (block owner (j, some (k, s))) ρ} ≤ 110 * √(Lxor (resisting owner pairs ↾ ρ)) + 8 := by
  set K := {k ∈ pairs j | ∀ s, Alive (block owner (j, some (k, s))) ρ}
  -- A living block can be given either parity.
  have either (β t) : ∃ x, Alive (block owner β) ρ → parity (block owner β) (ρ.fill x) = t := by
    by_contra! h
    obtain ⟨⟨i, hi, unset⟩, first⟩ := h fun _ => false
    have second := (h (flipAt i fun _ => false)).2
    rw [fill_flipAt, ite_eq_left (mem_free.2 unset), parity_flipAt, decide_eq_true hi] at second
    exact (by decide : ∀ a t : Bool, a ≠ t → ¬(a ^^ true) ≠ t) _ _ first second
  choose x sets using either
  let wish (u : Fin N → Bool) : Block T N → Bool := fun | (j', none) => j' = j | (_, some (k, _)) => k ∈ K && u k
  let right : Block T N → Bool := fun | (_, none) => false | (_, some (_, s)) => s
  let τ (β t) := parity (block owner β) (ρ.fill (x β t))
  refine card_le_sqrt_Lxor {i | right (owner i)} (fun u i => x (owner i) (wish u (owner i)) i)
    (parity (pairs j \ K) fun k => τ (j, some (k, false)) false && τ (j, some (k, true)) false) fun u v => ?_
  have blocks (β) : parity (block owner β) (ρ.fill fun i =>
      if i ∈ ({i | right (owner i)} : Finset ι) then x (owner i) (wish v (owner i)) i
      else x (owner i) (wish u (owner i)) i) = τ β (if right β then wish v β else wish u β) := sum_congr rfl fun i hi => by
    obtain rfl := (mem_filter.1 hi).2
    cases h : right (owner i) <;> simp [Restriction.fill, h]
  have switch (j' t) : τ (j', none) t = t := sets _ t (switches j')
  simp only [Majority.restrict, resisting, blocks, term, switch]
  simp only [right, wish, Bool.false_eq_true, ite_false, ite_true, Bool.and_eq_true, decide_eq_true_eq,
    exists_eq_left, Bool.decide_eq_true]
  conv_lhs => rw [← union_sdiff_of_subset (show K ⊆ pairs j from filter_subset _ _), parity_union disjoint_sdiff]
  refine congrArg₂ _ (sum_congr rfl fun k hk => ?_) (sum_congr rfl fun k hk => by simp [(mem_sdiff.1 hk).2])
  simp [τ, sets _ _ ((mem_filter.1 hk).2 _), hk]

/-- At the rate that suits the term `j`, a constant fraction of its pairs stay alive. -/
theorem card_pairs_le (h0 : 0 ≤ p) (h1 : p ≤ 1) (switches : ∀ j, 4 * T ≤ p * #(block owner (j, none))) (j : Fin T)
    (suits : ∀ k s, 4 ≤ p * #(block owner (j, some (k, s)))) :
    #(pairs j) ≤ 440 * √((ℛ ι p).ex fun ρ => Lxor (resisting owner pairs ↾ ρ)) + 32 := by
  have T0 := j.pos
  have pointwise (ρ : Restriction ι) : (#{k ∈ pairs j | ∀ s, Alive (block owner (j, some (k, s))) ρ} : ℝ) ≤
      110 * √(Lxor (resisting owner pairs ↾ ρ)) + 8 + #(pairs j) * if ∃ j, ¬Alive (block owner (j, none)) ρ then 1 else 0 := by
    split_ifs with dead
    · exact le_add_of_nonneg_of_le (by positivity) (by simpa using card_filter_le (pairs j) _)
    · exact (card_alive_le owner pairs (not_exists_not.1 dead) j).trans (by simp)
  have mean := (ℛ ι p).ex_mono pointwise
  rw [Law.ex_card_filter, Law.ex_add, Law.ex_add, Law.ex_const, Law.ex_const_mul, Law.ex_const_mul, ← Law.pr_eq] at mean
  have switched : ((ℛ ι p).pr fun ρ => ∃ j, ¬Alive (block owner (j, none)) ρ) ≤ 1 / 4 :=
    (Law.pr_exists_le_card_mul_const _ fun j => pr_not_alive_le h0 h1 (by positivity) (switches j)).trans_eq
      (by rw [Fintype.card_fin]; field_simp)
  have alive (k) : 1 / 2 ≤ (ℛ ι p).pr fun ρ => ∀ s, Alive (block owner (j, some (k, s))) ρ := by
    have h := Law.pr_exists_le_card_mul_const (ℛ ι p) fun s => pr_not_alive_le h0 h1 four_pos (suits k s)
    simp only [← not_forall, Law.pr_not, Fintype.card_bool, Nat.cast_ofNat] at h
    linarith
  have half := sum_le_sum fun k (_ : k ∈ pairs j) => alive k
  have jensen := le_sqrt_of_sq_le ((ℛ ι p).ex_sq_le fun ρ => √(Lxor (resisting owner pairs ↾ ρ)))
  simp only [sq_sqrt (Nat.cast_nonneg _), sum_const, nsmul_eq_mul] at jensen half
  linarith [mul_le_mul_of_nonneg_left switched (Nat.cast_nonneg #(pairs j))]

/-- Each term has size O(N²). -/
theorem L_resisting_le {b : Fin T → ℕ} (switches : ∀ j, #(block owner (j, none)) = N)
    (sizes : ∀ j k, #(block owner (j, some k)) = b j)
    (few : ∀ j, #(pairs j) * b j ≤ N) : (L (resisting owner pairs) : ℝ) ≤ 36 * N ^ 2 * T := by
  have leaf (β) : (L (parity (block owner β)) : ℝ) ≤ 4 * #(block owner β) ^ 2 * 1 :=
    isMeasure_L.parity_le (g := fun i x => x i) zero_le_one fun i _ => Nat.cast_le_one.2 (L_variable i)
  have one (j) : (L fun x => term pairs j fun β => parity (block owner β) x : ℝ) ≤ 36 * N ^ 2 := by
    have product := isMeasure_L.parity_le (S := pairs j) (k := 8 * b j ^ 2) (by positivity) fun k _ =>
      (isMeasure_L.and_le (parity (block owner (j, some (k, false)))) (parity (block owner (j, some (k, true))))).trans
        ((add_le_add (leaf _) (leaf _)).trans_eq (by rw [sizes, sizes]; ring))
    refine (isMeasure_L.and_le _ _).trans ((add_le_add (leaf _) product).trans ?_)
    have h : (#(pairs j) * b j : ℝ) ^ 2 ≤ N ^ 2 := by exact_mod_cast Nat.pow_le_pow_left (few j) 2
    rw [switches]
    linarith
  have some (J : Finset (Fin T)) :
      (L fun x => ∃ j ∈ J, term pairs j fun β => parity (block owner β) x : ℝ) ≤ 36 * N ^ 2 * #J := by
    induction J using Finset.induction_on with
    | empty => simpa using (isMeasure_L (ι := ι)).const false
    | insert j J hj ih =>
      simp only [exists_mem_insert, Bool.decide_or, Bool.decide_eq_true, card_insert_of_notMem hj, Nat.cast_succ]
      exact (isMeasure_L.or_le _ _).trans (by linarith [one j])
  unfold resisting
  simpa using some univ

/-- There are disjoint blocks of any sizes. -/
theorem exists_owner (size : Block T N → ℕ) : ∃ (n : ℕ) (owner : Fin n → Block T N), ∀ β, #(block owner β) = size β := by
  let e := (Fintype.equivFin (Σ β, Fin (size β))).symm
  refine ⟨_, fun i => (e i).1, fun β => ?_⟩
  rw [block, card_filter, e.sum_comp fun i => if i.1 = β then 1 else 0, Fintype.sum_sigma, sum_eq_single β]
  all_goals simp +contextual

end Limits

open Limits in
/-- **Remark 14.2.** The term `j` has blocks of size about 4 · 2^j / p₁. -/
theorem some_function_resists : SomeFunctionResists := by
  refine ⟨1 / 10 ^ 10, by norm_num, fun p₀ p₁ A h0 h01 h1 => ?_⟩
  have p1 := h0.trans_le h01
  have length : 0 ≤ logb 2 (p₁ / p₀) := logb_nonneg one_lt_two ((one_le_div h0).2 h01)
  obtain ⟨T, enough, few⟩ : ∃ T : ℕ, logb 2 (p₁ / p₀) + 1 < T ∧ T ≤ 2 * (1 + logb 2 (p₁ / p₀)) :=
    ⟨⌊logb 2 (p₁ / p₀)⌋₊ + 2, by push_cast; linarith [Nat.lt_floor_add_one (logb 2 (p₁ / p₀))],
      by push_cast; linarith [Nat.floor_le length]⟩
  obtain ⟨N, large⟩ := exists_nat_ge ((4 * T + 10 ^ 10 + |A|) / p₀)
  let b (j : Fin T) := ⌈4 / p₁⌉₊ * 2 ^ j.1
  obtain ⟨n, owner, sizes⟩ := exists_owner (T := T) (N := N) fun β => β.2.elim N fun _ => b β.1
  choose pairs _ count using fun j =>
    exists_subset_card_eq (s := (univ : Finset (Fin N))) (n := N / b j) (by simpa using Nat.div_le_self _ _)
  refine ⟨n, resisting owner pairs, fun p lower upper => ?_⟩
  have p0 := h0.trans_le lower
  replace large := ((div_le_iff₀' h0).1 large).trans (mul_le_mul_of_nonneg_right lower N.cast_nonneg)
  -- Find the term that suits the rate p.
  obtain ⟨j, suits, tight⟩ : ∃ j, 4 ≤ p * b j ∧ p * b j ≤ 10 := by
    obtain ⟨j, below, above⟩ := exists_nat_pow_near ((one_le_div p0).2 upper) (one_lt_two (α := ℝ))
    have range := logb_le_logb_of_le one_lt_two (by positivity) (below.trans (div_le_div_of_nonneg_left p1.le h0 lower))
    rw [logb_two_two_pow] at range
    rw [le_div_iff₀ p0] at below
    rw [div_lt_iff₀ p0] at above
    have four := (div_le_iff₀ p1).1 (Nat.le_ceil (4 / p₁))
    have five := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity : 0 ≤ 4 / p₁)).le p1.le
    rw [add_mul, div_mul_cancel₀ _ p1.ne'] at five
    refine ⟨⟨j + 1, by exact_mod_cast (by linarith : (j + 1 : ℝ) < T)⟩, ?_, ?_⟩ <;>
      simp only [b, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    · linarith [mul_le_mul_of_nonneg_left above.le (Nat.cast_nonneg ⌈4 / p₁⌉₊)]
    · rw [pow_succ]; linarith [mul_le_mul_of_nonneg_left below (Nat.cast_nonneg ⌈4 / p₁⌉₊)]
  have T0 := T.cast_nonneg (α := ℝ)
  have survive := card_pairs_le owner pairs p0.le (upper.trans h1)
    (fun j => by rw [sizes]; exact le_trans (by linarith [abs_nonneg A]) large) j fun k s => by rw [sizes]; exact suits
  have many : p * N ≤ 10 * (#(pairs j) + 1) := by
    have h : (N : ℝ) ≤ b j * (#(pairs j) + 1) := by
      rw [count]; exact_mod_cast (Nat.lt_mul_div_succ N (Nat.pos_of_ne_zero fun e => by norm_num [e] at suits)).le
    linarith [mul_le_mul_of_nonneg_left h p0.le, mul_le_mul_of_nonneg_right tight (by positivity : (0 : ℝ) ≤ #(pairs j) + 1)]
  have restricted := (le_sqrt' (x := p * N / 5000) (by linarith [abs_nonneg A])).1
    (by linarith [abs_nonneg A] : _ ≤ √((ℛ (Fin n) p).ex fun ρ => Lxor (resisting owner pairs ↾ ρ)))
  have size := L_resisting_le owner pairs (b := b) (fun _ => sizes _) (fun _ _ => sizes _)
    fun j => count j ▸ Nat.div_mul_le_self _ _
  calc _ ≤ 1 / 10 ^ 10 / (1 + logb 2 (p₁ / p₀)) * p ^ 2 * (36 * N ^ 2 * (2 * (1 + logb 2 (p₁ / p₀)))) + A := by
        gcongr; exact size.trans (by gcongr)
    _ = 72 / 10 ^ 10 * (p * N) ^ 2 + A := by field_simp; ring
    _ < _ := by nlinarith [abs_nonneg A, le_abs_self A]

end Majority
