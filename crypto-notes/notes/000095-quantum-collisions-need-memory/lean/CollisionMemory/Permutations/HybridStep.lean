import CollisionMemory.Permutations.Polynomials
import CollisionMemory.Permutations.Shuffling
import CollisionMemory.Permutations.SubPool

/-!
# One hybrid step (Lemma 9.5)

A new collision can hide among `r` free positions with advantage about `W / (M r)`, if its value is drawn from a constant
fraction of their pool. To show this, we let each position toss a coin, which decides whether it is free or keeps a fixed
value `g j`. The coin and the free value together are one uniform value, so the bound on planted collisions applies. Then we
pass from coins to a fixed number `r`.
-/

noncomputable section
namespace CollisionMemory
open Finset Function Shared.Quantum

/-- All that this section uses about algorithms with `T` queries and space `S`. It holds with `ζ = W / M`. -/
structure Unnoticed (M T S : ℕ) (ζ : ℝ) : Prop where
  effect : ∀ {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [Nonempty Z] {a : (X → Z) → ℝ}, Accepts T S a →
    Fintype.card X ≤ M → Fintype.card Z ≤ M ^ 2 → |plantedEffect a| ≤ 45 / 10000 * (ζ * M)
  one_le_T : 1 ≤ T
  few_queries : 1000000 * (T : ℝ) ^ 2 ≤ ζ * M
  le_one : ζ ≤ 1

variable {M T S : ℕ} {ζ : ℝ}

theorem Unnoticed.nonneg (u : Unnoticed M T S ζ) : 0 ≤ ζ := by
  have : (0 : ℝ) < T := Nat.cast_pos.2 u.one_le_T
  by_contra! negative
  linarith [u.few_queries, mul_le_mul_of_nonneg_right negative.le (Nat.cast_nonneg M : (0 : ℝ) ≤ M), pow_pos this 2]

theorem Unnoticed.large (u : Unnoticed M T S ζ) : 1000000 ≤ M ∧ 100000 * (1 + 2 * T) ^ 2 ≤ M := by
  have : 1000000 * T ^ 2 ≤ M := by exact_mod_cast u.few_queries.trans (mul_le_of_le_one_left (Nat.cast_nonneg M) u.le_one)
  have := u.one_le_T
  have := Nat.le_self_pow two_ne_zero T
  have : (1 + 2 * T) ^ 2 = 1 + 4 * T + 4 * T ^ 2 := by ring
  omega

variable {Coins X V Y : Type} [Fintype X] [DecidableEq X] [Fintype V] [Nonempty V]

/-- The positions other than `i` and `j`. -/
def others (i j : X) : Finset X := {i, j}ᶜ

theorem card_others {i j : X} (ne : i ≠ j) : #(others i j) + 2 = Fintype.card X := by
  rw [← card_pair ne, others, add_comm, card_add_card_compl]

theorem bag_update_two {i j : X} (ne : i ≠ j) (f : X → Y) (y y' : Y) :
    bag (update (update f i y) j y') = y ::ₘ y' ::ₘ (others i j).val.map f := by
  rw [bag_eq_add {i, j}, Multiset.map_congr (g := f) (s := ({i, j}ᶜ : Finset X).val) rfl fun l hl => by
    have : l ≠ i ∧ l ≠ j := by simpa only [mem_compl, mem_insert, mem_singleton, not_or] using mem_val.mp hl
    rw [update_of_ne this.2, update_of_ne this.1]]
  simp [others, ne, -compl_insert]

variable (coins : Law Coins) (a : Coins → Multiset Y → ℝ) (g : Coins → X → Y) (ι : V → Y) (κ : Law Y) (d : ℕ → ℝ)

/-- `d r` is the effect of a collision with a value from `κ`, when `r` other positions are free. It must not matter which ones
these are, on average over the coins. -/
def IsEffectWithFree : Prop := ∀ (Q : Finset X) (r : ℕ), #Q + r + 2 = Fintype.card X →
  coins.ex (fun c => pairEffect κ (withFree ((unif V).map ι) r (a c)) (Q.val.map (g c))) = d r

variable {coins a g ι κ d}

theorem IsEffectWithFree.eq (same : IsEffectWithFree coins a g ι κ d) {i j : X} (ne : i ≠ j) (free : X → Prop)
    [DecidablePred free] : coins.ex (fun c => (unif (X → V)).ex fun v =>
      pairEffect κ (a c) ((others i j).val.map fun l => if free l then ι (v l) else g c l)) = d #((others i j).filter free) := by
  have sizes := card_filter_add_card_filter_not (s := others i j) free
  have := card_others ne
  rw [← same ((others i j).filter fun l => ¬free l) #((others i j).filter free) (by omega)]
  refine Law.ex_congr _ fun c => ?_
  rw [← withFree_pairEffect, withFree_map, ← ex_values_eq_sample, ← unif_fun]
  refine Law.ex_congr _ fun v => congrArg _ ?_
  conv_lhs => rw [← Multiset.filter_add_not free (others i j).val, Multiset.map_add, add_comm]
  rw [Multiset.map_map]
  exact congrArg₂ (· + ·) (Multiset.map_congr rfl fun l hl => ite_eq_right (mem_filter.1 hl).2)
    (Multiset.map_congr rfl fun l hl => ite_eq_left (mem_filter.1 hl).2)

/-- The effect is a polynomial of degree `2T` in the number of free positions. -/
theorem IsEffectWithFree.polynomial (same : IsEffectWithFree coins a g ι κ d) {n : ℕ} (card : Fintype.card X = n + 2)
    (pos : 0 < n) (accepts : ∀ c, Accepts T S fun f : X → Y => a c (bag f)) :
    ∃ q : Polynomial ℝ, q.natDegree ≤ 2 * T ∧ ∀ r ≤ n, q.eval (r : ℝ) = d r := by
  obtain ⟨i, j, ne⟩ := Fintype.exists_pair_of_one_lt_card (α := X) (by omega)
  have size : Fintype.card (others i j) = n := by have := card_others ne; rw [Fintype.card_coe]; omega
  obtain ⟨l₀⟩ : Nonempty (others i j) := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨source, inverse⟩ : ∃ source : X → others i j, ∀ l : others i j, source l = l :=
    ⟨fun l => if h : l ∈ others i j then ⟨l, h⟩ else l₀, fun l => dite_eq_left l.2⟩
  have term (c : Coins) (v : X → V) (y y' : Y) : DegreeIn (fun b : others i j → Bool => b) (2 * T) fun b =>
      a c (y ::ₘ y' ::ₘ (others i j).val.map fun l => if b (source l) then ι (v l) else g c l) := by
    refine ((accepts c).substitute source fun l (b : Bool) =>
      if l = j then y' else if l = i then y else if b then ι (v l) else g c l).degreeIn.congr fun b => ?_
    rw [← bag_update_two ne]
    exact congrArg (fun f => a c (bag f)) (funext fun l => by simp only [update_apply])
  have effect (c : Coins) (v : X → V) := (DegreeIn.ex κ fun y _ => term c v y y).add
    ((DegreeIn.ex κ fun y _ => DegreeIn.ex κ fun y' _ => term c v y y').map (fun x : ℝ => -x) neg_add)
  rw [← size]
  refine exists_polynomial ((DegreeIn.ex coins fun c _ => DegreeIn.ex (unif (X → V)) fun v _ => effect c v).congr fun b => ?_)
  simp only [← sub_eq_add_neg]
  refine (same.eq ne fun l => b (source l)).trans (congrArg d ?_)
  rw [card_filter, card_filter, ← sum_coe_sort]
  simp only [inverse]

variable [DecidableEq V] {C : Finset V} {hC : C.Nonempty}

/-- The bound when each position is free with probability `e / (n + 1)`. -/
theorem IsEffectWithFree.with_coins (same : IsEffectWithFree coins a g ι ((unifOn C hC).map ι) d) (u : Unnoticed M T S ζ)
    {n e : ℕ} (card : Fintype.card X = n + 2) (hX : n + 2 ≤ M) (hV : Fintype.card V ≤ M)
    (accepts : ∀ c, Accepts T S fun f : X → Y => a c (bag f)) (pos : 0 < e) (he : e ≤ n + 1) :
    |(n + 2) * (#C / Fintype.card V) * (e * (binomial n (e / (n + 1 : ℕ))).ex d)| ≤ 90 / 10000 * (ζ * M) := by
  obtain ⟨F, -, heads⟩ := exists_subset_card_eq (s := (univ : Finset (Fin (n + 1)))) (n := e) (by simpa using he)
  have hZ : (F ×ˢ C).Nonempty := (card_pos.1 (heads ▸ pos)).product hC
  let value (c : Coins) (l : X) (w : Fin (n + 1) × V) : Y := if w.1 ∈ F then ι w.2 else g c l
  let A (c : Coins) (z : X → Fin (n + 1) × V) : ℝ := a c (bag fun l => value c l (z l))
  have planted (c : Coins) (l : X) (ψ : Y → ℝ) :
      (unifOn _ hZ).ex (fun w => ψ (value c l w)) = ((unifOn C hC).map ι).ex ψ := by
    rw [Law.ex_map, ex_unifOn, ex_unifOn, sum_product,
      sum_congr rfl (g := fun _ => ∑ v ∈ C, ψ (ι v)) fun x hx => by simp only [value, ite_eq_left hx],
      sum_const, nsmul_eq_mul, card_product, Nat.cast_mul, heads, mul_div_mul_left _ _ (Nat.cast_ne_zero.2 pos.ne')]
  have pair (i j : X) (ne : i ≠ j) : coins.ex (fun c => copyEffect (A c) i j - copyEffect (refresh hZ (A c)) i j) =
      #(F ×ˢ C) / Fintype.card (Fin (n + 1) × V) * (binomial n (e / (n + 1 : ℕ))).ex d := by
    have split (c : Coins) (z w w') : A c (update (update z i w) j w') =
        a c (value c i w ::ₘ value c j w' ::ₘ (others i j).val.map fun l => value c l (z l)) := by
      rw [← bag_update_two ne]
      refine congrArg (fun f => a c (bag f)) (funext fun l => ?_)
      simp only [update_apply]
      split_ifs with hj hi
      exacts [by rw [hj], by rw [hi], rfl]
    have count := (unif (Fin (n + 1))).iid_map_count (others i j) (· ∈ F)
    rw [pr_unif_mem, heads, Fintype.card_fin, show #(others i j) = n by have := card_others ne; omega, ← unif_fun] at count
    simp only [copyEffect_sub_refresh hZ _ ne, Law.ex_const_mul, split]
    rw [← count, Law.ex_map, Law.ex_congr (unif (X → Fin (n + 1))) fun x => (same.eq ne fun l => x l ∈ F).symm,
      Law.ex_comm (unif (X → Fin (n + 1)))]
    refine congrArg _ (Law.ex_congr _ fun c => ?_)
    rw [← ex_unif_equiv (Equiv.arrowProdEquivProdArrow _ _ _).symm, ex_unif_pair]
    refine Law.ex_congr _ fun x => Law.ex_congr _ fun v => ?_
    rw [pairEffect, ← planted c i, ← planted c i]
    simp only [← planted c j]
    refine congrArg₂ (· - ·) (Law.ex_congr_support _ fun w hw => ?_) rfl
    rw [support_unifOn, mem_product] at hw
    rw [show value c j w = value c i w by simp only [value, ite_eq_left hw.1]]
    rfl
  have size : Fintype.card (Fin (n + 1) × V) ≤ M ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_fin, sq]
    exact Nat.mul_le_mul (by omega) hV
  have small : |coins.ex fun c => plantedEffect (A c) - plantedEffect (refresh hZ (A c))| ≤ 90 / 10000 * (ζ * M) := by
    refine coins.abs_ex_le_const fun c => (abs_sub _ _).trans ?_
    have first : Accepts T S (A c) := (accepts c).substitute id (value c)
    linarith [u.effect first (card ▸ hX) size, u.effect (first.refresh hZ) (card ▸ hX) size]
  simp only [plantedEffect_eq_sumPairs, ← sumPairs_sub] at small
  rw [ex_sumPairs, sumPairs_congr pair, sumPairs_const, card, card_product, heads, Fintype.card_prod, Fintype.card_fin] at small
  refine le_of_eq_of_le (congrArg _ ?_) small
  have : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  generalize (binomial n (e / (n + 1 : ℕ))).ex d = mean
  push_cast
  field_simp
  ring

/-- **Lemma 9.5.** -/
theorem IsEffectWithFree.le (same : IsEffectWithFree coins a g ι ((unifOn C hC).map ι) d) (u : Unnoticed M T S ζ)
    {n : ℕ} (card : Fintype.card X = n) (many : M ≤ 2 * n + 1) (hX : n ≤ M) (hV : Fintype.card V ≤ M)
    (accepts : ∀ c, AcceptsBag T S n (a c)) {r : ℕ} (hr : r + 2 ≤ n) :
    #C / Fintype.card V * ((r + 1) * |d r|) ≤ ζ / 50 := by
  have large := u.large
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  obtain ⟨q, degree, values⟩ := same.polynomial card (by omega) fun c => accepts c X card
  have share : (0 : ℝ) < #C / Fintype.card V := div_pos (Nat.cast_pos.2 hC.card_pos) (Nat.cast_pos.2 Fintype.card_pos)
  have ζ0 := u.nonneg
  rw [← le_div_iff₀' share]
  refine (abs_le_of_binomial (η := ζ / 55 / (#C / Fintype.card V)) degree values (by omega) (fun e he => ?_)
    (by omega : r ≤ n)).trans_eq (by ring)
  rcases e.eq_zero_or_pos with rfl | pos
  · rw [Nat.cast_zero, zero_mul, abs_zero]; positivity
  have bound := same.with_coins u card hX hV (fun c => accepts c X card) pos he
  have n0 : (0 : ℝ) < n + 2 := by positivity
  have half : (100 * M : ℝ) ≤ 202 * (n + 2) := by exact_mod_cast (by omega : 100 * M ≤ 202 * (n + 2))
  rw [abs_mul, abs_of_pos (mul_pos n0 share)] at bound
  rw [le_div_iff₀' share]
  refine le_of_mul_le_mul_left ?_ n0
  linarith [mul_le_mul_of_nonneg_left half ζ0, mul_nonneg ζ0 n0.le]

end CollisionMemory
