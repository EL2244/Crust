import RandomFrege.Stacks.Uniform
import RandomFrege.Subsets
import Shared.Probability.Fourier.Degree
/-!
# Pushing given bits, in Fourier terms

Every move, run forward or backward, pushes given bits on a set `S` of stacks. This file bounds the chance that such a
push changes a Boolean function by its Fourier weights. The point is that the terms which involve at most `q` stacks of
`S` grow by a factor of only `(|S| + 1) ^ q` when the top bits of `S` are fixed, and not `2 ^ |S|`.
-/
noncomputable section
namespace RandomFrege
open Finset Cube

/-- Fixing the bits `T` multiplies the weight of a part of the Fourier expansion by at most the number of its traces on
`T`. -/
theorem ex_part_fixed_sq_le {ι : Type} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → ℝ) (𝒜 : Finset (Finset ι))
    (T : Finset ι) (a : ι → Bool) :
    ((unif (ι → Bool)).ex fun y => part 𝒜 f (T.piecewise a y) ^ 2) ≤ #(𝒜.image (· ∩ T)) * ∑ A ∈ 𝒜, coeff f A ^ 2 := by
  have byTrace (φ : Finset ι → ℝ) : ∑ B ∈ 𝒜.image (· ∩ T), ∑ A ∈ 𝒜 with A ∩ T = B, φ A = ∑ A ∈ 𝒜, φ A :=
    sum_fiberwise_of_maps_to (fun A hA => mem_image_of_mem _ hA) φ
  have expand (y : ι → Bool) :
      part 𝒜 f (T.piecewise a y) = ∑ B ∈ 𝒜.image (· ∩ T), chi B a * chi B y * part {A ∈ 𝒜 | A ∩ T = B} f y := by
    simp only [part, mul_sum]
    rw [← byTrace]
    refine sum_congr rfl fun B _ => sum_congr rfl fun A hA => ?_
    rw [← (mem_filter.1 hA).2, ← chi_inter_mul_chi_sdiff A T, ← chi_inter_mul_chi_sdiff A T y,
      chi_congr (y := a) fun i hi => piecewise_eq_of_mem _ _ _ (mem_inter.1 hi).2,
      chi_congr (S := A \ T) (y := y) fun i hi => piecewise_eq_of_notMem _ _ _ (mem_sdiff.1 hi).2]
    linear_combination -(coeff f A * chi (A ∩ T) a * chi (A \ T) y) * chi_mul_self (A ∩ T) y
  simp only [expand]
  refine (Law.ex_mono _ fun y => sq_sum_le_card_mul_sum_sq).trans_eq ?_
  simp only [mul_pow, chi_sq, one_mul, Law.ex_const_mul, Law.ex_sum, ex_part_sq, byTrace]

variable {V : Type} [DecidableEq V] {h : ℕ}

/-- Where each visible bit was before a push on `S`. The top is matched with the bit that goes out of sight. -/
def beforePush (S : Finset V) (p : V × Fin (h + 1)) : V × Fin (h + 1) := (p.1, if p.1 ∈ S then p.2 - 1 else p.2)

theorem beforePush_injective (S : Finset V) : Function.Injective (beforePush (h := h) S) := by
  rintro ⟨v, i⟩ ⟨_, j⟩ same
  obtain ⟨rfl, same⟩ := Prod.mk.inj same
  by_cases hv : v ∈ S <;> simpa [hv] using same

/-- On the visible bits, a push is a permutation followed by fixing the top bits of `S`. -/
def pushBits (S : Finset V) (a : V → Bool) (y : V × Fin (h + 1) → Bool) : V × Fin (h + 1) → Bool :=
  (S ×ˢ {0}).piecewise (fun p => a p.1) fun p => y (beforePush S p)

theorem topBits_push (S : Finset V) (a : V → Bool) (x : Point V) :
    topBits (h + 1) (push S a x) = pushBits S a (topBits (h + 1) x) := by
  funext ⟨v, j, _⟩
  by_cases hv : v ∈ S <;> cases j <;>
    simp [-product_singleton, topBits, push, pushBits, beforePush, piecewise, Fin.coe_sub_one, hv]

variable [Fintype V]

/-- A push changes a part of the Fourier expansion by little, if its terms have few traces on the top bits of `S`. -/
theorem ex_part_push_le (f : (V × Fin (h + 1) → Bool) → ℝ) (S : Finset V) (a : V → Bool)
    {𝒜 traces : Finset (Finset (V × Fin (h + 1)))}
    (mem : ∀ A ∈ 𝒜, A ∩ S ×ˢ {0} ∈ traces) {N : ℕ} (few : #traces ≤ N) (pos : 1 ≤ N) :
    ((unif _).ex fun y => (part 𝒜 f (pushBits S a y) - part 𝒜 f y) ^ 2) ≤ 4 * N * ∑ A ∈ 𝒜, coeff f A ^ 2 := by
  have weight : 0 ≤ ∑ A ∈ 𝒜, coeff f A ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have permute := law_bijective (e := fun (y : V × Fin (h + 1) → Bool) p => y (beforePush S p))
    (Finite.injective_iff_bijective.1 (beforePush_injective S)).comp_right
  have pushed : ((unif _).ex fun y => part 𝒜 f (pushBits S a y) ^ 2) ≤ N * ∑ A ∈ 𝒜, coeff f A ^ 2 :=
    ((ex_unif_comp permute _).trans_le (ex_part_fixed_sq_le f 𝒜 (S ×ˢ {0}) fun p => a p.1)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((card_le_card (image_subset_iff.2 mem)).trans few)) weight)
  calc _ ≤ (unif _).ex fun y => 2 * part 𝒜 f (pushBits S a y) ^ 2 + 2 * part 𝒜 f y ^ 2 :=
        Law.ex_mono _ fun y => by linarith [sq_nonneg (part 𝒜 f (pushBits S a y) + part 𝒜 f y)]
    _ ≤ _ := by
      rw [Law.ex_add, Law.ex_const_mul, Law.ex_const_mul, ex_part_sq]
      linarith [le_mul_of_one_le_left weight (Nat.one_le_cast.2 pos)]

/-- How much a Fourier term on the stacks `U` is exposed to a move on the stacks `S`. -/
def exposure (q : ℕ) (S U : Finset V) : ℝ := (#S + 1) ^ q / 2 ^ #S * #(S ∩ U) + if q < #(S ∩ U) then 1 else 0

/-- The Fourier weight of `f`, with the values 0 and 1, on the set `A`. -/
def weight {ι : Type} [Fintype ι] (f : (ι → Bool) → Bool) (A : Finset ι) : ℝ := coeff (fun y => if f y then 1 else 0) A ^ 2

/-- The chance that given bits are on top of `S`, and that they make a difference to `f`. -/
theorem Pr_push_changes_le (f : (V × Fin (h + 1) → Bool) → Bool) (q : ℕ) (S : Finset V) (a : V → Bool) :
    Pr (fun x => f (topBits _ (push S a x)) ≠ f (topBits _ x)) / 2 ^ #S ≤
      ∑ A, 8 * weight f A * exposure q S (A.image Prod.fst) := by
  let φ (y) : ℝ := if f y then 1 else 0
  let light : Finset (Finset (V × Fin (h + 1))) := {A | 0 < #(S ∩ A.image Prod.fst) ∧ #(S ∩ A.image Prod.fst) ≤ q}
  let heavy : Finset (Finset (V × Fin (h + 1))) := {A | q < #(S ∩ A.image Prod.fst)}
  let change (𝒜 y) := part 𝒜 φ (pushBits S a y) - part 𝒜 φ y
  -- The terms that involve no stack of `S` do not change.
  have split (y) : φ (pushBits S a y) - φ y = change light y + change heavy y := by
    rw [← sum_coeff_mul_chi φ, ← sum_coeff_mul_chi φ y]
    simp only [change, part, light, heavy, ← sum_sub_distrib]
    simp only [sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun A _ => ?_
    split_ifs
    · omega
    · rw [add_zero]
    · rw [zero_add]
    have none : S ∩ A.image Prod.fst = ∅ := card_eq_zero.1 (by omega)
    rw [chi_congr (y := y) fun p hp => ?_, sub_self, add_zero]
    have : p.1 ∉ S := fun hS => notMem_empty _ (none ▸ mem_inter.2 ⟨hS, mem_image_of_mem _ hp⟩)
    simp [-product_singleton, pushBits, piecewise, beforePush, this]
  have lightPart := ex_part_push_le φ S a (𝒜 := light) (traces := subsetsUpTo q (S ×ˢ {0})) (N := (#S + 1) ^ q)
    (fun A hA => mem_subsetsUpTo.2 ⟨inter_subset_right, le_trans (card_le_card_of_injOn Prod.fst
      (fun p hp => mem_inter.2 ⟨(mem_product.1 (mem_inter.1 hp).2).1, mem_image_of_mem _ (mem_inter.1 hp).1⟩)
      fun p hp p' hp' same => Prod.ext same (by simp_all [-product_singleton])) (mem_filter.1 hA).2.2⟩)
    ((card_subsetsUpTo_le ..).trans (by simp)) (Nat.one_le_pow _ _ (Nat.succ_pos _))
  have heavyPart := ex_part_push_le φ S a (𝒜 := heavy) (traces := (S ×ˢ {0}).powerset) (N := 2 ^ #S)
    (fun A _ => mem_powerset.2 inter_subset_right) (by simp) Nat.one_le_two_pow
  have pos : (0 : ℝ) < 2 ^ #S := pow_pos two_pos _
  simp only [topBits_push]
  rw [Pr_topBits _ fun y => f (pushBits S a y) ≠ f y, div_le_iff₀ pos]
  calc _ ≤ (unif _).ex fun y => 2 * change light y ^ 2 + 2 * change heavy y ^ 2 :=
        Law.pr_le_ex _ (fun y => by linarith [sq_nonneg (change light y), sq_nonneg (change heavy y)]) fun y ne => by
          have : (φ (pushBits S a y) - φ y) ^ 2 = 1 := by revert ne; simp only [φ]; cases f y <;> simp +contextual
          rw [split] at this
          linarith [sq_nonneg (change light y - change heavy y)]
    _ ≤ 8 * (#S + 1) ^ q * ∑ A ∈ light, coeff φ A ^ 2 + 8 * 2 ^ #S * ∑ A ∈ heavy, coeff φ A ^ 2 := by
        rw [Law.ex_add, Law.ex_const_mul, Law.ex_const_mul]
        push_cast at lightPart heavyPart
        linarith
    _ ≤ _ := by
        simp only [light, heavy, sum_filter, mul_sum, sum_mul, ← sum_add_distrib]
        refine sum_le_sum fun A _ => ?_
        rw [exposure, show weight f A = coeff φ A ^ 2 from rfl, mul_assoc (8 * coeff φ A ^ 2), add_mul,
          mul_right_comm (_ / _), div_mul_cancel₀ _ pos.ne']
        generalize #(S ∩ A.image Prod.fst) = n, #S = s
        have base : 0 ≤ coeff φ A ^ 2 * (s + 1) ^ q := by positivity
        have := mul_nonneg base n.cast_nonneg
        split_ifs with isLight
        · omega
        · linarith [le_mul_of_one_le_right base (Nat.one_le_cast.2 isLight.1)]
        all_goals linarith

end RandomFrege
