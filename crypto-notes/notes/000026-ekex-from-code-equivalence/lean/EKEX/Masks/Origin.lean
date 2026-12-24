import EKEX.Masks.Walk.Telescoping
import EKEX.Masks.Walk.Mixing
import EKEX.Masks.Walk.Sampling
import EKEX.Masks.Unmarking
import EKEX.Masks.Resampling
import EKEX.Masks.Layers

/-! # Alice's mask hides where her code came from

First we let the shuffle move the marked coordinates too. Then we follow a random walk from the code to an independent one. To
test whether two coordinates correspond, start from slightly longer codes and reduce each at its coordinate: a mismatch puts the
second code one step further along the walk. -/

noncomputable section
namespace EKEX.Masks
open Geometry
variable {p : ℕ} [Modulus p] {I : Type} [Coordinates I] {O : Observers} {T ρ q ε : ℝ} {h t k : ℕ} {r : Code p I → Code p I → ℝ}

/-- `r` does not depend on the order of the coordinates of either code. -/
def Orderless (r : Code p I → Code p I → ℝ) : Prop :=
  ∀ (π π' : Equiv.Perm I) (U V : Code p I), r (U.restrict π) (V.restrict π') = r U V

/-- The distinguisher that reduces both codes, walks fewer than `t` steps from the second, and applies `r`. -/
def walking (r : Code p I → Code p I → ℝ) (t : ℕ) : Pointed p (Fin 2 ⊕ I) → Pointed p (Fin 2 ⊕ I) → ℝ :=
  placing {.inl 1} (.inl 0) fun Y Y' => (∑ i ∈ Finset.range t, walk^[i] (r (reduced Y)) (reduced Y')) / t

/-- The gap of this test is the mean difference that a mismatch makes along the walk. -/
theorem gap_walking (orderless : Orderless r) (o : I) (Y : Code p (Fin 2 ⊕ I)) :
    gap (walking r t) (.inl 0) (.inr o) Y = drop (r (reduced Y)) t (reduced Y) (misreduced o Y) / t := by
  have old {π : Equiv.Perm (Fin 2 ⊕ I)} (mem : π ∈ (shuffle {.inl 0, .inl 1}).support) :=
    exists_sumCongr (A := ∅) (π := π) fun i hi => fixes_of_mem mem i (by
      rcases i with i | i
      · fin_cases i <;> simp
      · simp at hi)
  have value (x y : Pointed p (Fin 2 ⊕ I)) : walking r t x y = (∑ i ∈ Finset.range t, walk^[i]
      (r (reduced (x.code.restrict (Equiv.swap (.inl 0) x.point)))) (reduced (y.code.restrict (Equiv.swap (.inl 0) y.point)))) / t := by
    simp only [walking, placing, placed, Law.ex_map]
    refine (Law.ex_congr_support _ fun π mem => (Law.ex_congr_support _ fun π' mem' => ?_).trans (Law.ex_const (shuffle _) _)).trans
      (Law.ex_const (shuffle _) _)
    obtain ⟨σ, -, rfl⟩ := old mem
    obtain ⟨σ', -, rfl⟩ := old mem'
    simp only [← restrict_mul, reduced, minor_restrict]
    exact congrArg (· / (t : ℝ)) (Finset.sum_congr rfl fun i _ =>
      (walk_smul (.ofPerm σ') _ i _).trans (congrFun (congrArg walk^[i] (funext (orderless σ σ' _))) _))
  have same : Y.restrict ⇑(Equiv.swap (.inl 0) (.inl 0) : Equiv.Perm (Fin 2 ⊕ I)) = Y := by
    rw [Equiv.swap_self]; exact restrict_one Y
  rw [gap, value, value, same, drop, Finset.sum_sub_distrib, sub_div, misreduced]

theorem distinguisher_walking [NeZero t] (bias : O.Bias (fun x : Code p I × Code p I => r x.1 x.2) T)
    (short : 2 + Fintype.card I ≤ 2 ^ 14) (few : t ≤ 2 ^ 14) : O.Distinguisher (T + overhead + overhead) {.inl 1} (walking r t) := by
  refine distinguisher_placing ?_ (by simpa) (by simp)
  simpa only [Law.ex_bind, Law.ex_map, ex_walked, ex_unif, Finset.sum_range, Fintype.card_fin, fun i : Fin t => min_eq_right i.2.le]
    using bias_after bias (cheap_walking (by omega) few)

/-- An observer who ignores the order of the coordinates cannot tell a code from an independent one. -/
theorem same_like_independent (bias : O.Bias (fun x : Code p I × Code p I => r x.1 x.2) T) (orderless : Orderless r)
    (range : ∀ U V U' V', r U V - r U' V' ≤ 2 * ρ)
    (sizes : 100 ≤ h ∧ 2 * h ≤ Fintype.card I ∧ 2 + Fintype.card I ≤ 2 ^ 14 ∧ Fintype.card I ≤ h + 7 * k ∧ k ≤ 2000)
    (layers : Layers (O.Weak p (T + overhead + overhead) (2 + Fintype.card I) (h + 1) 1) 1 q ε) :
    |(randomCode p I h).ex fun U => r U U - (randomCode p I h).ex (r U)| ≤ (11.4 * q + 8 / 10 ^ 7) * ρ + (8 * k + 256) * ε := by
  obtain ⟨large, even, short, long, few⟩ := sizes
  obtain ⟨o⟩ : Nonempty I := Fintype.card_pos_iff.1 (by omega)
  have c0 : 0 ≤ 2 * ρ := by linarith [range ⊥ ⊥ ⊥ ⊥]
  -- scale the bias to [0, 1]
  obtain ⟨a, s, bounded, rfl⟩ : ∃ (a : ℝ) (s : Code p I → Code p I → ℝ), (∀ U, InUnit (s U)) ∧ r = fun U V => a + 2 * ρ * s U V := by
    obtain ⟨x, least⟩ := Finite.exists_min fun x : Code p I × Code p I => r x.1 x.2
    refine ⟨r x.1 x.2, fun U V => (r U V - r x.1 x.2) / (2 * ρ),
      fun U V => ⟨div_nonneg (sub_nonneg.2 (least (U, V))) c0, div_le_one_of_le₀ (range _ _ _ _) c0⟩, funext₂ fun U V => ?_⟩
    rcases c0.eq_or_lt with zero | pos
    · rw [← zero, zero_mul]; linarith [least (U, V), range U V x.1 x.2]
    · rw [mul_div_cancel₀ _ pos.ne', add_sub_cancel]
  obtain ⟨steps, atMost, mixes⟩ := walk_mixes (p := p) even (by omega) long (by omega)
  have each : ∀ t ∈ steps.support, 2 * ρ * |(randomCode p I h).ex fun U => s U U - walk^[8 * k + t] (s U) U| ≤
      2 * ρ * (5.7 * q + 3.7 / 10 ^ 7) + (8 * k + 256) * ε := fun t m => by
    have le := atMost t m
    have : NeZero (8 * k + t) := ⟨by omega⟩
    refine (walk_unnoticed (o := o) (q := q) (ε := ε) even large bounded c0 (by omega) (by omega) ?_).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 8 * k + t ≤ 8 * k + 256)) (layers.nonneg zero_le_one).2))
    convert layers.mostlySmall fun _ _ weak => weak _ _ _ (.inl 0) (.inr o) (by simp) (by simp)
      (distinguisher_walking (r := fun U V => a + 2 * ρ * s U V) (t := 8 * k + t) bias short (by omega)) (by simp) (by simp) (by simp) using 2 with Y
    rw [gap_walking orderless]
    simp only [drop, walk_affine, add_sub_add_left_eq_sub, ← mul_sub, ← Finset.mul_sum]
    ring
  have walked := Law.ex_le_const_support _ each
  rw [Law.ex_const_mul] at walked
  replace walked := (mul_le_mul_of_nonneg_left (Law.abs_ex_le _ _) c0).trans walked
  have mixed := mul_le_mul_of_nonneg_left ((Law.abs_ex_le _ _).trans (Law.ex_le_const_support (randomCode p I h) fun U m =>
    mixes U (s U) ((mem_support_randomCode even).1 m) (bounded U))) c0
  rw [Law.ex_comm] at walked
  simp only [Law.ex_sub, Law.ex_add, Law.ex_const, Law.ex_const_mul, add_sub_add_left_eq_sub] at walked mixed ⊢
  rw [← mul_sub, abs_mul, abs_of_nonneg c0]
  linarith only [walked, mixed, c0, mul_le_mul_of_nonneg_left (abs_sub_le ((randomCode p I h).ex fun U => s U U)
    ((randomCode p I h).ex fun U => steps.ex fun t => walk^[8 * k + t] (s U) U)
    ((randomCode p I h).ex fun U => (randomCode p I h).ex (s U))) c0]

/-- **Alice's mask**, from distinguishers with fewer than `m` marked coordinates and one for the walk. -/
theorem hidesOrigin {N m : ℕ} {τ δ : ℕ → ℝ} (sizes : 100 ≤ h ∧ 2 * h ≤ N ∧ 2 + N ≤ 2 ^ 14 ∧ N ≤ h + 7 * k ∧ k ≤ 2000)
    (hard : ∀ i < m, O.Unmatchable p (T + overhead) N h i 0 (τ i) (δ i))
    (layers : Layers (O.Weak p (T + overhead + overhead + overhead) (2 + N) (h + 1) 1) 1 q ε) :
    O.HidesOrigin p T (∑ i ∈ Finset.range m, τ i + (11.4 * q + 8 / 10 ^ 7)) (∑ i ∈ Finset.range m, δ i + (8 * k + 256) * ε) N h m := by
  rintro I _ A rfl rfl φ ρ bias range
  let noPairs : Fin 0 × Bool ↪ I := ⟨fun k => k.1.elim0, fun k => k.1.elim0⟩
  have whole (U : Code p I) : keptBy noPairs U = U := Submodule.ext fun _ => by simp [mem_keptBy]
  have test : PairTest O T ρ noPairs fun U V : Code p I => φ (U, V) :=
    ⟨bias, fun _ _ _ _ => range _ _, by simp only [whole]; rintro _ _ _ _ rfl rfl; rfl⟩
  have unmarked := unmark_all (A := ∅) (h := h) (τ := τ) (ε := δ) (by omega) test (fun k => k.1.elim0) A (by simp) (by simpa using hard)
  have walked := same_like_independent (ρ := ρ)
    (r := fun U V : Code p I => (shuffle (∅ : Finset I)).ex fun π => (shuffle (∅ : Finset I)).ex fun π' => φ (U.restrict π, V.restrict π'))
    (bias_after bias (cheap_shuffling (by omega))) (fun σ σ' U V => by
      simp only [restrict_mul]
      exact (Law.ex_congr _ fun π => ex_shuffle_left (by simp) fun π' => φ (_, V.restrict π')).trans
        (ex_shuffle_left (by simp) fun π => (shuffle (∅ : Finset I)).ex fun π' => φ (U.restrict π, V.restrict π')))
    (fun _ _ _ _ => ex_sub_ex_le fun _ _ => ex_sub_ex_le fun _ _ => range _ _) sizes layers
  have same : ((randomCode p I h).ex fun U => (shuffle (∅ : Finset I)).ex fun π => (shuffle (∅ : Finset I)).ex fun π' =>
      φ (U.restrict π, U.restrict π')) = onCopies h ∅ fun U V : Code p I => φ (U, V) := by
    rw [Law.ex_comm]
    refine (Law.ex_congr _ fun π => ?_).trans (Law.ex_const (shuffle ∅) _)
    rw [Law.ex_comm, ← ex_shuffle_left (σ := π) (by simp)]
    simp only [← restrict_mul]
    exact Law.ex_congr _ fun π' => ex_randomCode_restrict π fun U => φ (U, U.restrict π')
  have independent : ((randomCode p I h).ex fun U => (randomCode p I h).ex fun V => (shuffle (∅ : Finset I)).ex fun π =>
      (shuffle (∅ : Finset I)).ex fun π' => φ (U.restrict π, V.restrict π')) = ((randomCode p I h).prod (randomCode p I h)).ex φ := by
    have forget (g : Code p I → ℝ) :
        ((randomCode p I h).ex fun U => (shuffle (∅ : Finset I)).ex fun π => g (U.restrict π)) = (randomCode p I h).ex g := by
      rw [Law.ex_comm]; simp only [ex_randomCode_restrict, Law.ex_const]
    refine Eq.trans (Law.ex_congr _ fun U => ?_) (forget fun U => (randomCode p I h).ex fun V => φ (U, V))
    rw [Law.ex_comm]
    exact Law.ex_congr _ fun π => forget fun V => φ (U.restrict π, V)
  rw [Law.ex_sub, same, independent] at walked
  rw [Finset.union_empty, onCopies, Law.ex_comm] at unmarked
  exact (abs_sub_le _ _ _).trans ((add_le_add unmarked walked).trans_eq (by ring))

end EKEX.Masks
