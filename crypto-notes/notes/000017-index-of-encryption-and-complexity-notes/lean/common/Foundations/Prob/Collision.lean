import Foundations.Prob.Hash
import Foundations.Prob.MatrixRank

/-! Events under laws of small collision probability, hashing a point that lies in a large fiber, and
extracting from a set of uniform coordinates. -/

noncomputable section

namespace Pke

open Finset

/-- If a law has small collision probability, any event that is likely under it must be large. -/
theorem Law.pr_sq_le_collision {α : Type} [Fintype α] [Nonempty α] (μ : Law α) (E : α → Prop) :
    μ.pr E ^ 2 ≤ Fintype.card α * μ.collision * (unif α).pr E := by
  classical
  have e : μ.pr E = ∑ a with E a, μ.pr (· = a) := by
    simp only [μ.pr_eq E, μ.ex_eq_sum, sum_filter, mul_ite, mul_one, mul_zero]
  rw [e, pr_unif, mul_right_comm, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), collision_eq_sum]
  exact sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _) (Nat.cast_nonneg _))

instance {X Y : Type} (f : X → Y) (x : X) : Nonempty {x' // f x' = f x} := ⟨x, rfl⟩

/-- Resampling a uniform point uniformly within its fiber gives a uniform point. -/
theorem unif_bind_fiber {X Y : Type} [Finite X] [Nonempty X] (f : X → Y) :
    ((unif X).bind fun x => law fun w : {x' // f x' = f x} => w.1) = unif X := by
  classical
  have := Fintype.ofFinite X
  refine Law.ext_pr fun a => ?_
  have point (x : X) : ((unif {x' // f x' = f x}).pr fun w => w.1 = a) =
      1 / #{x' | f x' = f a} * if f x = f a then 1 else 0 := by
    split_ifs with h
    · simpa [Subtype.ext_iff, Fintype.card_subtype, h] using pr_unif_eq (⟨a, h.symm⟩ : {x' // f x' = f x})
    · have (w : {x' // f x' = f x}) : w.1 ≠ a := fun e => h (e ▸ w.2.symm)
      simp [Law.pr_eq, this]
  have : (#{x' | f x' = f a} : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (card_ne_zero.2 ⟨a, by simp⟩)
  simp only [Law.pr_bind, pr_law, point, Law.ex_const_mul, ← Law.pr_eq]
  rw [pr_unif_eq, pr_unif]
  field_simp

/-- Replace a universal hash of `x`, given alongside `f x`, by a uniform string. Restricted to the points
whose fiber is not much smaller than the range of the hash, an event of probability `γ` retains
probability `γ ^ 2 / (1 + K)`. -/
theorem pr_sq_le_of_universal {X Y Z A : Type} [Fintype X] [Nonempty X] [DecidableEq Y] [Finite Z] [Nonempty Z]
    [Fintype A] [Nonempty A] (f : X → Y) {H : Z → X → A}
    (hH : ∀ x x', x ≠ x' → ((unif Z).pr fun z => H z x = H z x') ≤ 1 / Fintype.card A) (K : ℕ)
    (T : Y → Z → A → Prop) :
    ((unif (Z × X)).pr fun p => Fintype.card A ≤ #{x | f x = f p.2} * K ∧ T (f p.2) p.1 (H p.1 p.2)) ^ 2 ≤
      (1 + K) * (unif ((Z × A) × X)).pr fun p => T (f p.2) p.1.1 p.1.2 := by
  have := Fintype.ofFinite Z
  let γ (x : X) : ℝ := (unif (Z × {x' // f x' = f x})).pr fun p =>
    Fintype.card A ≤ #{x' | f x' = f x} * K ∧ T (f x) p.1 (H p.1 p.2)
  have fiber (x : X) : γ x ^ 2 ≤ (1 + K) * (unif (Z × A)).pr fun p => T (f x) p.1 p.2 := by
    by_cases large : Fintype.card A ≤ #{x' | f x' = f x} * K
    swap
    · simpa [γ, large, Law.pr] using mul_nonneg (by positivity) (Law.pr_nonneg _ _)
    simp only [γ, large, true_and]
    refine ((law fun p : Z × {x' // f x' = f x} => (p.1, H p.1 p.2)).pr_sq_le_collision fun p => T (f x) p.1 p.2).trans
      (mul_le_mul_of_nonneg_right ?_ (Law.pr_nonneg _ _))
    have collide := pr_hash_eq_le (H := fun z (w : {x' // f x' = f x}) => H z w) (by positivity)
      fun w w' h => hH _ _ (Subtype.val_injective.ne h)
    rw [← Fintype.card_subtype, ← Nat.cast_le (α := ℝ), Nat.cast_mul, ← div_le_iff₀' (by positivity)] at large
    rw [collision_hash fun z (w : {x' // f x' = f x}) => H z w, Fintype.card_prod, Nat.cast_mul, mul_mul_mul_comm,
      mul_one_div_cancel (by positivity), one_mul]
    calc _ ≤ Fintype.card A * (1 / Fintype.card A + 1 / Fintype.card {x' // f x' = f x} : ℝ) := by gcongr
      _ ≤ 1 + K := by rwa [mul_add, mul_one_div_cancel (by positivity), mul_one_div, add_le_add_iff_left]
  calc _ = (unif X).ex γ ^ 2 := by
        conv_lhs => rw [← law_id, law_prod', ← unif_bind_fiber f, Law.bind_bind, Law.pr_bind]
        congr 2 with x
        simp only [γ]
        rw [← law_id (Ω := Z × _), law_prod', law_bind, Law.pr_bind, Law.pr_bind]
        congr with w
        simp [w.2]
    _ ≤ (unif X).ex fun x => (1 + K) * (unif (Z × A)).pr fun p => T (f x) p.1 p.2 :=
        (Law.ex_sq_le _ _).trans (Law.ex_mono _ fiber)
    _ = _ := by
        rw [Law.ex_const_mul, ← law_id (Ω := _ × X), law_prod']
        rfl

/-- A fixed nonzero vector is sent to zero by a uniform matrix with probability `2 ^ (-rows)`. -/
theorem pr_dotProduct_eq {I J : Type} [Fintype I] [Fintype J] {v v' : J → F2} (h : v ≠ v') :
    ((unif (I → J → F2)).pr fun H => ∀ i, H i ⬝ᵥ v = H i ⬝ᵥ v') = 1 / 2 ^ Fintype.card I := by
  simpa only [dotProduct_comm (v - v'), dotProduct_sub, sub_eq_zero] using pr_orthogonal (Q := I) (sub_ne_zero.2 h)

/-- Multiplication by a uniform matrix is an extractor for vectors that are uniform on a large set of
coordinates. -/
theorem close_dotProduct_piecewise {J : Type} [Fintype J] [DecidableEq J] {q κ : ℕ} {N : Finset J}
    (h : q + 2 * κ ≤ #N) (v : J → F2) :
    Close (1 / 2 ^ κ) (law fun p : (Fin q → J → F2) × (J → F2) => (p.1, fun o => p.1 o ⬝ᵥ N.piecewise p.2 v))
      (unif _) := by
  have inj : Function.Injective (Subtype.val : N → J) := Subtype.val_injective
  let H (M : Fin q → J → F2) (w : N → F2) (o : Fin q) : F2 := M o ⬝ᵥ Function.extend Subtype.val w v
  have onN (w : J → F2) : N.piecewise w v = Function.extend Subtype.val (fun j : N => w j) v := funext fun j => by
    by_cases hj : j ∈ N
    · exact (N.piecewise_eq_of_mem _ _ hj).trans (inj.extend_apply (fun j : N => w j) v ⟨j, hj⟩).symm
    · simp [hj]
  simp only [onN]
  rw [law_comp_snd (fun _ => law_restrict inj) fun p => (p.1, H p.1 p.2)]
  refine leftover_hash H (by positivity) ((pr_hash_eq_le (c := 1 / 2 ^ q) (by positivity) fun w w' e => ?_).trans ?_)
  · simpa [H, funext_iff] using (pr_dotProduct_eq (I := Fin q) ((Function.extend_injective inj v).ne e)).le
  · have large : (1 : ℝ) / 2 ^ #N ≤ 1 / 2 ^ (q + 2 * κ) := one_div_pow_le_one_div_pow_of_le one_le_two h
    simp only [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, ZMod.card, Nat.cast_pow, Nat.cast_ofNat]
    refine (add_le_add le_rfl large).trans ?_
    rw [pow_add, pow_mul']
    field_simp
    linarith

end Pke
