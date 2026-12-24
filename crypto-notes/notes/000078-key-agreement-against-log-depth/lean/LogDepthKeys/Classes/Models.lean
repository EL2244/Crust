import LogDepthKeys.Circuits.Depth

/-!
# What makes a class closed under affine majority reductions

Affine maps and majorities are formulas of logarithmic depth. So it is enough that a model of computation can evaluate
formulas and be composed with itself, at a polynomial cost.
-/

noncomputable section

namespace LogDepthKeys

open Complexity Filter Finset Matrix

theorem exists_two_pow_between {s : ℕ} (hs : 2 ≤ s) : ∃ k ≥ 1, s ≤ 2 ^ k ∧ 2 ^ k ≤ s ^ 2 :=
  ⟨Nat.log 2 s + 1, by omega, (Nat.lt_pow_succ_log_self one_lt_two s).le,
    (Nat.mul_le_mul (Nat.pow_log_le_self 2 (by omega)) hs).trans_eq (sq s).symm⟩

/-- Every function of `ℓ` bits has depth `2 ℓ`. -/
theorem hasDepth_table {ℓ : ℕ} (f : Str ℓ → F2) : HasDepth (coords _) (2 * ℓ) f := by
  obtain ⟨_, table⟩ := InDepth.of_fin fun x => F2.toBool (f fun i => F2.ofBool (x i))
  simpa using HasDepth.of_inSizeDepth (e := 0) table HasDepth.coord

/-- A model of computation: `Has f s` says that a device of size at most `s` computes `f`. -/
abbrev Model : Type := ∀ ⦃ℓ : ℕ⦄, (Str ℓ → F2) → ℕ → Prop

/-- The families with devices of polynomial size. -/
def polynomialSize (Has : Model) : Set Family := {g | ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, Has (g.fn n) (n ^ C)}

/-- The model evaluates formulas and is closed under composition. The exponent 8 is enough for our models. -/
structure IsRobust (Has : Model) : Prop where
  mono {ℓ s s' : ℕ} {f : Str ℓ → F2} : Has f s → s ≤ s' → Has f s'
  formula {ℓ d : ℕ} {f : Str ℓ → F2} : 1 ≤ d → ℓ ≤ 2 ^ d → HasDepth (coords _) d f → Has f (2 ^ (8 * d))
  comp {ℓ m d : ℕ} {f : Str m → F2} {g : Str ℓ → Str m} : 1 ≤ d → ℓ ≤ 2 ^ d → Has f (2 ^ d) →
    (∀ i, Has (g · i) (2 ^ d)) → Has (fun x => f (g x)) (2 ^ (8 * d))

/-- The room that the exponent 8 leaves. -/
theorem add_le_two_pow_eight {ℓ N d : ℕ} (hd : 1 ≤ d) (hℓ : ℓ ≤ 2 ^ d) (hN : N ≤ 2 ^ (6 * d)) :
    ℓ + N + 2 ≤ 2 ^ (8 * d) := by
  have : 2 ^ 1 ≤ 2 ^ d := Nat.pow_le_pow_right two_pos hd
  have : 2 ^ d ≤ 2 ^ (6 * d) := Nat.pow_le_pow_right two_pos (by omega)
  have : 2 ^ (6 * d + 2) ≤ 2 ^ (8 * d) := Nat.pow_le_pow_right two_pos (by omega)
  rw [pow_add] at this
  omega

namespace IsRobust

variable {Has : Model} (h : IsRobust Has)

include h

/-- Every function has some device, since it has a formula. -/
theorem exists_size {ℓ : ℕ} (f : Str ℓ → F2) : ∃ s, Has f s :=
  ⟨_, h.formula (d := 2 * ℓ + 1) (by omega) (Nat.lt_two_pow_self.le.trans' (by omega))
    ((hasDepth_table f).mono (by omega))⟩

/-- The finitely many small members of a family add only a constant. -/
theorem exists_bound {E : Family} (hE : E ∈ polynomialSize Has) : ∃ C B : ℕ, ∀ n, Has (E.fn n) (n ^ C + B) := by
  obtain ⟨C, large⟩ := hE
  obtain ⟨n₀, large⟩ := eventually_atTop.1 large
  choose size any using fun n => h.exists_size (E.fn n)
  refine ⟨C, (range n₀).sup size, fun n => ?_⟩
  obtain hn | hn := lt_or_ge n n₀
  · exact h.mono (any n) ((le_sup (mem_range.2 hn)).trans (Nat.le_add_left _ _))
  · exact h.mono (large n hn) (Nat.le_add_right _ _)

/-- One affine majority reduction costs a polynomial. -/
theorem reduction : ∃ e : ℕ, ∀ {ℓ ℓ' m s : ℕ} {E : Str ℓ' → F2}, 2 ≤ s → ℓ ≤ s → m ≤ s → Has E s →
    ∀ (A : Fin m → Matrix (Fin ℓ') (Fin ℓ) F2) (b : Fin m → Str ℓ') (γ : Fin m → F2),
      Has (fun z => majority fun i => E (A i *ᵥ z + b i) + γ i) (s ^ e) := by
  obtain ⟨e, he⟩ : ∃ e, ∀ k, 8 * (8 * (8 * (2 * k))) = k * e := ⟨1024, fun _ => by omega⟩
  refine ⟨2 * e, fun {ℓ ℓ' m s E} hs hℓ hm hE A b γ => ?_⟩
  obtain ⟨k, hk, below, above⟩ := exists_two_pow_between hs
  have le {n d : ℕ} (hn : n ≤ s) (hd : k ≤ d) : n ≤ 2 ^ d := hn.trans (below.trans (Nat.pow_le_pow_right two_pos hd))
  have affine (i j) : Has (fun z => (A i *ᵥ z + b i) j) (2 ^ (8 * (2 * k))) :=
    h.formula (by omega) (le hℓ (by omega)) (((HasDepth.sum_univ (d := 0) (k := k) (by simpa using le hℓ le_rfl)
      fun l => (HasDepth.coord l).const_mul (A i j l)).add (.const (b i j))).mono (by omega))
  have votes (i) : Has (fun z => E (A i *ᵥ z + b i)) (2 ^ (8 * (8 * (2 * k)))) :=
    h.comp (by omega) (le hℓ (by omega)) (h.mono hE (le le_rfl (by omega))) (affine i)
  have count : Has (fun v : Str m => majority fun i => v i + γ i) (2 ^ (8 * (8 * (2 * k)))) :=
    h.formula (by omega) (le hm (by omega)) ((HasDepth.majority (k := k) (by simpa using le hm le_rfl)
      fun i => (HasDepth.coord (d := 0) i).add (.const (γ i))).mono (by omega))
  refine h.mono (h.comp (by omega) (le hℓ (by omega)) count votes :) ?_
  rw [he, pow_mul, pow_mul]
  exact Nat.pow_le_pow_left above _

theorem closed : ClosedUnderReductions (polynomialSize Has) := by
  rintro E hE g ⟨D, reduces⟩
  obtain ⟨C, B, bound⟩ := h.exists_bound hE
  obtain ⟨e, reduction⟩ := h.reduction
  refine ⟨(D * C + D + 2) * e, ?_⟩
  filter_upwards [reduces, eventually_ge_atTop 2, eventually_ge_atTop B]
    with n ⟨inputs, n', hn', m, hm, A, b, γ, same⟩ hn hB
  have le {a b : ℕ} (hab : a ≤ b) : n ^ a ≤ n ^ b := Nat.pow_le_pow_right (by omega) hab
  rw [funext same, pow_mul]
  refine reduction (hn.trans (Nat.le_self_pow (by omega) n)) (inputs.trans (le (by omega))) (hm.trans (le (by omega)))
    (h.mono (bound n') ?_) A b γ
  calc n' ^ C + B ≤ n ^ (D * C + D + 1) + n ^ (D * C + D + 1) :=
        Nat.add_le_add ((Nat.pow_le_pow_left hn' C).trans (pow_mul n D C ▸ le (by omega)))
          (hB.trans (Nat.le_self_pow (by omega) n))
    _ ≤ n ^ (D * C + D + 1) * n := (mul_two _).symm.trans_le (Nat.mul_le_mul_left _ hn)

end IsRobust

end LogDepthKeys
