import Shared.Complexity.Math.F2
import Shared.Algebra.Fields.Defs

/-!
# Packed secret sharing (Section 8.2)

The coins are the low coefficients of a polynomial, the secrets are the high ones, and each copy gets one value. Field
elements are written as strings of `ν` bits.
-/

noncomputable section

namespace RandomizedEncodings.Stacking

open Complexity Finset

/-- Over `F2`, an additive map is linear. -/
def linearOfAdd {V W : Type} [AddCommGroup V] [Module F2 V] [AddCommGroup W] [Module F2 W] (f : V → W)
    (h : ∀ u v, f (u + v) = f u + f v) : V →ₗ[F2] W := (AddMonoidHom.mk' f h).toZModLinearMap 2

/-- A linear sharing of `closed` secrets among the copies `G`, with `opened` coins. All shares together determine the
secrets and the coins. The secrets and any `opened` of the shares determine the coins. -/
structure Sharing (G : Type) (opened closed ν : ℕ) where
  share : ((Fin opened ⊕ Fin closed) × Fin ν → F2) →ₗ[F2] G × Fin ν → F2
  recover : (G × Fin ν → F2) →ₗ[F2] (Fin opened ⊕ Fin closed) × Fin ν → F2
  recover_share : ∀ m, recover (share m) = m
  determined : ∀ g : Fin opened → G, Function.Injective g → ∀ m m', (∀ u l, m (.inr u, l) = m' (.inr u, l)) →
    (∀ o l, share m (g o, l) = share m' (g o, l)) → m = m'

/-- A polynomial with `n` coefficients is determined by `n` values. -/
theorem eq_of_values_eq {F G : Type} [Field F] [Fintype G] {n : ℕ} {node : G → F} (inj : Function.Injective node)
    (hn : Fintype.card G = n) {c c' : Fin n → F}
    (h : ∀ g, ∑ i, c i * node g ^ (i : ℕ) = ∑ i, c' i * node g ^ (i : ℕ)) : c = c' :=
  sub_eq_zero.1 <| Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero
    (inj.comp (Fintype.equivFinOfCardEq hn).symm.injective) fun _ => by simp [sub_mul, h]

theorem nonempty_sharing {G : Type} [Fintype G] {opened closed ν : ℕ} (hG : Fintype.card G = opened + closed)
    (hν : ν ≠ 0) (large : Fintype.card G ≤ 2 ^ ν) : Nonempty (Sharing G opened closed ν) := by
  obtain ⟨F, _, _, ⟨node⟩, ⟨bits⟩⟩ : ∃ (F : Type) (_ : Field F) (_ : Module F2 F),
      Nonempty (G ↪ F) ∧ Nonempty (F ≃ₗ[F2] Fin ν → F2) :=
    ⟨GaloisField 2 ν, inferInstance, inferInstance,
      Function.Embedding.nonempty_of_card_le (by rwa [GaloisField.fintype_card 2 ν hν]),
      ⟨LinearEquiv.ofFinrankEq _ _ (by rw [GaloisField.finrank 2 hν, Module.finrank_pi, Fintype.card_fin])⟩⟩
  let coeff (m : (Fin opened ⊕ Fin closed) × Fin ν → F2) (j : Fin opened ⊕ Fin closed) : F :=
    bits.symm fun l => m (j, l)
  have coeff_add (m m' j) : coeff (m + m') j = coeff m j + coeff m' j := map_add bits.symm _ _
  have coeff_ext {m m'} (h : ∀ j, coeff m j = coeff m' j) : m = m' :=
    funext fun j => congrFun (bits.symm.injective (h j.1)) j.2
  let value (m) (g : G) : F := ∑ i : Fin (opened + closed), coeff m (finSumFinEquiv.symm i) * node g ^ (i : ℕ)
  let share := linearOfAdd (fun m (g : G × Fin ν) => bits (value m g.1) g.2) fun m m' => funext fun g => by
    simp only [value, coeff_add, add_mul, sum_add_distrib, map_add, Pi.add_apply]
  have value_eq {m m' g} (h : ∀ l, share m (g, l) = share m' (g, l)) : value m g = value m' g :=
    bits.injective (funext h)
  have inj : Function.Injective share := fun m m' h => coeff_ext fun j => by
    simpa using congrFun (eq_of_values_eq node.injective hG fun g => value_eq fun l => congrFun h (g, l))
      (finSumFinEquiv j)
  obtain ⟨recover, hrecover⟩ := share.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 inj)
  refine ⟨⟨share, recover, fun m => LinearMap.congr_fun hrecover m, fun g hg m m' secrets shares => ?_⟩⟩
  have high (u) : coeff m (.inr u) = coeff m' (.inr u) := congrArg bits.symm (funext (secrets u))
  have low : (fun o => coeff m (.inl o)) = fun o => coeff m' (.inl o) :=
    eq_of_values_eq (node.injective.comp hg) (Fintype.card_fin _) fun o => by
      simpa [value, Fin.sum_univ_add, high] using value_eq (shares o)
  exact coeff_ext (Sum.rec (congrFun low) high)

end RandomizedEncodings.Stacking
