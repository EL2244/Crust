import BeyondAlekhnovich.Statements
import BeyondAlekhnovich.UniformNoise.Pads
import BeyondAlekhnovich.Garbling.Garble

/-!
# Uniform border noise hides a short secret (Proposition 10.4)

We garble as at the end of Section 10. The input pads are chosen first, and their length fixes the number of gates.
Every gate adds noise, so the gate pads are chosen much thinner. Neither length depends on the number of matrices, and
so neither does the length of the secret after garbling.

The input pads have uniform noise (see `UniformNoise/Pads.lean`). The gates add uniform noise in any case, so all the
noise is uniform.
-/

noncomputable section
namespace BeyondAlekhnovich
open Complexity Cryptography Filter Shared

theorem uniformBorder_smul (k J N u v : ℕ) : k • uniformBorder J N u v = uniformBorder J N (k * u) (k * v) := by
  simp only [uniformBorder_eq_smul, smul_add, mul_smul]

/-- If the gate pads are pseudorandom together with their lists, then so is the list after garbling. -/
theorem garbledList_looksUniform {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module F2 (V n)] [∀ n, Bits (V n)]
    [∀ n, Finite (V n)] [PolySpace V] {κ : ℕ → Type} [∀ n, Fintype (κ n)] [PolyCard κ] {gate : ∀ n, Law ((κ n → V n) × V n)}
    (h : LooksUniform gate) {a s : ℕ → ℕ} (ha : PolyBounded a) (hs : PolyBounded s) :
    LooksUniform fun n => garbledList (a n) (s n) ((gate n).map Prod.fst) := by
  have := PolyCard.fin ha; have := PolyCard.fin hs
  have lists : Indistinguishable (fun n => (gate n).map Prod.fst) fun n => unif (κ n → V n) :=
    (Indistinguishable.map h (f := fun _ x => x.1) (polySize_of_affine fun _ => IsAffine.id.fst)).trans
      (.of_eq fun _ => law_fst fun x => x)
  refine (Indistinguishable.bind (fun n => unif (Fin (a n) → V n))
    (f := fun n T => (((gate n).map Prod.fst).iid (Fin (s n))).map fun G => Sum.elim T fun p : Fin (s n) × κ n => G p.1 p.2)
    (g := fun n T => ((unif (κ n → V n)).iid (Fin (s n))).map fun G => Sum.elim T fun p : Fin (s n) × κ n => G p.1 p.2)
    fun T _ => (lists.iid _ (PolyCard.card fun n => Fin (s n))).map
      (f := fun n G => Sum.elim (T n) fun p : Fin (s n) × κ n => G p.1 p.2) (polySize_of_affine fun _ =>
        affine_sumElim (.const _) (.pi fun p => (IsAffine.apply p.2).comp (.apply p.1)))).trans (.of_eq fun n => ?_)
  let join : (Fin (a n) → V n) × (Fin (s n) → κ n → V n) ≃ (Fin (a n) ⊕ Fin (s n) × κ n → V n) :=
    ⟨fun x => Sum.elim x.1 fun p => x.2 p.1 p.2, fun T => (fun i => T (.inl i), fun w i => T (.inr (w, i))), fun _ => rfl,
      fun _ => funext fun i => by cases i <;> rfl⟩
  rw [← unif_fun, ← law_bijective join.bijective, law_prod]
  rfl

theorem border_noise_hides : BorderNoiseHides := by
  intro δ pos lpn θ
  have hard : Assumption := ⟨δ, pos, lpn⟩
  obtain ⟨σ, c, garble⟩ := garbling hard
  obtain ⟨k, inputs⟩ := uniform_pads hard (θ + σ + 1)
  obtain ⟨k', gates⟩ := product_pads hard (θ + (k + c) + 1)
  have wires : PolyBounded fun n => n ^ σ + n ^ (k + c) := (PolyBounded.id.pow _).add (PolyBounded.id.pow _)
  obtain ⟨a, short⟩ := polyBounded_iff_eventually.1
    (PolyCard.card fun n => Fin (n ^ σ + n ^ (k + c)) ⊕ Fin (n ^ (k + c)) × Fin (n ^ k'))
  refine ⟨a, fun d => ?_⟩
  obtain ⟨u₀, pads⟩ := eventually_atTop.1 ((inputs d).and (gates d))
  filter_upwards [eventually_gt_atTop (u₀ + σ + (k + c))] with m hm
  obtain ⟨u, hu⟩ : ∃ u, m = σ + u + 1 := ⟨m - σ - 1, by omega⟩
  obtain ⟨v, hv⟩ : ∃ v, k + c + v = σ + u := ⟨σ + u - (k + c), by omega⟩
  obtain ⟨noise, input, close⟩ := (pads u (by omega)).1 (m + θ) (by omega)
  have uniform := Indistinguishable.of_close (L := Polynomially) (Negligible.inv_two_pow.add .inv_two_pow).polynomially close
  obtain ⟨gate, looks, form⟩ := (pads v (by omega)).2 (m + θ) (by omega)
  -- Garble, and replace the list and the noise of the input pads by uniform ones.
  have hides := (((garble k (V := fun n => Fin (n ^ d) → Mat (n ^ (m + θ))) (V₁ := fun n => Arms (n ^ (m + θ)) (n ^ v) (n ^ v))
    (V₂ := fun n => Filling (n ^ d) (n ^ (m + θ)) (n ^ v) (n ^ v)) (κ := fun n => Fin (n ^ k')) (fun _ => borderProduct) input
    looks.given form).of_indist_lists
    (Indistinguishable.symm (garbledList_looksUniform looks wires (PolyBounded.id.pow (k + c))))).of_indist_noise
    (indist_add_law (indist_smul_law uniform.symm σ) _)).longer (κ' := fun n => Fin (n ^ a))
    (short.mono fun _ h => h.trans (Fintype.card_fin _).ge)
  -- Each arm is now `2 n ^ (m - 1)` wide. More noise widens it to `n ^ m`.
  have wider : Hides (fun n => unif (Fin (n ^ a) → Fin (n ^ d) → Mat (n ^ (m + θ))))
      fun n => uniformBorder (n ^ d) (n ^ (m + θ)) (n ^ m) (n ^ m) := by
    refine (hides.more_noise fun n => uniformBorder (n ^ d) (n ^ (m + θ)) (n ^ m - (n ^ (σ + u) + n ^ (σ + u)))
      (n ^ m - (n ^ (σ + u) + n ^ (σ + u)))).of_indist_noise (.of_eventuallyEq ?_)
    filter_upwards [eventually_ge_atTop 2] with n hn
    have room : n ^ (σ + u) + n ^ (σ + u) ≤ n ^ m := by
      rw [hu, pow_succ, ← mul_two]
      exact Nat.mul_le_mul_left _ hn
    rw [← uniformBorder_eq_law, uniformBorder_smul, uniformBorder_smul, ← pow_add, ← pow_add, hv, uniformBorder_add,
      uniformBorder_add, Nat.add_sub_cancel' room]
  exact wider.looksUniform

end BeyondAlekhnovich
