import NearLinearGoldreich.Identity.Referee.StandingIn
import BlockCiphers.SumsOfProducts.NormalForm.ComputingRefereeMasks

/-! # The decomposition without coefficients (Lemmas 14.1 to 14.3)

These lemmas are proved in the project block-ciphers (`exists_hasReferees`). Here we keep what is used later: the
referee gets the string x only through masked messages, and the later messages are additive in the first mask. -/
noncomputable section
namespace NearLinearGoldreich.Referee
open Filter Finset Function Pke Pke.NormalForm

/-- Messages that stand in for a string x of l bits, with at most u blocks y of f bits. The first is masked by w, and
there is one more for each block i, masked by `w' i`. Each has at most u l bits. -/
structure Masks (u l f : ℕ) : Type where
  (k o o' : ℕ)
  k_le : k ≤ u
  o_le : o ≤ l * u
  o'_le : o' ≤ l * u
  first : V l → (Fin k → V f) → V o
  ofString : V f → V l → V o'
  ofMask : V f → V o →+ V o'
  standsIn : StandsIn (fun (p : V l × V o × (Fin k → V o')) (y : Fin k → V f) =>
    (p.2.1 + first p.1 y, fun i => p.2.2 i + (ofString (y i) p.1 + ofMask (y i) p.2.1))) Prod.fst

theorem masks_of_isReferee {u l f k o o' : ℕ} (hk : k ≤ u) (ho : o ≤ l * u) (ho' : o' ≤ l * u) (hf : f ≤ l)
    {B : V l →ₗ[F2] (Fin k × Fin l → F2) →ₗ[F2] V o} {B' : V l →ₗ[F2] (Fin l ⊕ Fin o → F2) →ₗ[F2] V o'}
    (h : IsReferee B B') : Nonempty (Masks u l f) := by
  let pad (y : Fin k → V f) (q : Fin k × Fin l) : F2 := resize f l (y q.1) q.2
  refine ⟨⟨k, o, o', hk, ho, ho', fun x y => B x (pad y), fun y x => B' (resize f l y) (Sum.elim x 0),
    fun y => .mk' (fun w => B' (resize f l y) (Sum.elim 0 w)) fun w w' => by rw [← map_add, ← Sum.elim_add_add, add_zero],
    standsIn_iff.2 fun Φ => ?_⟩⟩
  obtain ⟨R, Ψ, split⟩ := h fun x y => Φ x fun i => resize l f fun j => y (i, j)
  refine ⟨fun z y => R (pad y) z.1 z.2, fun i p y => Ψ i p.1 p.2.1 p.2.2 (pad y), fun ⟨x, w, w'⟩ y => ?_⟩
  have back : (fun i => resize l f fun j => pad y (i, j)) = y := funext fun i => resize_resize hf (y i)
  have later (i) : B' (resize f l (y i)) (Sum.elim x 0) + B' (resize f l (y i)) (Sum.elim 0 w) =
      B' (fun j => pad y (i, j)) (Sum.elim x w) := by rw [← map_add, ← Sum.elim_add_add, add_zero, zero_add]
  have miss (i) : pad (update y i 0) = fun q => if q.1 = i then 0 else pad y q := funext fun q => by
    by_cases e : q.1 = i <;> simp [pad, e]
  have main := split x (pad y) w w'
  rw [back] at main
  simp only [← later, ← miss] at main
  exact main

/-- **Lemma 14.3.** The number u can be an arbitrarily small power of l. -/
theorem exists_masks (A : ℕ) : ∀ᶠ u : ℕ in atTop, ∀ l f, 0 < l → l ≤ u ^ A → f ≤ l → Nonempty (Masks u l f) := by
  obtain ⟨γ₀, referees⟩ := UNormalForm.exists_hasReferees.{0} A
  obtain ⟨u₀, root⟩ := exists_root (k := 7) (by decide) γ₀
  refine eventually_atTop.2 ⟨u₀, fun u hu l f pos le hf => ?_⟩
  obtain ⟨γ, large, low, high⟩ := root u hu
  obtain ⟨o, -, ho, B, B', -, -, h⟩ := referees (α := Unit) (e := fun _ => Unif.Coded.enc (0 : ℕ)) (γ := fun _ => γ)
    (τ := fun _ => u) (lam := fun _ => l) (.const _) (.const _) (.const _) fun _ => ⟨large, low, high, pos, le⟩
  refine masks_of_isReferee (le_trans ?_ low) (ho ()) le_rfl hf (h ())
  rcases γ.eq_zero_or_pos with rfl | pos
  · exact le_rfl
  · exact Nat.pow_le_pow_right pos (by decide)

end NearLinearGoldreich.Referee
