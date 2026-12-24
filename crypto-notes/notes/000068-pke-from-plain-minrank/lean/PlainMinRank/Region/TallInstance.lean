import PlainMinRank.Region.Arrow
import PlainMinRank.Region.Round
import PlainMinRank.Region.Substitution

/-!
# One instance as a family with many members (Lemma 16.7)

Proposition 15.3 is applied to the pad of Lemma 16.6, and the rows of the taller instance are dealt out to the members of a
family. All members then have one secret, and noise with one row space.
-/

noncomputable section
namespace PlainMinRank.Tests
open Complexity Matrix Noise

variable {ι c C H J M₀ N R R' X Cl : Type} [Fintype ι] [Fintype c] [Fintype C] [Fintype H] [Fintype J] [Fintype M₀] [Fintype N]
  [Fintype R] [Fintype R'] [Fintype X] [Fintype Cl] {𝒟 : Tests} {ε : ℝ} {π : PublicPart} {w n k κ u M g G m b K r Z : ℕ}
  {shape shape' : ℕ → ℕ → ℕ → Prop}

/-- A pad with a public part is a pad. -/
theorem HasPublicPad.pad (h : 𝒟.HasPublicPad ε H c k κ) : 𝒟.Pad ε k {E : Matrix H c F2 | E.rank ≤ κ} := by
  obtain ⟨π, P, hP, Ω, μ, T, E, fools, ⟨_, _, L, Q, card, -, eq⟩, mem⟩ := h
  refine .of fools (fun p => P p.1) (by simp) (fun p _ => ⟨E p.1 p.2, ?_, mem _ _⟩) (hP.comap _)
  exact eq _ _ ▸ (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans card)

/-- From a pad on `R × C` matrices to an instance that is `N × X` times as tall, up to a codeword of the pad in each block of
rows. The number `Z` bounds the length of each hybrid argument. -/
theorem PublicPad.tall_instance {P : π.Ω → ι → Matrix R C F2} (pad : 𝒟.PublicPad ε π (codes P) w) (hP : AffineIn π.view P)
    (tiling : Tiling X (Option (Fin K)) Cl) (short : 𝒟.HasPublicPad ε (X × R) c k κ) (hint : 𝒟.Hint ε M g k)
    (gates : g + 2 * M * k ≤ G) (hard : 𝒟.Near ε (minRank m b K r) (unif _)) (hu : 0 < u) (rare : 1 / 2 ^ u ≤ ε)
    (wide : Fintype.card Cl * w + u + κ ≤ Fintype.card c)
    (rows : Fintype.card N * (M * (Fintype.card Cl * w + Fintype.card c) + G * (Fintype.card Cl * w)) +
      (M + G) * Fintype.card (X × R) + (r + u) ≤ m) (columns : Fintype.card C ≤ b)
    (cells : Fintype.card X * Fintype.card (Option (Fin K)) + 1 ≤ Z) (wires : Fintype.card N * (2 * (M + G) + 1) * 4 + 1 ≤ Z) :
    𝒟.HardModulo (8 * (Z * (Z * ε))) π
      (fun x => {T : Matrix (N × X × R) C F2 | ∀ v : N × X, T.submatrix (v.1, v.2, ·) id ∈ code (P x)}) K r := by
  have one : (1 : ℝ) ≤ Z := by exact_mod_cast (by omega : 1 ≤ Z)
  have le₁ : ε ≤ Z * ε := le_mul_of_one_le_left hard.nonneg one
  have le₂ : ε ≤ Z * (Z * ε) := le₁.trans (le_mul_of_one_le_left (hard.nonneg.trans le₁) one)
  obtain ⟨P₁, hP₁, mem₁⟩ := exists_code_of_parts hP (blocks (H := X) (H' := Option (Fin K)))
  obtain ⟨P₂, hP₂, mem₂⟩ := exists_code_of_parts (G := N × X) (W := Matrix (N × X × R) C F2) hP
    ⟨⟨fun T v => T.submatrix (v.1, v.2, ·) id, fun T => .of fun i => T (i.1, i.2.1) i.2.2, fun _ => rfl, fun _ => rfl⟩,
      fun _ _ => rfl⟩
  -- Blow the pad up to K + 1 blocks of columns.
  have blown : 𝒟.PublicPad (Z * ε) π (codes P₁) (Fintype.card Cl * w) := (pad.blowUp hP tiling).mono
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) hard.nonneg) fun x T => (mem₁ x T).2
  -- Make the right factor of its noise uniform.
  obtain ⟨κ', _, Ω, μ, s, s', L, card, hL, garbled⟩ := blown.garble hP₁ (short.pad.mono le₁ le_rfl subset_rfl) wide hu
    (rare.trans le₁) (hint.imp fun _ h => ⟨h.1, h.2.mono le₁⟩) gates
  have stacked := garbled.stack (N := N) hP₁ hL (Nat.add_le_add_right (Nat.mul_le_mul_left _ card) _)
  -- Substitute the instance for it.
  have loss : Fintype.card N * ((2 * (M + G) + 1 : ℕ) * (4 * (Z * ε))) ≤ Z * (Z * ε) := by
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_succ_le wires) (hard.nonneg.trans le₁)
  obtain ⟨Ω', μ', Y, mem, tall⟩ := stacked.substitute loss hP₂
    (fun x T hT i => (mem₂ x _).2 fun v => (mem₁ x _).1 (hT v.1) (v.2, i)) (hard.mono le₂) (rare.trans le₂)
    (by simpa only [Fintype.card_sum, Fintype.card_fin] using rows) columns
  exact ⟨Ω', μ', Y, fun x ω => (mem₂ x _).1 (mem x ω), tall⟩

/-- The rows of an instance, dealt out to the members of a family. Its secret is the argument of one more form. -/
theorem HardModulo.arrow {𝒮' : π.Ω → Set (Matrix R' C F2)} {𝒮 : π.Ω → Set (J → Matrix R C F2)} (h : 𝒟.HardModulo ε π 𝒮' K r)
    (row : R × J ≃ R') (expands : π.Expands shape n 𝒮) (new : shape 1 K 1)
    (sub : ∀ x, ∀ T ∈ 𝒮' x, (fun j => T.submatrix (fun i => row (i, j)) id) ∈ 𝒮 x) : 𝒟.Arrow ε R J C 0 r (n + 1) shape := by
  obtain ⟨Ω, μ, Y, mem, fools⟩ := h
  let deal : Matrix R' C F2 →+ (J → Matrix R C F2) := .mk' (fun T j => T.submatrix (fun i => row (i, j)) id) fun _ _ => rfl
  have onto : Function.Surjective deal := fun T => ⟨.of fun i => T (row.symm i).2 (row.symm i).1,
    funext fun j => funext fun i => congrArg (fun p : R × J => T p.2 p.1) (row.symm_apply_apply (i, j))⟩
  obtain ⟨t, ht, first⟩ := KroneckerForm.exists_of_list (π := π.withUniform (Fin K → Matrix R' C F2)) (shape := shape)
    (fun y k => deal (y.2 k)) (by dsimp only; affine) (by simpa using new)
  have others := expands.comap (π' := π.withUniform (Fin K → Matrix R' C F2)) Prod.fst fun f hf => by dsimp only; affine
  refine ⟨π.withUniform (Fin K → Matrix R' C F2), fun y => {T | ∃ U, ∃ T' ∈ 𝒮 y.1, T = t.map y U + T'}, _, _, _,
    fun (_, _, L, X) => deal (L * X), ⟨t, ht, _, others, fun _ _ h => h⟩,
    fun (_, _, L, X) => right_mem_compression (fun j => L.submatrix (fun i => row (i, j)) id) X (Fintype.card_fin r).le,
    fools.image deal onto (map_add deal), fun (x, Γ) (ω, s, L, X) => (first (x, Γ) s).imp fun U hU => ?_⟩
  refine ⟨deal (Y x ω), sub x _ (mem x ω), ?_⟩
  dsimp only
  rw [map_add, add_add_cancel_right, map_add, map_codeword deal Γ, hU]

/-- **Lemma 16.7,** read as an arrow. -/
theorem HasGridPad.arrow (base : 𝒟.HasGridPad ε H J M₀ w n shape) (tiling : Tiling X (Option (Fin K)) Cl)
    (short : 𝒟.HasPublicPad ε (X × H × J) c k κ) (hint : 𝒟.Hint ε M g k) (gates : g + 2 * M * k ≤ G)
    (hard : 𝒟.Near ε (minRank m b K r) (unif _)) (hu : 0 < u) (rare : 1 / 2 ^ u ≤ ε)
    (wide : Fintype.card Cl * w + u + κ ≤ Fintype.card c)
    (rows : Fintype.card N * (M * (Fintype.card Cl * w + Fintype.card c) + G * (Fintype.card Cl * w)) +
      (M + G) * Fintype.card (X × H × J) + (r + u) ≤ m) (columns : Fintype.card (H × M₀) ≤ b)
    (cells : Fintype.card X * Fintype.card (Option (Fin K)) + 1 ≤ Z) (wires : Fintype.card N * (2 * (M + G) + 1) * 4 + 1 ≤ Z)
    (old : ∀ r k c, shape r k c → shape' (Fintype.card (N × X) * r) k c) (new : shape' 1 K 1) :
    𝒟.Arrow (8 * (Z * (Z * ε))) ((N × X) × H) J (H × M₀) 0 r (n + 1) shape' := by
  obtain ⟨π, 𝒮, expands, base⟩ := base
  -- The sums of the forms are a public code, which is read either on families or on matrices.
  obtain ⟨ι, _, P₀, hP₀, sub, expands⟩ := expands.exists_list
  obtain ⟨P, hP, mem⟩ := exists_code_of_parts hP₀ (members.trans (AddEquiv.funUnique Unit _).symm)
  have pad : 𝒟.PublicPad ε π (codes P) w := base.mono le_rfl fun x T hT => (mem x T).2 fun _ => sub x _ hT
  have tall := pad.tall_instance hP tiling short hint gates hard hu rare wide rows columns cells wires
  -- Its codewords, side by side and stacked, are still sums of `n` forms.
  have block : π.Expands shape n fun x =>
      {T : J → Matrix H (H × M₀) F2 | (fun j => .of fun u u' => T j.1 u (u', j.2)) ∈ code (P₀ x)} :=
    expands.widen Prod.mk fun _ _ h => ⟨_, h, fun _ _ _ => rfl⟩
  have stacked : π.Expands shape' n fun x =>
      {T : J → Matrix ((N × X) × H) (H × M₀) F2 | ∀ v, (fun j => .of fun u u' => T j.1 (v, u) (u', j.2)) ∈ code (P₀ x)} :=
    block.grid (H' := Unit) (.refl _) (Equiv.punitProd _).symm (by simpa using old) fun _ _ h v _ => h v
  exact tall.arrow ((Equiv.prodAssoc _ _ _).trans (Equiv.prodAssoc _ _ _)) stacked new fun x T hT v => (mem x _).1 (hT v) ()

end PlainMinRank.Tests
