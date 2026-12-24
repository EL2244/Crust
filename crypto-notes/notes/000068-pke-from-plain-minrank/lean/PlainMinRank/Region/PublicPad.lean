import PlainMinRank.Region.PublicPart
import PlainMinRank.Rules.Compression
import PlainMinRank.BlowUp

/-!
# Pads on matrices with a public part

The blow-up multiplies the left factor of one sample of the noise by the right factor of another. So these products have to be
affine in the public part, as well as the factors themselves.
-/

noncomputable section
namespace PlainMinRank
open Complexity Matrix

variable {Ω Ω' ι κ R R' C C' H H' : Type} {𝒟 : Tests} {ε ε' : ℝ} {π π' : PublicPart} {w w' K K' : ℕ}

/-- The factors `L` and `Q`, and their cross terms, are public once the coins are fixed. -/
structure PublicPart.Factors (π : PublicPart) (L : π.Ω → Ω → Matrix R κ F2) (Q : π.Ω → Ω → Matrix κ C F2) : Prop where
  left : ∀ ω, AffineIn π.view fun x => L x ω
  right : ∀ ω, AffineIn π.view fun x => Q x ω
  cross : ∀ ω ω' i c j, AffineIn π.view fun x => L x ω i c * Q x ω' c j

theorem PublicPart.Factors.product [Fintype κ] {L : π.Ω → Ω → Matrix R κ F2} {Q : π.Ω → Ω → Matrix κ C F2} (h : π.Factors L Q)
    (ω ω' : Ω) : AffineIn π.view fun x => L x ω * Q x ω' := .entries fun i j => .sum _ fun c => h.cross ω ω' i c j

/-- The noise `E` is a product of such factors, with inner dimension at most `w`. -/
def PublicPart.LowRank (π : PublicPart) (w : ℕ) (E : π.Ω → Ω → Matrix R C F2) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (L : π.Ω → Ω → Matrix R κ F2) (Q : π.Ω → Ω → Matrix κ C F2),
    Fintype.card κ ≤ w ∧ π.Factors L Q ∧ ∀ x ω, E x ω = L x ω * Q x ω

namespace PublicPart.LowRank
variable {E E' : π.Ω → Ω → Matrix R C F2}

theorem mono (h : π.LowRank w E) (le : w ≤ w') : π.LowRank w' E :=
  let ⟨κ, _, L, Q, card, h⟩ := h
  ⟨κ, inferInstance, L, Q, card.trans le, h⟩

theorem congr (h : π.LowRank w E) (eq : ∀ x ω, E' x ω = E x ω) : π.LowRank w E' :=
  (funext₂ eq : E' = E) ▸ h

/-- A product whose left factor does not depend on the public part. -/
theorem of_left [Fintype κ] (L : Ω → Matrix R κ F2) (Q : π.Ω → Ω → Matrix κ C F2)
    (known : ∀ ω, AffineIn π.view fun x => Q x ω := by affine) : π.LowRank (Fintype.card κ) fun x ω => L ω * Q x ω :=
  ⟨κ, inferInstance, fun _ => L, Q, le_rfl, ⟨fun _ => .const _, known, by affine⟩, fun _ _ => rfl⟩

theorem zero : π.LowRank w fun _ (_ : Ω) => (0 : Matrix R C F2) :=
  ((of_left (κ := Fin w) (fun _ => 0) fun _ _ => 0).mono (by simp)).congr (by simp)

theorem transpose (h : π.LowRank w E) : π.LowRank w fun x ω => (E x ω)ᵀ := by
  obtain ⟨κ, _, L, Q, card, ⟨hL, hQ, cross⟩, eq⟩ := h
  exact ⟨κ, inferInstance, fun x ω => (Q x ω)ᵀ, fun x ω => (L x ω)ᵀ, card,
    ⟨by affine, by affine, fun ω ω' i c j => (cross ω' ω j c i).congr fun _ => mul_comm _ _⟩,
    by simp only [eq, transpose_mul, implies_true]⟩

theorem submatrix (h : π.LowRank w E) (row : R' → R) (column : C' → C) :
    π.LowRank w fun x ω => (E x ω).submatrix row column := by
  obtain ⟨κ, _, L, Q, card, ⟨hL, hQ, cross⟩, eq⟩ := h
  exact ⟨κ, inferInstance, fun x ω => (L x ω).submatrix row id, fun x ω => (Q x ω).submatrix id column, card,
    ⟨by affine, by affine, fun ω ω' i c j => cross ω ω' _ c _⟩, fun x ω => by simp only [eq]; rfl⟩

theorem add (h : π.LowRank w E) (h' : π.LowRank w' E') : π.LowRank (w + w') fun x ω => E x ω + E' x ω := by
  obtain ⟨κ, _, L, Q, card, h, eq⟩ := h
  obtain ⟨κ', _, L', Q', card', h', eq'⟩ := h'
  refine ⟨κ ⊕ κ', inferInstance, fun x ω => (L x ω).fromCols (L' x ω), fun x ω => (Q x ω).fromRows (Q' x ω), by simp; omega,
    ⟨fun ω => (h.left ω).fromCols (h'.left ω), fun ω => (h.right ω).fromRows (h'.right ω), ?_⟩,
    fun x ω => by simp only [eq, eq', fromCols_mul_fromRows]⟩
  rintro ω ω' i (c | c) j
  exacts [h.cross ω ω' i c j, h'.cross ω ω' i c j]

/-- More public information and more coins. -/
theorem fst (h : π.LowRank w E) : (π.prod π').LowRank w fun x (ω : Ω × Ω') => E x.1 ω.1 := by
  obtain ⟨κ, _, L, Q, card, ⟨hL, hQ, cross⟩, eq⟩ := h
  have lift {f : π.Ω → F2} (hf : AffineIn π.view f) : AffineIn (π.prod π').view fun x => f x.1 :=
    known_prod (fun _ => hf) fun x => .const (f x)
  exact ⟨κ, inferInstance, fun x ω => L x.1 ω.1, fun x ω => Q x.1 ω.1, card,
    ⟨fun ω => .entries fun i c => lift (f := fun x => L x ω.1 i c) (by affine),
      fun ω => .entries fun c j => lift (f := fun x => Q x ω.1 c j) (by affine),
      fun ω ω' i c j => lift (cross ω.1 ω'.1 i c j)⟩, fun _ _ => eq _ _⟩

/-- Multiplication by a matrix from an independent public part. -/
theorem mul [Fintype C] (h : π.LowRank w E) (W : π'.Ω → Ω' → Matrix C C' F2)
    (known : ∀ ω, AffineIn π'.view fun x => W x ω := by affine) :
    (π'.prod π).LowRank w fun x (ω : Ω' × Ω) => E x.2 ω.2 * W x.1 ω.1 := by
  obtain ⟨κ, _, L, Q, card, ⟨hL, hQ, cross⟩, eq⟩ := h
  refine ⟨κ, inferInstance, fun x ω => L x.2 ω.2, fun x ω => Q x.2 ω.2 * W x.1 ω.1, card,
    ⟨fun ω => .entries fun i c => ?_, fun ω => .entries fun c j => ?_, fun ω ω' i c j => ?_⟩,
    fun _ _ => by simp only [eq, Matrix.mul_assoc]⟩
  all_goals apply known_prod <;> simp only [Matrix.mul_apply, Finset.mul_sum, ← mul_assoc] <;> affine

end PublicPart.LowRank

/-- A block matrix, as the family of its blocks. -/
def blocks : Matrix (H × R) (H' × C) F2 ≃+ (H × H' → Matrix R C F2) :=
  (compAddEquiv H H' R C F2).symm.trans (ofAddEquiv.symm.trans (LinearEquiv.curry F2 _ H H').symm.toAddEquiv)

theorem blocks_apply (T : Matrix (H × R) (H' × C) F2) (u i j) : blocks T u i j = T (u.1, i) (u.2, j) := rfl

theorem submatrix_onto (row : R' ↪ R) (column : C' ↪ C) :
    Function.Surjective fun T : Matrix R C F2 => T.submatrix row column :=
  row.injective.surjective_comp_right.comp (column.injective.surjective_comp_right (γ := F2)).comp_left

namespace Tests
variable [Fintype R] [Fintype R'] [Fintype C] [Fintype C'] [Fintype H] [Fintype H'] [Fintype ι]

/-- Some matrix that looks uniform given the public part lies in the public set `𝒮`, up to noise of rank `w`. -/
def PublicPad (𝒟 : Tests) (ε : ℝ) (π : PublicPart) (𝒮 : π.Ω → Set (Matrix R C F2)) (w : ℕ) : Prop :=
  ∃ (Ω : Type) (μ : Law Ω) (T E : π.Ω → Ω → Matrix R C F2), 𝒟.Fools ε π μ T ∧ π.LowRank w E ∧ ∀ x ω, T x ω + E x ω ∈ 𝒮 x

theorem PublicPad.mono {𝒮 𝒮' : π.Ω → Set (Matrix R C F2)} (h : 𝒟.PublicPad ε π 𝒮 w) (hε : ε ≤ ε') (sub : ∀ x, 𝒮 x ⊆ 𝒮' x) :
    𝒟.PublicPad ε' π 𝒮' w :=
  let ⟨Ω, μ, T, E, fools, rank, mem⟩ := h
  ⟨Ω, μ, T, E, fools.mono hε, rank, fun x ω => sub x (mem x ω)⟩

/-- Deleting or renaming rows and columns. -/
theorem PublicPad.submatrix {𝒮 : π.Ω → Set (Matrix R C F2)} {𝒮' : π.Ω → Set (Matrix R' C' F2)} (h : 𝒟.PublicPad ε π 𝒮 w)
    (hε : ε ≤ ε') (hw : w ≤ w') (row : R' ↪ R) (column : C' ↪ C) (maps : ∀ x, ∀ T ∈ 𝒮 x, T.submatrix row column ∈ 𝒮' x) :
    𝒟.PublicPad ε' π 𝒮' w' := by
  obtain ⟨Ω, μ, T, E, h, rank, mem⟩ := h
  exact ⟨Ω, μ, _, _, (h.image _ (submatrix_onto row column)).mono hε, (rank.submatrix row column).mono hw,
    fun x ω => maps x _ (mem x ω)⟩

/-- **Lemma 8.3** for such pads: every block of the new matrix is a codeword. -/
theorem PublicPad.blowUp {Cl : Type} [Fintype Cl] {P : π.Ω → ι → Matrix R C F2} (h : 𝒟.PublicPad ε π (codes P) w)
    (hP : AffineIn π.view P) (tiling : Tiling H H' Cl) :
    𝒟.PublicPad ((Fintype.card H * Fintype.card H' : ℕ) * ε) π
      (fun x => {T : Matrix (H × R) (H' × C) F2 | ∀ u, blocks T u ∈ code (P x)}) (Fintype.card Cl * w) := by
  classical
  obtain ⟨Ω, μ, T, E, h, ⟨κ, _, L, Q, card, factors, eq⟩, mem⟩ := h
  obtain ⟨coins, grid⟩ := PlainMinRank.blowUp tiling (matrixProduct κ) P L Q hP factors.product
    (h.fresh_secret (E := fun x ω => L x ω * Q x ω) hP fun x ω => eq x ω ▸ mem x ω)
  obtain ⟨hL, hQ, cross⟩ := factors
  have grid := Fools.image (π := π) (μ := coins.prod (unif (ι → Matrix H H' F2)))
    (T := fun x p u u' => codeword (P x) (fun k => p.2 k u u') + ∑ c, (p.1.1 u c).elim 0 (L x) * (p.1.2 u' c).elim 0 (Q x))
    grid (fun T => Matrix.of fun (i : H × R) (j : H' × C) => T i.1 j.1 i.2 j.2) fun T => ⟨fun u u' => blocks T (u, u'), rfl⟩
  refine ⟨_, _, _, _, grid, ⟨Cl × κ, inferInstance, fun x p => .of fun i c => (p.1.1 i.1 c.1).elim 0 (L x) i.2 c.2,
    fun x p => .of fun c j => (p.1.2 j.1 c.1).elim 0 (Q x) c.2 j.2, by simpa using Nat.mul_le_mul_left _ card,
    ⟨fun p => .entries fun i c => ?_, fun p => .entries fun c j => ?_, fun p p' i c j => ?_⟩, fun _ _ => rfl⟩,
    fun x p u => ⟨fun k => p.2 k u.1 u.2, ?_⟩⟩
  · simp only [of_apply]
    cases p.1.1 i.1 c.1 <;> simp only [Option.elim] <;> affine
  · simp only [of_apply]
    cases p.1.2 j.1 c.1 <;> simp only [Option.elim] <;> affine
  · simp only [of_apply]
    cases p.1.1 i.1 c.1 <;> cases p'.1.2 j.1 c.1 <;> simp only [Option.elim] <;> affine
  · ext i j
    simp only [blocks_apply, Matrix.add_apply, of_apply, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      add_add_cancel_right]

/-- There is a pad distribution with a public part on `R × C` matrices, with `K` public matrices and noise of rank `w`. -/
def HasPublicPad (𝒟 : Tests) (ε : ℝ) (R C : Type) [Fintype R] [Fintype C] (K w : ℕ) : Prop :=
  ∃ (π : PublicPart) (P : π.Ω → Fin K → Matrix R C F2), AffineIn π.view P ∧ 𝒟.PublicPad ε π (codes P) w

theorem HasPublicPad.of (P : π.Ω → ι → Matrix R C F2) (hP : AffineIn π.view P) (card : Fintype.card ι ≤ K)
    (h : 𝒟.PublicPad ε π (codes P) w) : 𝒟.HasPublicPad ε R C K w := by
  obtain ⟨f, hf, same⟩ := exists_extension (Matrix R C F2) card
  exact ⟨π, fun x => f (P x), hP.map hf, h.mono le_rfl fun x => (same (P x)).ge⟩

theorem HasPublicPad.mono (h : 𝒟.HasPublicPad ε R C K w) (hε : ε ≤ ε') (rows : Fintype.card R' ≤ Fintype.card R)
    (columns : Fintype.card C' ≤ Fintype.card C) (hK : K ≤ K') (hw : w ≤ w') : 𝒟.HasPublicPad ε' R' C' K' w' := by
  obtain ⟨π, P, hP, h⟩ := h
  obtain ⟨row⟩ := Function.Embedding.nonempty_of_card_le rows
  obtain ⟨column⟩ := Function.Embedding.nonempty_of_card_le columns
  refine .of (fun x k => (P x k).submatrix row column) (by affine) (by simpa using hK) (h.submatrix hε hw row column ?_)
  exact fun x _ => map_mem_of_mem_code (.mk' (fun T : Matrix R C F2 => T.submatrix row column) fun _ _ => rfl)
    (self_mem_code fun k => (P x k).submatrix row column)

theorem HasPublicPad.transpose (h : 𝒟.HasPublicPad ε R C K w) : 𝒟.HasPublicPad ε C R K w := by
  obtain ⟨π, P, hP, Ω, μ, T, E, h, rank, mem⟩ := h
  exact ⟨π, fun x k => (P x k)ᵀ, by affine, Ω, μ, _, _, h.image (·ᵀ) fun T => ⟨Tᵀ, rfl⟩, rank.transpose, fun x ω =>
    map_mem_of_mem_code (transposeAddEquiv R C F2).toAddMonoidHom (self_mem_code fun k => (P x k)ᵀ) (mem x ω)⟩

end Tests

end PlainMinRank
