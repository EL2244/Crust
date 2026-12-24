import PlainMinRank.Region.Forms
import PlainMinRank.Region.Nest

/-!
# One of the five stages (Lemma 16.5, and the induction step of Lemma 16.6)

Take a pad whose noise `F W` has a uniform left factor, and flatten it, so that `b` rows become one. Substitute a second pad for
the flattened `F`. Its codeword, times `W`, is a public linear function of a matrix that is smaller than the original one by
about a factor `b` on each side. That matrix is left to the next stage. So the numbers of public matrices add up, where Lemma
16.3 multiplies them.
-/

noncomputable section
namespace PlainMinRank
open Complexity Matrix Noise

variable {B H H' H₀ R b m m' p p' w Ω Ω' : Type} {𝒟 : Tests} {ε ε' ε'' : ℝ} {π π' : PublicPart} {n r r' K K' : ℕ}
  {shape : ℕ → ℕ → ℕ → Prop}

/-- A grid of `p × m` blocks, as a family of `p × m` square matrices. -/
def members : Matrix (H × p) (H × m) F2 ≃+ (p × m → Matrix H H F2) :=
  (reindexAddEquiv F2 (.prodComm H p) (.prodComm H m)).trans blocks

theorem members_apply (T : Matrix (H × p) (H × m) F2) (j u u') : members T j u u' = T (u, j.1) (u', j.2) := rfl

/-- The paper's map `X ↦ (I ⊗ C)(X ⊗ I)`. -/
def spread [Fintype p'] (C : p → b → p' → F2) : Matrix (H × p') (H × m) F2 →+ Matrix (H × p) (H × m × b) F2 :=
  .mk' (fun X => .of fun r c => ∑ g, C r.2 c.2.2 g * X (r.1, g) (c.1, c.2.1)) fun _ _ => by
    ext; simp [mul_add, Finset.sum_add_distrib]

theorem spread_apply [Fintype p'] (C : p → b → p' → F2) (X : Matrix (H × p') (H × m) F2) (r c) :
    spread C X r c = ∑ g, C r.2 c.2.2 g * X (r.1, g) (c.1, c.2.1) := rfl

theorem spread_known [Fintype p'] {C : π.Ω → p → b → p' → F2} (hC : AffineIn π.view C) (X : Matrix (H × p') (H × m) F2) :
    AffineIn π.view fun x => spread (C x) X := .entries fun _ _ => by simp only [spread_apply]; affine

/-- It multiplies the rank by at most `b`. -/
theorem PublicPart.LowRank.spread [Fintype p'] [Fintype b] {E : π'.Ω → Ω' → Matrix (H × p') (H × m) F2} (h : π'.LowRank r E)
    {C : π.Ω → p → b → p' → F2} (hC : AffineIn π.view C) :
    (π.prod π').LowRank (r * Fintype.card b) fun x (ω : Ω × Ω') => spread (C x.1) (E x.2 ω.2) := by
  classical
  obtain ⟨κ, _, L, Q, card, ⟨hL, hQ, cross⟩, eq⟩ := h
  refine ⟨κ × b, inferInstance, fun x ω => .of fun r c => ∑ g, C x.1 r.2 c.2 g * L x.2 ω.2 (r.1, g) c.1,
    fun x ω => .of fun c j => if c.2 = j.2.2 then Q x.2 ω.2 c.1 (j.1, j.2.1) else 0, by simpa using Nat.mul_le_mul_right _ card,
    ⟨fun ω => .entries fun i c => ?_, fun ω => .entries fun c j => ?_, fun ω ω' i c j => ?_⟩, fun x ω => ?_⟩
  iterate 3 apply known_prod <;> simp only [of_apply, mul_ite, mul_zero, Finset.sum_mul, mul_assoc] <;> affine
  ext i j
  simp only [spread_apply, eq, Matrix.mul_apply, of_apply, Fintype.sum_prod_type, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

open scoped Kronecker in
/-- The paper's `W ⊗ I`. -/
def timesOne [DecidableEq b] (W : Matrix (B × w) (B × m) F2) : Matrix (B × w × b) (B × m × b) F2 :=
  reindex (.prodAssoc B w b) (.prodAssoc B m b) (W ⊗ₖ 1)

theorem timesOne_known [DecidableEq b] {W : π.Ω → Matrix (B × w) (B × m) F2} (hW : AffineIn π.view W) :
    AffineIn π.view fun x => timesOne (b := b) (W x) := by
  unfold timesOne
  affine

variable [Fintype B] [Fintype b] [Fintype w]

theorem mul_timesOne_apply [DecidableEq b] (F : Matrix R (B × w × b) F2) (W : Matrix (B × w) (B × m) F2) (i j) :
    (F * timesOne (b := b) W) i j = ∑ u, ∑ c, F i (u, c, j.2.2) * W (u, c) (j.1, j.2.1) := by
  simp [timesOne, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]

/-- **The point of the stage.** A grid of codewords, times `W ⊗ I`, is a public function of one smaller matrix `X`. -/
theorem exists_spread [DecidableEq b] {Γ : Fin K → Matrix p (w × b) F2} {T : Matrix (B × p) (B × w × b) F2}
    (mem : ∀ u, blocks T u ∈ code Γ) (W : Matrix (B × w) (B × m) F2) :
    ∃ X, T * timesOne (b := b) W = spread (fun i β (g : Fin K × w) => Γ g.1 i (g.2, β)) X := by
  choose s hs using fun u => mem_code.1 (mem u)
  refine ⟨.of fun r c => ∑ u, s (r.1, u) r.2.1 * W (u, r.2.2) c, Matrix.ext fun i j => ?_⟩
  have entry (u c) : T i (u, c) = ∑ f, s (i.1, u) f * Γ f i.2 c :=
    (congrFun₂ (hs (i.1, u)) i.2 c).symm.trans (Matrix.sum_apply _ _ _ _)
  simp only [mul_timesOne_apply, entry, spread_apply, of_apply, Fintype.sum_prod_type_right, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun c _ => Finset.sum_comm.trans ?_)
  exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun u _ => by ring

variable [Fintype H] [Fintype H'] [Fintype H₀] [Fintype m] [Fintype m'] [Fintype p] [Fintype p']

/-- **Flattening** turns `b` rows into one, and the noise `F W` into `F (W ⊗ I)` with a flattened `F`, which is still uniform. -/
theorem Tests.HasUniformLeftPad.flatten [DecidableEq b] (wide : 𝒟.HasUniformLeftPad ε ((B × p) × b) (B × w) (B × m) K) :
    ∃ (π : PublicPart) (α : π.Ω → Fin K → Matrix (B × p) (B × m × b) F2) (Ω : Type) (μ : Law Ω) (s : Ω → Fin K → F2)
      (W : π.Ω → Ω → Matrix (B × w) (B × m) F2), AffineIn π.view α ∧ (∀ ω, AffineIn π.view fun x => W x ω) ∧
      𝒟.Fools ε π (μ.prod (unif (Matrix (B × p) (B × w × b) F2)))
        fun x (ω, F) => codeword (α x) (s ω) + F * timesOne (b := b) (W x ω) := by
  obtain ⟨π, P, Ω, μ, W, T, hP, hW, fools, mem⟩ := wide
  let flat : Matrix ((B × p) × b) (B × m) F2 →+ Matrix (B × p) (B × m × b) F2 :=
    .mk' (fun T => .of fun r c => T (r, c.2.2) (c.1, c.2.1)) fun _ _ => rfl
  have fresh := (fools.fresh_secret hP mem).image flat fun T => ⟨.of fun r c => T r.1 (c.1, c.2, r.2), rfl⟩
  rw [← law_of_onto (W := Matrix ((B × p) × b) (B × w) F2)
    (fun F : Matrix (B × p) (B × w × b) F2 => .of fun r c => F r.1 (c.1, c.2, r.2))
    fun F => ⟨.of fun r c => F (r, c.2.2) (c.1, c.2.1), rfl⟩] at fresh
  refine ⟨π, fun x f => flat (P x f), _, (unif (Fin K → F2)).prod μ, Prod.fst, fun x ω => W x ω.2, by affine, fun ω => hW ω.2,
    Pseudorandom.of_eq fresh ?_⟩
  same_law x s ω F
  rw [map_add, map_codeword]
  refine congrArg (fun y => (_, _ + y)) (Matrix.ext fun i j => (mul_timesOne_apply F (W x ω) i j).trans ?_)
  exact (Fintype.sum_prod_type fun c : B × w => F i (c.1, c.2, j.2.2) * W x ω c (j.1, j.2.1)).symm

/-- **Lemma 16.5.** The blow-up of the pad `thin` is substituted for the flattened left factor. -/
theorem Tests.HasUniformLeftPad.round {Cl : Type} [Fintype Cl] (wide : 𝒟.HasUniformLeftPad ε ((B × p) × b) (B × w) (B × m) K)
    (thin : 𝒟.HasPublicPad ε' p (w × b) K' r) (tiling : Tiling B B Cl) :
    ∃ (π : PublicPart) (α : π.Ω → Fin K → Matrix (B × p) (B × m × b) F2) (C : π.Ω → p → b → Fin K' × w → F2),
      AffineIn π.view α ∧ AffineIn π.view C ∧ 𝒟.PublicPad ((Fintype.card B * Fintype.card B : ℕ) * ε' + ε) π
        (fun x => {T | ∃ s X, T = codeword (α x) s + spread (C x) X}) (Fintype.card Cl * r) := by
  classical
  obtain ⟨π, α, Ω, μ, s, W, hα, hW, flat⟩ := wide.flatten
  obtain ⟨π', Γ, hΓ, thin⟩ := thin
  obtain ⟨Ω', μ', T', E', fools', rank, mem'⟩ := thin.blowUp hΓ tiling
  refine ⟨π.prod π', fun x => α x.1, fun x i β g => Γ x.2 g.1 i (g.2, β), by biaffine, by biaffine, _, _, _, _,
    flat.subst fools', rank.mul (fun x ω => timesOne (W x ω)) fun ω => timesOne_known (hW ω), fun x ω => ⟨s ω.1, ?_⟩⟩
  refine (exists_spread (mem' x.2 ω.2) (W x.1 ω.1)).imp fun X eq => ?_
  dsimp only
  rw [add_assoc, ← Matrix.add_mul, eq]

/-- The paper's `α[U] = ∑ f, U f ⊗ α f`. -/
def gridCodeword (α : Fin K → Matrix (B × p) (B × m) F2) (U : Fin K → Matrix H₀ H₀ F2) :
    Matrix ((H₀ × B) × p) ((H₀ × B) × m) F2 := .of fun r c => ∑ f, U f r.1.1 c.1.1 * α f (r.1.2, r.2) (c.1.2, c.2)

/-- The blow-up of a stage has the same form, because `spread` acts on each block separately (equation 16.3). -/
theorem Tests.PublicPad.blowUp_stage {Cl : Type} [Fintype Cl] {α : π.Ω → Fin K → Matrix (B × p) (B × m × b) F2}
    {C : π.Ω → p → b → p' → F2} (pad : 𝒟.PublicPad ε π (fun x => {T | ∃ s X, T = codeword (α x) s + spread (C x) X}) r)
    (hα : AffineIn π.view α) (hC : AffineIn π.view C) (tiling : Tiling H₀ H₀ Cl) :
    𝒟.PublicPad ((Fintype.card H₀ * Fintype.card H₀ : ℕ) * ε) π
      (fun x => {T | ∃ (U : Fin K → Matrix H₀ H₀ F2) (X : _), T = gridCodeword (α x) U + spread (C x) X})
      (Fintype.card Cl * r) := by
  classical
  let Λ (x : π.Ω) : (Fin K → F2) × Matrix (B × p') (B × m) F2 →+ Matrix (B × p) (B × m × b) F2 :=
    .mk' (fun y => codeword (α x) y.1 + spread (C x) y.2) fun _ _ => by
      simp only [Prod.fst_add, Prod.snd_add, codeword_add, map_add]; abel
  have coded : 𝒟.PublicPad ε π (codes fun x y => Λ x y) r :=
    pad.mono le_rfl fun x T ⟨s, X, h⟩ => (h ▸ self_mem_code (fun y => Λ x y) (s, X) : T ∈ _)
  have grid := coded.blowUp (.pi fun y => .add (hα.additive (codeword · y.1) fun _ _ => codeword_add_left _ _ _)
    (spread_known hC y.2)) tiling
  refine grid.submatrix le_rfl le_rfl (Equiv.prodAssoc _ _ _).toEmbedding (Equiv.prodAssoc _ _ _).toEmbedding fun x T hT => ?_
  have each (u) : ∃ y, Λ x y = blocks T u := (hT u).elim fun s hs => ⟨codeword id s, (map_codeword _ _ _).trans hs⟩
  choose y hy using each
  refine ⟨fun f u u' => (y (u, u')).1 f, .of fun r c => (y (r.1.1, c.1.1)).2 (r.1.2, r.2) (c.1.2, c.2), Matrix.ext fun r c => ?_⟩
  refine (congrFun₂ (hy (r.1.1, c.1.1)) (r.1.2, r.2) (c.1.2, c.2)).symm.trans ?_
  simp only [Λ, AddMonoidHom.mk'_apply, Matrix.add_apply, codeword, Matrix.sum_apply]
  rfl

/-- The conclusion of Lemma 16.6: a pad of rank `r` on an `H × H` grid of `p × m` blocks, whose codewords are sums of `n`
forms. -/
def Tests.HasGridPad (𝒟 : Tests) (ε : ℝ) (H p m : Type) [Fintype H] [Fintype p] [Fintype m] (r n : ℕ)
    (shape : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∃ (π : PublicPart) (𝒮 : π.Ω → Set (p × m → Matrix H H F2)), π.Expands shape n 𝒮 ∧
    𝒟.PublicPad ε π (fun x => {T | members T ∈ 𝒮 x}) r

namespace Tests.HasGridPad

/-- At the last stage, the public matrices are the matrix units. -/
theorem of_entries (h : shape (Fintype.card H) (Fintype.card (p × m)) (Fintype.card H)) : 𝒟.HasGridPad 0 H p m r 1 shape := by
  classical
  refine ⟨.uniform F2, fun _ => Set.univ, .single ⟨p × m, H, H, Unit, Unit, (Equiv.prodPUnit H).symm, (Equiv.prodPUnit H).symm,
      fun _ f j _ _ => if f = j then 1 else 0, fun _ _ _ _ => .const _⟩ h fun _ T _ => ⟨T, ?_⟩,
    _, unif _, fun _ T => T, _, Pseudorandom.of_uniform _ _ fun _ _ => rfl, .zero, fun _ _ => trivial⟩
  ext j u u'
  change _ = ∑ f, T f u u' * if f = j then 1 else 0
  simp

/-- Deleting rows and columns from every block. -/
theorem mono (h : 𝒟.HasGridPad ε H p m r n shape) (hε : ε ≤ ε') (side : Fintype.card H' = Fintype.card H)
    (rows : Fintype.card p' ≤ Fintype.card p) (columns : Fintype.card m' ≤ Fintype.card m) (rank : r ≤ r') :
    𝒟.HasGridPad ε' H' p' m' r' n shape := by
  classical
  obtain ⟨π, 𝒮, expands, pad⟩ := h
  have e := Fintype.equivOfCardEq side
  obtain ⟨row⟩ := Function.Embedding.nonempty_of_card_le rows
  obtain ⟨column⟩ := Function.Embedding.nonempty_of_card_le columns
  have renamed : π.Expands shape n fun x => {T : p × m → Matrix H' H' F2 | (fun j => (T j).submatrix e.symm e.symm) ∈ 𝒮 x} :=
    expands.grid (H := Unit) (H' := Unit) (e.trans (Equiv.punitProd H).symm) (e.trans (Equiv.punitProd H).symm) (by simp)
      fun _ _ h _ _ => h
  refine ⟨π, fun x => {T' | ∃ T : p × m → Matrix H' H' F2, (fun j => (T j).submatrix e.symm e.symm) ∈ 𝒮 x ∧
      ∀ j, T' j = T (row j.1, column j.2)},
    renamed.recombine id (fun _ j' j => if (row j'.1, column j'.2) = j then 1 else 0) (fun f hf _ _ => hf.additive _ (mul_add _))
      fun x T' ⟨T, hT, eq⟩ => ⟨T, hT, by simp [eq]⟩,
    pad.submatrix hε rank (e.toEmbedding.prodMap row) (e.toEmbedding.prodMap column) fun x T hT =>
      ⟨fun j => (members T j).submatrix e e, by simpa using hT, fun _ => rfl⟩⟩

/-- **The induction step of Lemma 16.6.** The stage is blown up, and the later stages are substituted for its smaller matrix. -/
theorem stage {Cl Cl' : Type} [Fintype Cl] [Fintype Cl'] (later : 𝒟.HasGridPad ε'' (H₀ × B) (Fin K' × w) m r' n shape)
    (wide : 𝒟.HasUniformLeftPad ε ((B × p) × b) (B × w) (B × m) K) (thin : 𝒟.HasPublicPad ε' p (w × b) K' r)
    (tiling : Tiling B B Cl) (tiling' : Tiling H₀ H₀ Cl') (new : shape (Fintype.card H₀) K (Fintype.card H₀)) :
    𝒟.HasGridPad (ε'' + (Fintype.card H₀ * Fintype.card H₀ : ℕ) * ((Fintype.card B * Fintype.card B : ℕ) * ε' + ε))
      (H₀ × B) p (m × b) (Fintype.card Cl' * (Fintype.card Cl * r) + r' * Fintype.card b) (n + 1) shape := by
  classical
  obtain ⟨π, α, C, hα, hC, round⟩ := wide.round thin tiling
  obtain ⟨π', 𝒮, expands, Ω', μ', T', E', fools', rank', mem'⟩ := later
  obtain ⟨Ω, μ, T, E, fools, rank, mem⟩ := round.blowUp_stage hα hC tiling'
  choose U X eq using mem
  have fresh := fools.fresh (fun x => spread (C x)) (fun x ω => gridCodeword (α x) (U x ω) + E x ω) (spread_known hC)
    fun x ω => ⟨X x ω, by rw [add_left_comm, eq, add_add_cancel_left]⟩
  -- The first form is the codeword of this stage. The others are those of the later stages, with their members recombined.
  refine ⟨π.prod π',
    fun x => {T | ∃ U X, members X ∈ 𝒮 x.2 ∧ T = members (gridCodeword (α x.1) U) + members (spread (C x.1) X)},
    ⟨⟨Fin K, H₀, H₀, B, B, .refl _, .refl _, fun x f j u u' => α x.1 f (u, j.1) (u', j.2),
      fun _ _ _ _ => by biaffine⟩, by simpa [KroneckerForm.Has] using new,
      fun x => {T | ∃ X, members X ∈ 𝒮 x.2 ∧ T = members (spread (C x.1) X)}, ?_,
      fun x T ⟨U, X, hX, eq⟩ => ⟨U, _, ⟨X, hX, rfl⟩, eq⟩⟩,
    _, _, _, _, fresh.subst fools', rank.fst.add (rank'.spread hC), fun x ω => ⟨U x.1 ω.1, _, mem' x.2 ω.2, ?_⟩⟩
  · refine expands.recombine Prod.snd (fun x j' j => if j.2 = j'.2.1 then C x.1 j'.1 j'.2.2 j.1 else 0)
      (fun f hf _ _ => by biaffine) fun x T ⟨X, hX, eq⟩ => ⟨_, hX, fun j u u' => ?_⟩
    rw [eq, Fintype.sum_prod_type]
    simp [members_apply, spread_apply]
  · simp only [map_add]
    cancel_pairs

end Tests.HasGridPad

end PlainMinRank
