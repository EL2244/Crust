import PlainMinRank.Region.PublicPad

/-!
# Large families in terms of smaller ones (Section 15.1)

A *form* is a public linear map `U ↦ (∑ f, U f ⊗ B f j)ⱼ`. It preserves compression families, so a pad for `U` can be
substituted into it. A public set of families *expands* into `n` forms if each of its elements is a sum of `n` values, one of
each form.
-/

noncomputable section
namespace PlainMinRank
open Complexity Matrix

/-- A map `U ↦ (∑ f, U f ⊗ B f j)ⱼ` from `F`-families of `R₀ × C₀` matrices to `J`-families of `R × C` matrices. -/
structure KroneckerForm (π : PublicPart) (J R C : Type) where
  (F R₀ C₀ R₁ C₁ : Type)
  [members : Fintype F]
  [rows : Fintype R₀]
  [columns : Fintype C₀]
  [height : Fintype R₁]
  [width : Fintype C₁]
  row : R ≃ R₀ × R₁
  column : C ≃ C₀ × C₁
  B : π.Ω → F → J → R₁ → C₁ → F2
  known : ∀ f j r c, AffineIn π.view fun x => B x f j r c

attribute [instance] KroneckerForm.members KroneckerForm.rows KroneckerForm.columns KroneckerForm.height KroneckerForm.width

variable {ι G J J' M R R' C C' H H' : Type} {π π' : PublicPart} {n : ℕ} {shape shape' : ℕ → ℕ → ℕ → Prop}

namespace KroneckerForm
variable (t : KroneckerForm π J R C)

def map (x : π.Ω) : (t.F → Matrix t.R₀ t.C₀ F2) →+ (J → Matrix R C F2) :=
  .mk' (fun U j => .of fun r c => ∑ f, U f (t.row r).1 (t.column c).1 * t.B x f j (t.row r).2 (t.column c).2) fun _ _ => by
    ext; simp [add_mul, Finset.sum_add_distrib]

theorem map_apply (x U j r c) :
    t.map x U j r c = ∑ f, U f (t.row r).1 (t.column c).1 * t.B x f j (t.row r).2 (t.column c).2 := rfl

theorem map_known (U) : AffineIn π.view fun x => t.map x U :=
  .pi fun _ => .entries fun _ _ => .sum _ fun _ => (t.known _ _ _ _).additive _ (mul_add _)

/-- The numbers of rows, members and columns of the smaller family satisfy `shape`. -/
def Has (shape : ℕ → ℕ → ℕ → Prop) : Prop := shape (Fintype.card t.R₀) (Fintype.card t.F) (Fintype.card t.C₀)

open scoped Kronecker in
/-- The support matrices of the image do not depend on the public part. -/
theorem map_mem_compression {a w : ℕ} {E : ι → t.F → Matrix t.R₀ t.C₀ F2} (h : (fun p : ι × t.F => E p.1 p.2) ∈ compression a w) :
    (fun p : (π.Ω × ι) × J => t.map p.1.1 (E p.1.2) p.2) ∈ compression (a * Fintype.card t.R₁) (w * Fintype.card t.C₁) := by
  classical
  obtain ⟨L, Q, Y, X, h⟩ := h
  let B (p : (π.Ω × ι) × J) (f : t.F) := Matrix.of (t.B p.1.1 f p.2)
  have := mem_compression (a := a * Fintype.card t.R₁) (w := w * Fintype.card t.C₁) (E := fun p => ∑ f, E p.1.2 f ⊗ₖ B p f)
    (L ⊗ₖ (1 : Matrix t.R₁ t.R₁ F2)) (fun p : (π.Ω × ι) × J => ∑ f, Q (p.1.2, f) ⊗ₖ B p f) (fun p => ∑ f, Y (p.1.2, f) ⊗ₖ B p f)
    (X ⊗ₖ (1 : Matrix t.C₁ t.C₁ F2)) (by simp) (by simp) fun p => by
      simp only [fun f => h (p.1.2, f), add_kronecker, Finset.sum_add_distrib, Matrix.mul_sum, Matrix.sum_mul,
        ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  convert submatrix_mem_compression this id t.row t.column using 1
  ext p r c
  simp only [map_apply, submatrix_apply, Matrix.sum_apply]
  rfl

/-- Any public list is such a map, from a family of `1 × 1` matrices. -/
theorem exists_of_list [Fintype ι] [Fintype R] [Fintype C] (P : π.Ω → ι → J → Matrix R C F2) (hP : AffineIn π.view P)
    (h : shape 1 (Fintype.card ι) 1) : ∃ t : KroneckerForm π J R C, t.Has shape ∧ ∀ x s, ∃ U, codeword (P x) s = t.map x U :=
  ⟨⟨ι, Unit, Unit, R, C, (Equiv.punitProd R).symm, (Equiv.punitProd C).symm, fun x f j r c => P x f j r c, by affine⟩, h,
    fun x s => ⟨fun f _ _ => s f, by ext j r c; simp only [codeword, Finset.sum_apply, Matrix.sum_apply]; rfl⟩⟩

end KroneckerForm

/-- Every family in `𝒮` is a sum of the values of `n` fixed forms, whose arguments have the given shape. -/
def PublicPart.Expands (π : PublicPart) (shape : ℕ → ℕ → ℕ → Prop) : ℕ → (π.Ω → Set (J → Matrix R C F2)) → Prop
  | 0, 𝒮 => ∀ x, ∀ T ∈ 𝒮 x, T = 0
  | n + 1, 𝒮 => ∃ t : KroneckerForm π J R C, t.Has shape ∧ ∃ rest, π.Expands shape n rest ∧
      ∀ x, ∀ T ∈ 𝒮 x, ∃ U, ∃ T' ∈ rest x, T = t.map x U + T'

namespace PublicPart.Expands
variable {𝒮 : π.Ω → Set (J → Matrix R C F2)}

/-- The values of a single form. -/
theorem single (t : KroneckerForm π J R C) (ht : t.Has shape) (values : ∀ x, ∀ T ∈ 𝒮 x, ∃ U, T = t.map x U) :
    π.Expands shape 1 𝒮 :=
  ⟨t, ht, fun _ => {T | T = 0}, fun _ _ h => h, fun x T hT => (values x T hT).imp fun _ h => ⟨0, rfl, by rw [add_zero, h]⟩⟩

/-- A linear operation on several families preserves expansions if it preserves forms. -/
theorem transport {𝒮' : π'.Ω → Set (J' → Matrix R' C' F2)} (h : π.Expands shape n 𝒮) (e : π'.Ω → π.Ω)
    (Φ : π'.Ω → (G → J → Matrix R C F2) →+ (J' → Matrix R' C' F2))
    (sub : ∀ x, ∀ T' ∈ 𝒮' x, ∃ T, (∀ g, T g ∈ 𝒮 (e x)) ∧ T' = Φ x T)
    (forms : ∀ t : KroneckerForm π J R C, t.Has shape → ∃ t' : KroneckerForm π' J' R' C', t'.Has shape' ∧
      ∀ x (U : G → _), ∃ U', Φ x (fun g => t.map (e x) (U g)) = t'.map x U') : π'.Expands shape' n 𝒮' := by
  induction n generalizing 𝒮 𝒮' with
  | zero =>
    intro x T' hT'
    obtain ⟨T, hT, rfl⟩ := sub x T' hT'
    rw [show T = 0 from funext fun g => h _ _ (hT g), map_zero]
  | succ n ih =>
    obtain ⟨t, ht, rest, expands, split⟩ := h
    obtain ⟨t', ht', eq⟩ := forms t ht
    refine ⟨t', ht', fun x => {T' | ∃ T : G → J → Matrix R C F2, (∀ g, T g ∈ rest (e x)) ∧ T' = Φ x T},
      ih expands fun _ _ h => h, fun x T' hT' => ?_⟩
    obtain ⟨T, hT, rfl⟩ := sub x T' hT'
    choose U T₁ mem sum using fun g => split _ _ (hT g)
    obtain ⟨U', hU'⟩ := eq x U
    exact ⟨U', _, ⟨T₁, mem, rfl⟩, by rw [← hU', ← map_add]; exact congrArg _ (funext sum)⟩

/-- Public linear combinations of the members. -/
theorem recombine [Fintype J] {𝒮' : π'.Ω → Set (J' → Matrix R C F2)} (h : π.Expands shape n 𝒮) (e : π'.Ω → π.Ω)
    (c : π'.Ω → J' → J → F2) (known : ∀ f, AffineIn π.view f → ∀ j' j, AffineIn π'.view fun x => c x j' j * f (e x))
    (sub : ∀ x, ∀ T' ∈ 𝒮' x, ∃ T ∈ 𝒮 (e x), ∀ j' r k, T' j' r k = ∑ j, c x j' j * T j r k) : π'.Expands shape n 𝒮' := by
  refine h.transport (G := Unit) e (fun x => .mk' (fun T j' => .of fun r k => ∑ j, c x j' j * T () j r k) fun _ _ => by
    ext; simp [mul_add, Finset.sum_add_distrib]) (fun x T' hT' => ?_) fun t ht =>
    ⟨{ t with B := fun x f j' r k => ∑ j, c x j' j * t.B (e x) f j r k
              known := fun _ _ _ _ => .sum _ fun _ => known _ (t.known _ _ _ _) _ _ }, ht, fun x U => ⟨U (), ?_⟩⟩
  · obtain ⟨T, hT, eq⟩ := sub x T' hT'
    exact ⟨fun _ => T, fun _ => hT, funext fun j => Matrix.ext (eq j)⟩
  · ext j' r k
    change ∑ j, c x j' j * t.map (e x) (U ()) j r k = _
    simp only [KroneckerForm.map_apply, Finset.mul_sum, mul_left_comm (c x j' _)]
    exact Finset.sum_comm

/-- More public information. -/
theorem comap [Fintype J] (h : π.Expands shape n 𝒮) (e : π'.Ω → π.Ω)
    (known : ∀ f : π.Ω → F2, AffineIn π.view f → AffineIn π'.view fun x => f (e x)) : π'.Expands shape n fun x => 𝒮 (e x) := by
  classical
  exact h.recombine e (fun _ j' j => if j' = j then 1 else 0) (fun f hf _ _ => (known f hf).additive _ (mul_add _))
    fun x T hT => ⟨T, hT, by simp⟩

/-- Members side by side. -/
theorem widen [Fintype M] {𝒮' : π.Ω → Set (J' → Matrix R (C × M) F2)} (h : π.Expands shape n 𝒮) (member : J' → M → J)
    (sub : ∀ x, ∀ T' ∈ 𝒮' x, ∃ T ∈ 𝒮 x, ∀ j r k, T' j r k = T (member j k.2) r k.1) : π.Expands shape n 𝒮' :=
  h.transport (G := Unit) id (fun _ => .mk' (fun T j => .of fun r k => T () (member j k.2) r k.1) fun _ _ => rfl)
    (fun x T' hT' => (sub x T' hT').elim fun T h => ⟨fun _ => T, fun _ => h.1, funext fun j => Matrix.ext (h.2 j)⟩) fun t ht =>
    ⟨⟨t.F, t.R₀, t.C₀, t.R₁, t.C₁ × M, t.row, (t.column.prodCongr (.refl M)).trans (Equiv.prodAssoc _ _ _),
      fun x f j r k => t.B x f (member j k.2) r k.1, fun _ _ _ _ => t.known _ _ _ _⟩, ht, fun _ U => ⟨U (), rfl⟩⟩

/-- A grid of families from `𝒮`. -/
theorem grid [Fintype H] [Fintype H'] {𝒮' : π.Ω → Set (J → Matrix R' C' F2)} (h : π.Expands shape n 𝒮) (row : R' ≃ H × R)
    (column : C' ≃ H' × C) (larger : ∀ r k c, shape r k c → shape' (Fintype.card H * r) k (Fintype.card H' * c))
    (sub : ∀ x, ∀ T ∈ 𝒮' x, ∀ u u', (fun j => .of fun r c => T j (row.symm (u, r)) (column.symm (u', c))) ∈ 𝒮 x) :
    π.Expands shape' n 𝒮' :=
  h.transport (G := H × H') id
    (fun _ => .mk' (fun T j => .of fun r c => T ((row r).1, (column c).1) j (row r).2 (column c).2) fun _ _ => rfl)
    (fun x T hT => ⟨_, fun u => sub x T hT u.1 u.2, funext fun j => Matrix.ext fun r c =>
      congrArg₂ (T j) (row.symm_apply_apply r).symm (column.symm_apply_apply c).symm⟩) fun t ht =>
    ⟨⟨t.F, H × t.R₀, H' × t.C₀, t.R₁, t.C₁, row.trans (((Equiv.refl H).prodCongr t.row).trans (Equiv.prodAssoc _ _ _).symm),
      column.trans (((Equiv.refl H').prodCongr t.column).trans (Equiv.prodAssoc _ _ _).symm), t.B, t.known⟩,
      by simpa [KroneckerForm.Has] using larger _ _ _ ht, fun _ U => ⟨fun f r c => U (r.1, c.1) f r.2 c.2, rfl⟩⟩

/-- The sums of the values of the forms are a public code. -/
theorem exists_list (h : π.Expands shape n 𝒮) : ∃ (ι : Type) (_ : Fintype ι) (P : π.Ω → ι → J → Matrix R C F2),
    AffineIn π.view P ∧ (∀ x, ∀ T ∈ 𝒮 x, T ∈ code (P x)) ∧ π.Expands shape n (codes P) := by
  classical
  induction n generalizing 𝒮 with
  | zero => exact ⟨Empty, inferInstance, fun _ => 0, .const _, fun x T hT => h x T hT ▸ zero_mem _,
      fun _ _ ⟨s, hs⟩ => hs ▸ codeword_zero_left s⟩
  | succ n ih =>
    obtain ⟨t, ht, rest, expands, split⟩ := h
    obtain ⟨ι, _, P, hP, sub, expands⟩ := ih expands
    refine ⟨_, inferInstance, fun x => Sum.elim (fun U => t.map x U) (P x), (AffineIn.pi t.map_known).sumElim hP,
      fun x T hT => ?_, t, ht, _, expands, ?_⟩
    · obtain ⟨U, T', mem, rfl⟩ := split x T hT
      have each := self_mem_code (Sum.elim (fun U => t.map x U) (P x))
      exact add_mem (each (.inl U)) (code_le (fun k => each (.inr k)) (sub x T' mem))
    · rintro x _ ⟨s, rfl⟩
      exact ⟨codeword id fun U => s (.inl U), _, codeword_mem _ _, by rw [codeword_sumElim, map_codeword]; rfl⟩

end PublicPart.Expands

end PlainMinRank
