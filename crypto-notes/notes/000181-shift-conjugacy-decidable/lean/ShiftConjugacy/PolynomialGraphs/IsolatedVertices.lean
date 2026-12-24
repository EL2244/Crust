import ShiftConjugacy.PolynomialGraphs.Presentations
/-!
Adding isolated vertices, N ↦ N ⊕ I, and renumbering the vertices. Both are done by one operation, `pad e N`, where the
injection `e` says where the old vertices go. It respects products and inverses, and takes words to words and graphs to
graphs.
-/
namespace ShiftConjugacy
open PowerSeries Matrix Finset Filter
noncomputable section
variable {ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]

/-- The matrix of an injection. -/
def inclusion (e : ι ↪ κ) : Matrix κ ι Series := of fun k i => if e i = k then 1 else 0

/-- Extension of a vector by 0. -/
def padVec (e : ι ↪ κ) (a : ι → Series) : κ → Series := inclusion e *ᵥ a

/-- Adds isolated vertices and renumbers: N ⊕ I, with the old vertices placed by `e`. -/
def pad (e : ι ↪ κ) (N : SeriesMatrix ι) : SeriesMatrix κ := 1 + inclusion e * (N - 1) * (inclusion e)ᵀ

section pad
variable (e : ι ↪ κ) (N M : SeriesMatrix ι) (a b : ι → Series)

theorem in_or_out (k : κ) : (∃ i, e i = k) ∨ ∀ i, e i ≠ k := by rw [← not_exists]; exact em _

theorem inclusion_cancel : (inclusion e)ᵀ * inclusion e = 1 := by
  refine Matrix.ext fun i j => ?_
  simp [inclusion, Matrix.mul_apply, Matrix.one_apply]

theorem inclusion_trans (f : κ ↪ μ) : inclusion (e.trans f) = inclusion f * inclusion e := by
  refine Matrix.ext fun i j => ?_
  simp [inclusion, Matrix.mul_apply]

@[simp] theorem padVec_apply (i : ι) : padVec e a (e i) = a i := by simp [padVec, inclusion, mulVec, dotProduct]

theorem padVec_out {k : κ} (h : ∀ i, e i ≠ k) : padVec e a k = 0 := by simp [padVec, inclusion, mulVec, dotProduct, h]

@[simp] theorem pad_apply (i j : ι) : pad e N (e i) (e j) = N i j := by
  simp [pad, inclusion, Matrix.mul_apply, Matrix.one_apply]

theorem pad_out_left {k : κ} (h : ∀ i, e i ≠ k) (l : κ) : pad e N k l = (1 : SeriesMatrix κ) k l := by
  simp [pad, inclusion, Matrix.mul_apply, h]

theorem pad_out_right {l : κ} (h : ∀ i, e i ≠ l) (k : κ) : pad e N k l = (1 : SeriesMatrix κ) k l := by
  simp [pad, inclusion, Matrix.mul_apply, h]

theorem pad_cases (k l : κ) : (∃ i j, e i = k ∧ e j = l) ∨ ∀ N, pad e N k l = (1 : SeriesMatrix κ) k l := by
  rcases in_or_out e k with ⟨i, hi⟩ | h
  · rcases in_or_out e l with ⟨j, hj⟩ | h
    · exact .inl ⟨i, j, hi, hj⟩
    · exact .inr fun N => pad_out_right e N h k
  · exact .inr fun N => pad_out_left e N h l

theorem pad_eq {M : SeriesMatrix κ} (h : ∀ i j, M (e i) (e j) = N i j)
    (h' : ∀ k, (∀ i, e i ≠ k) → ∀ l, M k l = (1 : SeriesMatrix κ) k l ∧ M l k = (1 : SeriesMatrix κ) l k) :
    pad e N = M := by
  refine Matrix.ext fun k l => ?_
  rcases in_or_out e k with ⟨i, rfl⟩ | hk
  · rcases in_or_out e l with ⟨j, rfl⟩ | hl
    · rw [h, pad_apply]
    · rw [pad_out_right e N hl, (h' l hl _).2]
  · rw [pad_out_left e N hk, (h' k hk _).1]

theorem one_sub_pad (i j : ι) : (1 - pad e N) (e i) (e j) = (1 - N) i j := by simp [Matrix.one_apply]

@[simp] theorem pad_one : pad e 1 = 1 := by simp [pad]

theorem pad_mul_inclusion : pad e N * inclusion e = inclusion e * N := by
  rw [pad, Matrix.add_mul, Matrix.mul_assoc, inclusion_cancel]; simp [Matrix.mul_sub]

theorem pad_mul : pad e (N * M) = pad e N * pad e M := by
  conv_rhs => rw [pad.eq_1 e M, mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, pad_mul_inclusion]
  simp only [pad, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]; abel

theorem pad_transpose : pad e Nᵀ = (pad e N)ᵀ := by simp [pad, Matrix.mul_assoc]

theorem pad_pad (f : κ ↪ μ) : pad f (pad e N) = pad (e.trans f) N := by simp [pad, inclusion_trans, Matrix.mul_assoc]

theorem pad_equiv (e : ι ≃ κ) : pad e.toEmbedding N = N.submatrix e.symm e.symm :=
  pad_eq _ _ (by simp) fun k h => absurd (by simp) (h (e.symm k))

@[simp] theorem pad_refl : pad (.refl ι) N = N := pad_equiv N (.refl ι)

theorem pad_inl : pad (.inl : ι ↪ ι ⊕ κ) N = fromBlocks N 0 0 1 :=
  pad_eq _ _ (fun _ _ => rfl) (by rintro (k | k) h (l | l) <;> first | exact absurd rfl (h k) | simp [Matrix.one_apply])

theorem pad_inr : pad (.inr : ι ↪ κ ⊕ ι) N = fromBlocks 1 0 0 N :=
  pad_eq _ _ (fun _ _ => rfl) (by rintro (k | k) h (l | l) <;> first | exact absurd rfl (h k) | simp [Matrix.one_apply])

theorem pad_letter (i j : ι) (z : Series) : pad e (𝐞 i j z) = 𝐞 (e i) (e j) z :=
  pad_eq _ _ (by simp [letter_apply]) fun k h l => by simp [letter_apply, h, Matrix.one_apply]

theorem padVec_padVec (f : κ ↪ μ) : padVec f (padVec e a) = padVec (e.trans f) a := by simp [padVec, inclusion_trans]

theorem padVec_sub : padVec e (a - b) = padVec e a - padVec e b := mulVec_sub _ _ _

theorem padVec_smul (z : Series) : padVec e (z • a) = z • padVec e a := mulVec_smul _ _ _

theorem padVec_single (i : ι) (z : Series) : padVec e (Pi.single i z) = Pi.single (e i) z := funext fun k => by
  rcases in_or_out e k with ⟨j, rfl⟩ | h
  · simp [Pi.single_apply]
  · rw [padVec_out e _ h, Pi.single_eq_of_ne (h i).symm]

theorem pad_mulVec : pad e N *ᵥ padVec e b = padVec e (N *ᵥ b) := by simp [padVec, pad_mul_inclusion]

theorem vecMul_pad : padVec e a ᵥ* pad e N = padVec e (a ᵥ* N) := by
  rw [← mulVec_transpose, ← pad_transpose, pad_mulVec, mulVec_transpose]

theorem padVec_dot : padVec e a ⬝ᵥ padVec e b = a ⬝ᵥ b := by
  rw [padVec, padVec, dotProduct_mulVec, vecMul_mulVec, inclusion_cancel, vecMul_one]

theorem pad_add_vecMulVec : pad e (N + vecMulVec b a) = pad e N + vecMulVec (padVec e b) (padVec e a) :=
  pad_eq _ _ (by simp [vecMulVec_apply]) fun k h l => by
    simp [vecMulVec_apply, padVec_out e _ h, pad_out_left e _ h, pad_out_right e _ h]

end pad

/-! ## What padding preserves -/

variable {N P : SeriesMatrix ι}

theorem pad_inv (h : IsUnit N.det) (e : ι ↪ κ) : (pad e N)⁻¹ = pad e N⁻¹ :=
  inv_eq_right_inv (by rw [← pad_mul, mul_nonsing_inv _ h, pad_one])

theorem pad_unit (h : IsUnit N.det) (e : ι ↪ κ) : IsUnit (pad e N).det :=
  isUnit_det_of_right_inverse (B := pad e N⁻¹) (by rw [← pad_mul, mul_nonsing_inv _ h, pad_one])

theorem matrixIn_inclusion {T : Subring Series} (e : ι ↪ κ) : MatrixIn T (inclusion e) :=
  fun _ _ => ite_mem' (one_mem _) (zero_mem _)

theorem VectorIn.padVec {T : Subring Series} {a : ι → Series} (h : VectorIn T a) (e : ι ↪ κ) :
    VectorIn T (padVec e a) :=
  (matrixIn_inclusion e).mulVec h

theorem MatrixIn.pad {T : Subring Series} (h : MatrixIn T N) (e : ι ↪ κ) : MatrixIn T (pad e N) := by
  have := matrixIn_inclusion (T := T) e
  unfold ShiftConjugacy.pad; mem

macro_rules | `(tactic| mem_step) => `(tactic| with_reducible first | apply MatrixIn.pad | apply VectorIn.padVec)

theorem WordWith.pad {p : Series → Prop} (h : WordWith p P) (e : ι ↪ κ) : WordWith p (pad e P) := by
  induction h with
  | one => rw [pad_one]; exact .one
  | step hij ha _ ih => rw [pad_mul, pad_letter]; exact ih.step (e.injective.ne hij) ha

theorem one_sub_pad_all {p : Series → Prop} (h0 : p 0) (h : ∀ i j, p ((1 - N) i j)) (e : ι ↪ κ) (k l : κ) :
    p ((1 - pad e N) k l) := by
  rcases pad_cases e k l with ⟨i, j, rfl, rfl⟩ | h1
  · rw [one_sub_pad]; exact h i j
  · rwa [Matrix.sub_apply, h1, sub_self]

theorem Acyclic.pad (hN : Acyclic N) (e : ι ↪ κ) : Acyclic (pad e N) := by
  obtain ⟨h, hh⟩ := hN
  refine ⟨Function.extend e h 0, fun k l hkl => ?_⟩
  rcases pad_cases e k l with ⟨i, j, rfl, rfl⟩ | h1
  · rw [one_sub_pad]; exact hh i j (by simpa [e.injective.extend_apply] using hkl)
  · simp [h1]

theorem Presentation.pad (h : Presentation N) (e : ι ↪ κ) : Presentation (pad e N) :=
  ⟨h.polys.pad e, one_sub_pad_all (p := (0 ≤ ·)) le_rfl h.nonneg e, h.acyclic.pad e⟩

theorem Plain.pad (h : Plain N) (e : ι ↪ κ) : Plain (pad e N) :=
  ⟨h.polys.pad e, one_sub_pad_all (p := (0 ≤ ·)) le_rfl h.nonneg e,
    one_sub_pad_all (p := (constantCoeff · = 0)) (map_zero _) h.const e⟩

end
end ShiftConjugacy
