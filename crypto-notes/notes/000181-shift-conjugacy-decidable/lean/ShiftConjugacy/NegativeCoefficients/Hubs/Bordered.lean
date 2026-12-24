import ShiftConjugacy.PolynomialGraphs.Chains
/-! Matrices with one distinguished index, `none`, which will be the hub. The other indices are the satellites. -/
namespace ShiftConjugacy
open PowerSeries Matrix Finset
noncomputable section
variable {τ ι κ : Type}

/-- The matrix `W` with one more index, `none`: the corner is `h`, the new row is `a` and the new column is `b`. -/
def bordered (h : Series) (a b : ι → Series) (W : SeriesMatrix ι) : SeriesMatrix (Option ι) :=
  of fun i j => i.elim (j.elim h a) fun i => j.elim (b i) (W i)

variable {h h' : Series} {a b a' b' : ι → Series} {W W' : SeriesMatrix ι}

@[simp] theorem bordered_none_none : bordered h a b W none none = h := rfl
@[simp] theorem bordered_none_some (j) : bordered h a b W none (some j) = a j := rfl
@[simp] theorem bordered_some_none (i) : bordered h a b W (some i) none = b i := rfl
@[simp] theorem bordered_some_some (i j) : bordered h a b W (some i) (some j) = W i j := rfl

theorem bordered_congr (h1 : h = h') (h2 : a = a') (h3 : b = b') (h4 : W = W') :
    bordered h a b W = bordered h' a' b' W' := by
  rw [h1, h2, h3, h4]

theorem bordered_add : bordered h a b W + bordered h' a' b' W' = bordered (h + h') (a + a') (b + b') (W + W') :=
  Matrix.ext (by rintro (_ | i) (_ | j) <;> rfl)

theorem bordered_sub : bordered h a b W - bordered h' a' b' W' = bordered (h - h') (a - a') (b - b') (W - W') :=
  Matrix.ext (by rintro (_ | i) (_ | j) <;> rfl)

theorem bordered_transpose : (bordered h a b W)ᵀ = bordered h b a Wᵀ := Matrix.ext (by rintro (_ | i) (_ | j) <;> rfl)

theorem forall_bordered (p : Series → Prop) :
    (∀ i j, p (bordered h a b W i j)) ↔ p h ∧ (∀ j, p (a j)) ∧ (∀ i, p (b i)) ∧ ∀ i j, p (W i j) := by
  simp only [Option.forall, bordered_none_none, bordered_none_some, bordered_some_none, bordered_some_some,
    forall_and]; tauto

theorem MatrixIn.bordered {T : Subring Series} (hh : h ∈ T) (ha : VectorIn T a) (hb : VectorIn T b)
    (hW : MatrixIn T W) : MatrixIn T (bordered h a b W) :=
  (forall_bordered (· ∈ T)).2 ⟨hh, ha, hb, hW⟩

macro_rules | `(tactic| mem_step) => `(tactic| with_reducible apply MatrixIn.bordered)

variable [Fintype ι] [DecidableEq ι]

theorem bordered_one : bordered 1 0 0 (1 : SeriesMatrix ι) = 1 :=
  Matrix.ext (by rintro (_ | i) (_ | j) <;> simp [Matrix.one_apply])

theorem bordered_mul : bordered h a b W * bordered h' a' b' W' =
    bordered (h * h' + a ⬝ᵥ b') (h • a' + a ᵥ* W') (h' • b + W *ᵥ b') (vecMulVec b a' + W * W') := Matrix.ext (by
  rintro (_ | i) (_ | j) <;> simp [Matrix.mul_apply, Fintype.sum_option, dotProduct, vecMul, mulVec, vecMulVec_apply,
    mul_comm])

theorem separated_row (a : ι → Series) : Separated (bordered 0 a 0 0) :=
  ⟨(· = none), by rintro (_ | i) (_ | j) <;> simp⟩

theorem separated_col (b : ι → Series) : Separated (bordered 0 0 b 0) :=
  ⟨(· ≠ none), by rintro (_ | i) (_ | j) <;> simp⟩

theorem Separated.bordered (h : Separated W) : Separated (bordered 0 0 0 W) := by
  obtain ⟨s, hs⟩ := h
  exact ⟨fun i => i.elim True s, by rintro (_ | i) (_ | j) <;> first | exact hs i j | simp⟩

theorem word_row (ha : VectorIn polys a) : Word polys (bordered 1 a 0 1) := by
  simpa [← bordered_one, bordered_add] using
    (separated_row a).word (p := (· ∈ polys)) (MatrixIn.bordered (zero_mem _) ha .zero .zero)

theorem word_col (hb : VectorIn polys b) : Word polys (bordered 1 0 b 1) := by
  simpa [bordered_transpose] using (word_row hb).transpose

theorem pad_some (W : SeriesMatrix ι) : pad .some W = bordered 1 0 0 W := by
  refine pad_eq _ _ (fun _ _ => rfl) ?_
  rintro (_ | k) h (_ | l) <;> first | exact absurd rfl (h k) | simp

/-- Adding satellites, or renumbering them, leaves the hub where it is. -/
theorem pad_bordered [Fintype κ] [DecidableEq κ] (e : ι ↪ κ) :
    pad e.optionMap (bordered h a b W) = bordered h (padVec e a) (padVec e b) (pad e W) := by
  refine pad_eq _ _ (fun i j => ?_) fun k hk l => ?_
  · change bordered _ _ _ _ (i.map e) (j.map e) = _
    cases i <;> cases j <;> simp
  · rcases k with _ | k
    · exact absurd rfl (hk none)
    have h : ∀ i, e i ≠ k := fun i hi => hk (some i) (congrArg some hi)
    cases l <;> simp [padVec_out e _ h, pad_out_left e _ h, pad_out_right e _ h, Matrix.one_apply]

/-! ## Markings -/

/-- `Q` acts on the satellites only. -/
def onSatellites (Q : SeriesMatrix ι) : SeriesMatrix (Option ι) := bordered 1 0 0 Q

/-- The move on the column of the hub. -/
def hubCol (y : ι → Series) : SeriesMatrix (Option ι) := bordered 1 0 y 1

/-- A marking that uses only the satellites. -/
def offHub (m : Matrix τ ι Series) : Matrix τ (Option ι) Series := of fun s i => i.elim 0 (m s)

@[simp] theorem onSatellites_one : onSatellites (1 : SeriesMatrix ι) = 1 := bordered_one

@[simp] theorem hubCol_zero : hubCol (0 : ι → Series) = 1 := bordered_one

theorem onSatellites_mul (P Q : SeriesMatrix ι) : onSatellites P * onSatellites Q = onSatellites (P * Q) := by
  simp [onSatellites, bordered_mul]

theorem hubCol_mul (x y : ι → Series) : hubCol x * hubCol y = hubCol (x + y) := by simp [hubCol, bordered_mul]

theorem onSatellites_mul_hubCol (Q : SeriesMatrix ι) (y : ι → Series) :
    onSatellites Q * hubCol y = hubCol (Q *ᵥ y) * onSatellites Q := by simp [onSatellites, hubCol, bordered_mul]

theorem WordWith.onSatellites {p : Series → Prop} (h : WordWith p W) : WordWith p (onSatellites W) := by
  rw [ShiftConjugacy.onSatellites, ← pad_some]; exact h.pad _

theorem padCols_some (m : Matrix τ ι Series) : padCols .some m = offHub m :=
  padCols_eq _ _ (fun _ _ => rfl) (by rintro s (_ | k) h; exacts [rfl, absurd rfl (h k)])

theorem offHub_mul_onSatellites (m : Matrix τ ι Series) (Q : SeriesMatrix ι) :
    offHub m * onSatellites Q = offHub (m * Q) := by
  simp only [onSatellites, ← pad_some, ← padCols_some, padCols_mul_pad]

theorem padCols_offHub [Fintype κ] [DecidableEq κ] (e : ι ↪ κ) (m : Matrix τ ι Series) :
    padCols e.optionMap (offHub m) = offHub (padCols e m) := by
  simp only [← padCols_some, padCols_padCols]; rfl

theorem padCols_mul_hubCol [Fintype κ] [DecidableEq κ] (e : ι ↪ κ) (m : Matrix τ (Option ι) Series) (y : ι → Series) :
    padCols e.optionMap m * hubCol (padVec e y) = padCols e.optionMap (m * hubCol y) := by
  rw [← padCols_mul_pad, hubCol, hubCol, pad_bordered, pad_one, padVec.eq_1 e 0, mulVec_zero]

/-- A vertex without loops can be removed. -/
theorem Presentation.remove (hG : Presentation (bordered 1 a b W)) (m : Matrix τ ι Series) :
    Presentation (W - vecMulVec b a) ∧ Chain (bordered 1 a b W) (offHub m) (W - vecMulVec b a) m := by
  obtain ⟨g, c⟩ := hG.submatrix (Equiv.optionEquivSumPUnit.{0} ι).symm (offHub m)
  rw [show (offHub m).submatrix id (Equiv.optionEquivSumPUnit.{0} ι).symm = fromCols m 0 from
    Matrix.ext (by rintro s (j | j) <;> rfl)] at c
  rw [show (bordered 1 a b W).submatrix (Equiv.optionEquivSumPUnit.{0} ι).symm (Equiv.optionEquivSumPUnit.{0} ι).symm =
    fromBlocks W (replicateCol Unit b) (replicateRow Unit a) 1 from
    Matrix.ext (by rintro (i | i) (j | j) <;> rfl)] at g c
  rw [vecMulVec_eq Unit]
  exact ⟨(g.schur m).1, c.trans (g.schur m).2⟩

end
end ShiftConjugacy
