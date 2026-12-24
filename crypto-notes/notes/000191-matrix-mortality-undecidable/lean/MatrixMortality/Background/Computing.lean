import MatrixMortality.Definitions
import Shared.Complexity.Computability.PartrecTypes
import Shared.Complexity.PolyTime.Binary.Int

/-! # Arithmetic with rational numbers and matrices is computable

The shared library shows that its Turing machines compute exactly what is computable in Mathlib's sense. These are rules
for its tactic `computable`, which builds such machines. `CTime e f` says that a program computes `f a` from the code
`e a`, and `PTime e f` that it does so in polynomial time. -/

namespace MatrixMortality

open Complexity Matrix

/-! ## Rational numbers -/

/-- A rational number is coded as its numerator and denominator in lowest terms, in binary. -/
noncomputable scoped instance : Coded ℚ := .comap Binary.mk fun _ _ => Binary.mk.inj

variable {α : Type} {e : α → Complexity.Tree} {x y : α → ℚ} {k : α → ℤ} {n : α → ℕ}

@[ptime] theorem ptime_add (hx : PTime e x) (hy : PTime e y) : PTime e fun a => x a + y a := BTime.addRat hx hy
@[ptime] theorem ptime_sub (hx : PTime e x) (hy : PTime e y) : PTime e fun a => x a - y a := BTime.subRat hx hy
@[ptime] theorem ptime_mul (hx : PTime e x) (hy : PTime e y) : PTime e fun a => x a * y a := BTime.mulRat hx hy
@[ptime] theorem ptime_div (hx : PTime e x) (hy : PTime e y) : PTime e fun a => x a / y a := BTime.divRat hx hy
@[ptime] theorem ptime_neg (hx : PTime e x) : PTime e fun a => -x a := BTime.negRat hx
@[ptime] theorem ptime_intCast (hk : PTime e k) : PTime e fun a => (k a : ℚ) := BTime.intCastRat hk.btimeInt
@[ptime] theorem ptime_natCast (hn : PTime e n) : PTime e fun a => (n a : ℚ) :=
  ptime_intCast (k := fun a => n a) (by ptime)
@[ptime] theorem pdec_le (hx : PTime e x) (hy : PTime e y) : PDec e fun a => x a ≤ y a := PDec.leRat hx hy

@[computable] theorem ctime_zpow (hx : CTime e x) (hk : CTime e k) : CTime e fun a => x a ^ k a :=
  CTime.congr (f := fun a => x a ^ (k a).toNat / x a ^ (-k a).toNat) (by computable) fun a => by
    obtain ⟨n, h | h⟩ := (k a).eq_nat_or_neg <;> simp [h]

/-- Integers are coded in unary and rational numbers in binary. A search converts the second code to the first. -/
theorem ctime_of_intCast (h : CTime e fun a => (k a : ℚ)) : CTime e k := by
  obtain ⟨x, hx, eq⟩ : ∃ x, CTime e x ∧ ∀ a, x a = (k a : ℚ) := ⟨_, h, fun _ => rfl⟩
  have above (q : ℚ) : ∃ n : ℕ, q ≤ (n : ℤ) := by simpa using exists_nat_ge q
  have least (k : ℤ) {q : ℚ} (h : q = k) : Nat.find (above q) = k.toNat := by
    simp only [Nat.find_eq_iff, h, Int.cast_le]
    exact ⟨by omega, fun _ _ => by omega⟩
  refine CTime.congr (f := fun a => (Nat.find (above (x a)) : ℤ) - Nat.find (above (-x a))) (by computable) fun a => ?_
  rw [least _ (eq a), least (-k a) (q := -x a) (by simp [eq])]
  omega

@[computable] theorem ctime_num (hx : CTime e x) : CTime e fun a => (x a).num :=
  ctime_of_intCast (CTree.lift hx (BTime.intCastRat (BTime.ratNum (q := x) PTree.self)))

@[computable] theorem ctime_den (hx : CTime e x) : CTime e fun a => (x a).den := by
  obtain ⟨k, hk, eq⟩ : ∃ k, CTime e k ∧ ∀ a, k a = ((x a).den : ℤ) :=
    ⟨fun a => (x a).den, ctime_of_intCast (CTree.lift hx (BTime.natCastRat (BTime.ratDen (q := x) PTree.self))),
      fun _ => rfl⟩
  exact CTime.congr (f := fun a => (k a).toNat) (by computable) fun a => by simp [eq]

/-! ## The group GL₂(ℚ) and its actions -/

noncomputable scoped instance : Coded (GL (Fin 2) ℚ) := .comap Units.val Units.val_injective

/-- A point of the projective line as a rational number, or as `none` for ∞. -/
def toOption : OnePoint ℚ → Option ℚ := id

noncomputable scoped instance : Coded (OnePoint ℚ) := .comap toOption Function.injective_id

scoped instance : ComputablyCoded (OnePoint ℚ) := .comap toOption

variable {A B : α → GL (Fin 2) ℚ}

@[computable] theorem ctime_val (hA : CTime e A) : CTime e fun a => (A a).val := hA

theorem ctime_of_val (hA : CTime e fun a => (A a).val) : CTime e A := hA

@[computable] theorem ctime_mul (hA : CTime e A) (hB : CTime e B) : CTime e fun a => A a * B a :=
  ctime_of_val (by simp only [Units.val_mul]; computable)

@[computable] theorem ctime_inv (hA : CTime e A) : CTime e fun a => (A a)⁻¹ := by
  have cramer (A : Mat 2 ℚ) : A⁻¹ = !![A 1 1 / A.det, -A 0 1 / A.det; -A 1 0 / A.det, A 0 0 / A.det] := by
    simp [Matrix.inv_def, adjugate_fin_two, div_eq_inv_mul]
  exact ctime_of_val (by simp only [coe_units_inv, cramer, det_fin_two]; computable)

@[computable] theorem ctime_smul_vector {v : α → Fin 2 → ℚ} (hA : CTime e A) (hv : CTime e v) :
    CTime e fun a => A a • v a := by
  simp only [GeneralLinearGroup.fin_two_smul]
  computable

@[computable] theorem ctime_some (hx : CTime e x) : CTime e fun a => (x a : OnePoint ℚ) :=
  (by computable : CTime e fun a => some (x a))

@[computable] theorem ctime_smul_point {z : α → OnePoint ℚ} (hA : CTime e A) (hz : CTime e z) :
    CTime e fun a => A a • z a := by
  obtain ⟨o, ho, eq⟩ : ∃ o : α → Option ℚ, CTime e o ∧
      ∀ a, A a • z a = (o a).elim (A a • OnePoint.infty) fun x => A a • (x : OnePoint ℚ) :=
    ⟨z, hz, fun a => by cases z a <;> rfl⟩
  simp only [eq, OnePoint.smul_infty_eq_ite, OnePoint.smul_some_eq_ite]
  computable

/-! ## Reductions -/

variable {β : Type} [Coded α] [Coded β] [Primcodable β] [ComputablyCoded β] {H : Set α} {D : Set β} {p : β → Prop}

/-- If a reduction produces only instances in `D`, then the problem is undecidable already on `D`. -/
theorem not_computablePredOn (undecidable : ¬IsDecidable H) (f : α → β) (hf : TuringComputable f) (mem : ∀ a, f a ∈ D)
    (reduces : ∀ a, a ∈ H ↔ p (f a)) : ¬ComputablePredOn D p :=
  computablePredOn_iff_isDecidable.not.2 (not_isDecidable_of_reduction undecidable (fun a => ⟨f a, mem a⟩) hf reduces)

theorem not_computablePred (undecidable : ¬IsDecidable H) (f : α → β) (hf : TuringComputable f)
    (reduces : ∀ a, a ∈ H ↔ p (f a)) : ¬ComputablePred p :=
  computablePred_iff_isDecidable.not.2 (not_isDecidable_of_reduction undecidable f hf reduces)

end MatrixMortality
