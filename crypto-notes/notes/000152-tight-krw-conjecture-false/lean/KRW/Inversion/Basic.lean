import KRW.Steps
import KRW.Formulas.Strings
import KRW.Formulas.Arithmetic

/-! # Inverting a unitriangular matrix, and its cost `Δ` (Definition 8.2) -/

noncomputable section

namespace KRW

open Complexity Matrix

variable {l u : ℕ} {M : Measure}

/-- Ones on the diagonal and zeros below it. -/
def IsUnitriangular (U : Matrix (Fin l) (Fin l) F2) : Prop := (∀ i, U i i = 1) ∧ U.IsUpperTriangular

/-- The upper unitriangular matrices. -/
abbrev UT (l : ℕ) : Type := {U : Matrix (Fin l) (Fin l) F2 // IsUnitriangular U}

theorem isUnitriangular_one : IsUnitriangular (1 : Matrix (Fin l) (Fin l) F2) := ⟨one_apply_eq, blockTriangular_one⟩

theorem IsUnitriangular.mul {U V : Matrix (Fin l) (Fin l) F2} (hU : IsUnitriangular U) (hV : IsUnitriangular V) :
    IsUnitriangular (U * V) := by
  refine ⟨fun i => ?_, hU.2.mul hV.2⟩
  rw [Matrix.mul_apply, Fintype.sum_eq_single i fun k ne => ?_, hU.1, hV.1, mul_one]
  rcases ne.lt_or_gt with h | h
  exacts [mul_eq_zero_of_left (hU.2 h) _, mul_eq_zero_of_right _ (hV.2 h)]

theorem UT.det (U : UT l) : U.1.det = 1 := by simp [det_of_isUpperTriangular U.2.2, U.2.1]

@[simp] theorem UT.mul_inv (U : UT l) : U.1 * U.1⁻¹ = 1 := mul_nonsing_inv _ (by simp [U.det])
@[simp] theorem UT.inv_mul (U : UT l) : U.1⁻¹ * U.1 = 1 := nonsing_inv_mul _ (by simp [U.det])

instance : Nonempty (UT l) := ⟨1, isUnitriangular_one⟩

@[simp] theorem len_UT : len (UT l) = l * l := (len_matrix (m := Fin l) (n := Fin l) (β := F2)).trans (by simp)

/-! A unitriangular matrix is the same as its bits above the diagonal. -/

def UT.ofBits (x : AboveDiagonal l → Bool) : UT l :=
  ⟨unitriangular x, by simp [unitriangular], fun i j (h : j < i) => by simp [unitriangular, h.not_gt, h.ne']⟩

def UT.toBits (U : UT l) (p : AboveDiagonal l) : Bool := U.1 p.1.1 p.1.2 = 1

theorem UT.ofBits_toBits (U : UT l) : ofBits U.toBits = U := by
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  rcases lt_trichotomy i j with h | rfl | h
  · exact (dite_eq_left h).trans (toF2_decide _)
  · rw [U.2.1, (ofBits _).2.1]
  · rw [U.2.2 h, (ofBits _).2.2 h]

theorem UT.toBits_ofBits (x : AboveDiagonal l → Bool) (p : AboveDiagonal l) : (ofBits x).toBits p = x p := by
  simp [toBits, ofBits, unitriangular, p.2]

theorem UT.isProj_ofBits : IsProj (ofBits (l := l)) := by
  refine isProj_subtypeMk (isProj_matrix fun i j => ?_) _
  by_cases h : i < j <;> simp only [unitriangular, of_apply, h, dite_true, dite_false]
  exacts [isProj_toF2 (.apply _), .const _]

theorem UT.isProj_toBits (p : AboveDiagonal l) : IsProj (toBits · p) := isProj_decide (isProj_entry (isProj_val .id) _ _)

instance : Readable (UT l) :=
  ⟨fun v => .ofBits fun p => v ⟨p.1.1, p.1.2, ()⟩ = 1,
    UT.isProj_ofBits.comp (.pi fun _ => isProj_decide (IsProj.apply (δ := fun _ : Idx (UT l) => F2) _)), UT.ofBits_toBits⟩

/-! The function `inversionFn` on bits is a function on triples. -/

/-- An instance `(U, b, y)` of inversion. -/
abbrev Triple (l : ℕ) : Type := UT l × (Fin l → F2) × (Fin l → F2)

/-- `Inv(U, b, y) = b U⁻¹ y`. -/
def invert (τ : Triple l) : F2 := τ.2.1 ⬝ᵥ (τ.1.1⁻¹ *ᵥ τ.2.2)

def Triple.ofBits (x : InversionBit l → Bool) : Triple l :=
  (.ofBits fun p => x (.U p), fun i => toF2 (x (.b i)), fun j => toF2 (x (.y j)))

def Triple.toBits (τ : Triple l) : InversionBit l → Bool
  | .U p => τ.1.toBits p
  | .b i => τ.2.1 i = 1
  | .y j => τ.2.2 j = 1

theorem Triple.ofBits_toBits (τ : Triple l) : ofBits τ.toBits = τ :=
  Prod.ext τ.1.ofBits_toBits (Prod.ext (funext fun _ => toF2_decide _) (funext fun _ => toF2_decide _))

theorem Triple.isProj_ofBits : IsProj (ofBits (l := l)) :=
  (UT.isProj_ofBits.comp (.pi fun _ => .apply _)).prodMk <|
    (IsProj.pi fun _ => isProj_toF2 (.apply _)).prodMk (.pi fun _ => isProj_toF2 (.apply _))

theorem Triple.isProj_toBits : IsProj (toBits (l := l)) := .pi fun
  | .U p => (UT.isProj_toBits p).comp IsProj.id.fst
  | .b i => isProj_decide ((IsProj.apply i).comp IsProj.id.snd.fst)
  | .y j => isProj_decide ((IsProj.apply j).comp IsProj.id.snd.snd)

theorem inversionFn_eq_true {x : InversionBit l → Bool} : inversionFn l x = true ↔ invert (.ofBits x) = 1 := decide_eq_true_iff

theorem Δ_nonneg (M : Measure) (u : ℕ) : 0 ≤ Δ M u := M.of_nonneg _

theorem Δ_le_iff {d : ℝ} : Δ M u ≤ d ↔ M.Decides d fun τ : Triple (2 ^ u) => invert τ = 1 :=
  Measure.of_le_iff.trans
    ⟨fun h => (h.comp_proj _ Triple.isProj_toBits).congr fun τ => by rw [inversionFn_eq_true, τ.ofBits_toBits],
      fun h => (h.comp_proj _ Triple.isProj_ofBits).congr fun _ => inversionFn_eq_true.symm⟩

theorem computes_invert (M : Measure) (u : ℕ) : M.Computes (Δ M u) (invert (l := 2 ^ u)) := (Δ_le_iff.1 le_rfl).computes

/-- **Lemma 8.3(b).** Every entry of `B U⁻¹` is one inversion. -/
theorem computes_mul_inv (M : Measure) (u : ℕ) (T : Type) [Finite T] :
    M.Computes (Δ M u) fun x : UT (2 ^ u) × Matrix T (Fin (2 ^ u)) F2 => x.2 * x.1.1⁻¹ :=
  .matrix (Δ_nonneg M u) fun i j =>
    ((computes_invert M u).comp_proj (fun x : UT (2 ^ u) × Matrix T (Fin (2 ^ u)) F2 => (x.1, fun k => x.2 i k, Pi.single j 1))
      (IsProj.id.fst.prodMk ((IsProj.pi (isProj_entry IsProj.id.snd i)).prodMk (.const _)))).congr fun x => by
        simp [invert, Matrix.mul_apply, dotProduct]

end KRW
