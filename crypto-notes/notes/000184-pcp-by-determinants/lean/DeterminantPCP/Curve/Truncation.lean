import DeterminantPCP.Curve.Growth
import Shared.Complexity.PolyTime.Search.Field

/-!
# Power series as matrices

An algorithm sees the first `M` coefficients of a series. We write them as the matrix of multiplication by the series
modulo `t ^ M`, so that sums, products and inverses of series become those of matrices. The entries lie in a finite field
`E` inside `k`.
-/

noncomputable section

namespace DeterminantPCP.Curve

open PowerSeries Finset Matrix Complexity

/-- Multiplication by a series modulo `t ^ M`. -/
def truncation (k : Type) [Field k] (M : ℕ) : k⟦X⟧ →ₐ[k] Matrix (Fin M) (Fin M) k where
  toFun f := of fun i j => if j ≤ i then coeff (i.val - j.val) f else 0
  map_zero' := by ext; simp
  map_one' := by
    ext i j
    simp only [of_apply, coeff_one, one_apply, Fin.ext_iff, Fin.le_def]
    split_ifs <;> first | rfl | omega
  map_add' f g := by ext i j; simp only [of_apply, map_add, Matrix.add_apply]; split_ifs <;> simp
  map_mul' f g := by
    ext i j
    simp only [of_apply, mul_apply, Fin.le_def, ite_mul, mul_ite, zero_mul, mul_zero]
    rw [Fin.sum_univ_eq_sum_range fun l => if j.val ≤ l then if l ≤ i.val then coeff (i.val - l) f * coeff (l - j.val) g else 0
      else 0, coeff_mul]
    simp only [← ite_and, ← sum_filter]
    have := i.2
    split_ifs with le
    · refine sum_nbij' (fun p => j.val + p.2) (fun l => (i.val - l, l - j.val)) ?_ ?_ ?_ ?_ ?_ <;>
        simp only [mem_coe, mem_filter, mem_range, HasAntidiagonal.mem_antidiagonal, Prod.ext_iff]
      all_goals intro p hp
      all_goals first | omega | (congr <;> omega)
    · exact (sum_eq_zero fun l hl => by have := (mem_filter.1 hl).2; omega).symm
  commutes' a := by
    ext i j
    simp only [of_apply, ← C_eq_algebraMap, coeff_C, algebraMap_matrix_apply, Fin.ext_iff, Fin.le_def]
    split_ifs <;> first | rfl | omega

variable {E k : Type} [Field E] [Field k] {M : ℕ}

theorem truncation_eq_zero {f : k⟦X⟧} : truncation k M f = 0 ↔ t ^ M ∣ f := by
  refine ⟨fun h => X_pow_dvd_iff.2 fun i hi => ?_, fun h => Matrix.ext fun i j => ?_⟩
  · exact congrFun (congrFun h ⟨i, hi⟩) ⟨0, by omega⟩ |> (ite_eq_left (Nat.zero_le i) : ite _ (coeff i f) 0 = _).symm.trans
  · simpa [truncation] using fun _ => X_pow_dvd_iff.1 h _ ((Nat.sub_le _ _).trans_lt i.2)

variable (E M) in
/-- The matrix of `t`. -/
def shift : Matrix (Fin M) (Fin M) E := of fun i j => if i.val = j.val + 1 then 1 else 0

variable (ι : E →+* k)

/-- The matrix `A` over `E` is that of the series `f`. -/
def Represents (A : Matrix (Fin M) (Fin M) E) (f : k⟦X⟧) : Prop := ι.mapMatrix A = truncation k M f

namespace Represents

variable {ι} {A B : Matrix (Fin M) (Fin M) E} {f g : k⟦X⟧}

theorem shift : Represents ι (shift E M) t := by
  ext i j
  simp only [Curve.shift, truncation, RingHom.mapMatrix_apply, map_apply, of_apply, AlgHom.coe_mk, RingHom.coe_mk,
    MonoidHom.coe_mk, OneHom.coe_mk, coeff_X, Fin.le_def, apply_ite ι, map_one, map_zero]
  split_ifs <;> first | rfl | omega

theorem one : Represents (M := M) ι 1 1 := (map_one _).trans (map_one _).symm

theorem const (c : E) : Represents (M := M) ι (diagonal fun _ => c) (C (ι c)) := by
  rw [Represents, C_eq_algebraMap, AlgHom.commutes, RingHom.mapMatrix_apply, diagonal_map (map_zero ι)]
  rfl

theorem add (h : Represents ι A f) (h' : Represents ι B g) : Represents ι (A + B) (f + g) := by
  rw [Represents, map_add, map_add, h, h']

theorem mul (h : Represents ι A f) (h' : Represents ι B g) : Represents ι (A * B) (f * g) := by
  rw [Represents, map_mul, map_mul, h, h']

theorem pow (h : Represents ι A f) (n : ℕ) : Represents ι (A ^ n) (f ^ n) := by
  rw [Represents, map_pow, map_pow, h]

theorem congr (h : Represents ι A f) (close : t ^ M ∣ f - g) : Represents ι A g := by
  rw [← truncation_eq_zero, map_sub, sub_eq_zero] at close
  exact h.trans close

theorem inv (h : Represents ι A f) (unit : f = 0 ∨ IsUnit f) : Represents ι A⁻¹ (Ring.inverse f) := by
  obtain rfl | unit := unit
  · obtain rfl : A = 0 := Matrix.ext fun i j => ι.injective (by simpa using congrFun (congrFun h i) j)
    simp [Represents]
  have invertible : IsUnit A.det := by
    have := (isUnit_iff_isUnit_det _).1 (h ▸ unit.map (truncation k M))
    rw [← RingHom.map_det] at this
    exact isUnit_iff_ne_zero.2 fun zero => by simp [zero] at this
  refine left_inv_eq_right_inv (a := truncation k M f) ?_ ?_
  · rw [← h, ← map_mul, nonsing_inv_mul _ invertible, map_one]
  · rw [← map_mul, Ring.mul_inverse_cancel _ unit, map_one]

theorem iterate {F : Matrix (Fin M) (Fin M) E → Matrix (Fin M) (Fin M) E} {ψ : k⟦X⟧ → k⟦X⟧}
    (step : ∀ A f, Represents ι A f → Represents ι (F A) (ψ f)) (n : ℕ) (h : Represents ι A f) :
    Represents ι (F^[n] A) (ψ^[n] f) := by
  induction n generalizing A f with
  | zero => exact h
  | succ n ih => exact ih (step _ _ h)

end Represents

/-- Every solution of `A c = 0` solves `B c = 0`, over `k`, exactly when a matrix computed over `E` is zero. -/
theorem mul_kernelProjection_eq_zero {m n : Type} [Coded m] [Coded n] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A B : Matrix m n E) :
    B * kernelProjection A = 0 ↔ ∀ c : n → k, A.map ι *ᵥ c = 0 → B.map ι *ᵥ c = 0 := by
  refine ⟨fun h c hc => ?_, fun h => Matrix.ext fun i j => ι.injective ?_⟩
  · rw [kernelProjection, Matrix.mul_sub, Matrix.mul_one, sub_eq_zero, ← Matrix.mul_assoc] at h
    rw [h, Matrix.map_mul, ← mulVec_mulVec, hc, mulVec_zero]
  · have column (A' : Matrix m n E) (i) : (A'.map ι *ᵥ fun l => ι (kernelProjection A l j)) i = ι ((A' * kernelProjection A) i j) := by
      simp [mulVec, dotProduct, mul_apply]
    rw [← column, h _ (funext fun i => by rw [column, mul_kernelProjection]; simp)]
    simp

/-! ## The torsion points -/

variable (ℓ : ℕ)

/-- The map `φ` on matrices. -/
def φMatrix (A : Matrix (Fin M) (Fin M) E) : Matrix (Fin M) (Fin M) E :=
  A + shift E M * A ^ ℓ + (1 + shift E M) * A ^ ℓ ^ 2

variable (M) in
/-- The torsion point of level `n` with the constant term `c`. Each round of `v ↦ v + φⁿ(v)` makes one more coefficient right. -/
def torsionMatrix (n : ℕ) (c : E) : Matrix (Fin M) (Fin M) E :=
  (fun A => A + (fun B => φMatrix ℓ B)^[n] A)^[M] (diagonal fun _ => c)

variable [CharP k 2] [Admissible ℓ] {ℓ} {n : ℕ} {v : k⟦X⟧}

theorem dvd_add_iterate_φ {i : ℕ} {d : k⟦X⟧} (h : t ^ (i + 1) ∣ d) (n : ℕ) : t ^ (i + 2) ∣ d + (φ ℓ)^[n] d := by
  have := ell_bounds ℓ
  have high {y : k⟦X⟧} (hy : t ^ (i + 1) ∣ y) {e : ℕ} (two : 2 ≤ e) : t ^ (i + 2) ∣ y ^ e :=
    (pow_dvd_pow _ (by nlinarith)).trans (pow_mul (t : k⟦X⟧) (i + 1) e ▸ pow_dvd_pow_of_dvd hy e)
  induction n with
  | zero => simp [CharTwo.add_self_eq_zero]
  | succ n ih =>
    have low : t ^ (i + 1) ∣ (φ ℓ)^[n] d := (dvd_add_right h).1 ((pow_dvd_pow _ (by omega)).trans ih)
    rw [Function.iterate_succ_apply', φ_apply, ← add_assoc, ← add_assoc]
    exact (ih.add ((high low (by omega)).mul_left _)).add ((high low (by omega)).mul_left _)

theorem represents_torsionMatrix (hv : v ∈ torsion k ℓ n) {c : E} (hc : ι c = constantCoeff v) :
    Represents ι (torsionMatrix M ℓ n c) v := by
  have close (i : ℕ) : t ^ (i + 1) ∣ (fun w => w + (φ ℓ)^[n] w)^[i] (C (ι c)) - v := by
    induction i with
    | zero => simp [X_dvd_iff, hc]
    | succ i ih =>
      convert dvd_add_iterate_φ (ℓ := ℓ) ih n using 1
      rw [Function.iterate_succ_apply', iterate_map_sub, mem_fiber.1 hv]
      ring
  refine (Represents.iterate (fun A f h => h.add (Represents.iterate (fun B g h' => ?_) n h)) M (.const c)).congr
    ((pow_dvd_pow _ M.le_succ).trans (close M))
  exact (h'.add (Represents.shift.mul (h'.pow _))).add ((Represents.one.add .shift).mul (h'.pow _))

theorem constantCoeff_iterate_φ (n : ℕ) (v : k⟦X⟧) :
    constantCoeff ((φ ℓ)^[n] v) = (fun a => a + a ^ ℓ ^ 2)^[n] (constantCoeff v) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]; simp [φ_apply]

/-- The constant terms are fixed by a power of the Frobenius map, and so lie in a small field. -/
theorem constantCoeff_pow_eq (hv : v ∈ torsion k ℓ n) {r : ℕ} (le : n ≤ 2 ^ r) :
    constantCoeff v ^ (ℓ ^ 2) ^ 2 ^ r = constantCoeff v := by
  have additive (m : ℕ) (a b : k) : (a + b) ^ (ℓ ^ 2) ^ m = a ^ (ℓ ^ 2) ^ m + b ^ (ℓ ^ 2) ^ m := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, pow_mul, pow_mul, pow_mul, ih, add_pow_q]
  have doubled (r : ℕ) (a : k) : (fun a => a + a ^ ℓ ^ 2)^[2 ^ r] a = a + a ^ (ℓ ^ 2) ^ 2 ^ r := by
    induction r generalizing a with
    | zero => simp
    | succ r ih =>
      rw [pow_succ 2, mul_two, Function.iterate_add_apply, ih, ih, additive, pow_add (ℓ ^ 2), pow_mul a, add_assoc,
        ← add_assoc (a ^ _), CharTwo.add_self_eq_zero, zero_add]
  have zero := constantCoeff_iterate_φ (ℓ := ℓ) (2 ^ r) v
  rw [mem_fiber.1 (torsion_mono le hv), map_zero, doubled] at zero
  exact (CharTwo.add_eq_zero.1 zero.symm).symm

/-- The constant terms are all the roots of the iterate of `a ↦ a + a ^ q`. -/
theorem exists_mem_fiber [IsAlgClosed k] {a : k} {y : k⟦X⟧} (root : (fun a => a + a ^ ℓ ^ 2)^[n] a = constantCoeff y) :
    ∃ v ∈ fiber ℓ n y, constantCoeff v = a := by
  induction n generalizing a with
  | zero => exact ⟨y, mem_fiber.2 rfl, root.symm⟩
  | succ n ih =>
    obtain ⟨w, hw, start⟩ := ih (a := a + a ^ ℓ ^ 2) root
    obtain ⟨v, start', solves⟩ := exists_lift ℓ (a := a) (y := w) (by rw [start, add_comm])
    exact ⟨v, mem_fiber_succ.2 (solves ▸ hw), start'⟩

end DeterminantPCP.Curve
