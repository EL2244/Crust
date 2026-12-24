import ShiftConjugacy.Arithmetic.Weighted
import ShiftConjugacy.Arithmetic.SmallSolutions
import ShiftConjugacy.Arithmetic.Nilpotent
/-!
# An order and its radical

Let Λ be a ring of integer matrices that is cut out by small linear equations, with a central element a. The radical of
Λ[1/a] is the kernel of the form tr(axy). The factor a makes this kernel contain whatever a power of a kills, so there
is no need to pass to the eventual range. Modulo the radical, Λ has a rational basis of small matrices.
-/
namespace ShiftConjugacy.Arithmetic
open Matrix Finset
variable {V : Type} [Fintype V] [DecidableEq V] {n t m : ℕ}

/-- A ring of integer matrices, with a central element that is to be inverted. -/
structure Order (V : Type) [Fintype V] [DecidableEq V] where
  ring : Subring (Matrix V V ℤ)
  a : ring
  central : ∀ x, Commute a x

namespace Order
variable (O : Order V)

/-- The size of the matrices, the entries of `a` and the coefficients of the defining equations are at most `n`. -/
structure SizeLE (n : ℕ) : Prop where
  card_le : Fintype.card V ≤ n
  a_le : EntriesLE n O.a.val
  equations : ∃ E : Set (Matrix V V ℤ → Matrix V V ℤ), (∀ L ∈ E, Tame n L) ∧ ∀ X, X ∈ O.ring ↔ ∀ L ∈ E, L X = 0

/-- x ↦ tr(ax). -/
def trace : O.ring →+ ℤ := .mk' (fun x => (O.a.val * x.val).trace) fun x y => by simp [mul_add]

/-- `x` lies in the paper's ideal J. -/
def Radical (x : O.ring) : Prop := ∀ y, O.trace (x * y) = 0

variable {O} {x : O.ring}

theorem trace_comm (x y : O.ring) : O.trace (x * y) = O.trace (y * x) := calc
  _ = (O.a.val * (x.val * y.val)).trace := rfl
  _ = (y * (O.a * x)).val.trace := by rw [← mul_assoc, trace_mul_comm]; rfl
  _ = _ := by rw [← (O.central y).left_comm]; rfl

theorem Radical.mul_right (h : O.Radical x) (y : O.ring) : O.Radical (x * y) := fun z => by rw [mul_assoc, h]

theorem Radical.mul_left (h : O.Radical x) (y : O.ring) : O.Radical (y * x) := fun z => by
  rw [mul_assoc, trace_comm, mul_assoc, h]

theorem pow_eq_zero_iff_toRat {k : ℕ} : x ^ k = 0 ↔ toRat x.val ^ k = 0 := by
  rw [← map_pow, map_eq_zero_iff _ toRat_injective]; exact Subtype.ext_iff

theorem trace_eq_zero_iff : O.trace x = 0 ↔ (toRat (O.a * x).val).trace = 0 := by
  rw [← Int.cast_eq_zero (α := ℚ)]; exact iff_of_eq (congrArg (· = 0) (Int.cast_sum ..))

/-- The radical is nil, since all the powers of ax have trace 0. -/
theorem Radical.nilpotent (h : O.Radical x) (hn : Fintype.card V ≤ n) : (O.a * x) ^ n = 0 := by
  refine pow_eq_zero_iff_toRat.2 (pow_eq_zero_of_card_le (nilpotent_of_traces _ fun k => ?_) hn)
  have := trace_eq_zero_iff.1 (h ((O.a * x) ^ k))
  rwa [← mul_assoc, ← pow_succ', SubmonoidClass.coe_pow, map_pow] at this

theorem radical_of_nilpotent (h : ∀ y, IsNilpotent (O.a * (x * y))) : O.Radical x := fun y =>
  trace_eq_zero_iff.2 (isNilpotent_trace_of_isNilpotent ((h y).map (toRat.comp O.ring.subtype))).eq_zero

/-- Modulo the radical, `a` is not a zero divisor. -/
theorem Radical.of_mul (h : O.Radical (x * O.a)) : O.Radical x := radical_of_nilpotent fun y => ⟨2 * Fintype.card V, by
  rw [pow_mul, ← (h.mul_right (y * (x * y))).nilpotent le_rfl]
  simp only [sq, mul_assoc, (O.central y).left_comm]⟩

theorem Radical.nilpotent_of_pow {k : ℕ} (h : O.Radical (x ^ k)) : IsNilpotent (O.a * x) := by
  refine ⟨(k + 1) * Fintype.card V, ?_⟩
  rw [pow_mul, ← ((h.mul_left x).mul_left (O.a ^ k)).nilpotent le_rfl, (O.central _).mul_pow (k + 1), pow_succ',
    pow_succ', mul_assoc O.a]

/-- Modulo the radical, there is no nil ideal. -/
theorem radical_of_pow (h : ∀ y, ∃ k, O.Radical ((x * y) ^ k)) : O.Radical x :=
  radical_of_nilpotent fun y => (h y).elim fun _ => Radical.nilpotent_of_pow

namespace SizeLE
variable (h : O.SizeLE n)
include h

theorem mem_of_smul_mem {X : Matrix V V ℤ} (hm : 0 < m) (mem : (m : ℤ) • X ∈ O.ring) : X ∈ O.ring := by
  obtain ⟨E, tame, mem_iff⟩ := h.equations
  refine (mem_iff X).2 fun L hL => Matrix.ext fun i j => ?_
  have := (mem_iff _).1 mem L hL
  rw [(tame L hL).map_smul] at this
  exact (mul_eq_zero.1 (congrFun₂ this i j)).resolve_left (by omega)

/-- Small solutions can be found inside the order, whose own equations are small. -/
theorem exists_small_solution (le : n ≤ t) (hm : 0 < m) (x : O.ring) :
    ∃ y : O.ring, EntriesLE (solutionBound n t m) (x - m • y).val ∧
      ∀ L, Tame t L → EntriesLE t (L x.val) → L y.val = 0 := by
  obtain ⟨E, tame, mem_iff⟩ := h.equations
  obtain ⟨Y, small, solves⟩ := Arithmetic.exists_small_solution h.card_le t hm x.val
  rw [natCast_zsmul] at small
  exact ⟨⟨Y, (mem_iff Y).2 fun L hL => solves L ((tame L hL).mono le) ((mem_iff _).1 x.2 L hL ▸ entriesLE_zero)⟩,
    small, solves⟩

/-- The small matrices generate Λ modulo 2, so they detect the radical. -/
theorem radical_of_small (zero : ∀ y : O.ring, EntriesLE (solutionBound n n 2) y.val → O.trace (x * y) = 0) :
    O.Radical x := by
  intro y
  induction size : (O.trace (x * y)).natAbs using Nat.strong_induction_on generalizing y with
  | _ _ ih =>
    obtain ⟨z, small, -⟩ := h.exists_small_solution le_rfl two_pos y
    have half := zero _ small
    rw [two_nsmul, mul_sub, mul_add, map_sub, map_add] at half
    by_contra ne
    have := ih _ (by omega) z rfl
    omega

end SizeLE

/-- A rational basis of Λ modulo its radical, with the Gram matrix of the trace form. -/
structure Basis (O : Order V) (ι : Type) [Fintype ι] [DecidableEq ι] where
  vector : ι → O.ring
  gram : Frame ι
  gram_apply : ∀ i j, gram.val i j = O.trace (vector i * vector j)
  radical : ∀ x, (∀ j, O.trace (x * vector j) = 0) → O.Radical x

omit [DecidableEq V] in
/-- There are not many small matrices. -/
theorem exists_fintype_of_entriesLE {σ : Type} {X : σ → Matrix V V ℤ} (hV : Fintype.card V ≤ n)
    (distinct : Function.Injective X) (small : ∀ i, EntriesLE t (X i)) :
    ∃ _ : Fintype σ, Fintype.card σ ≤ (2 * t + 1) ^ (n * n) := by
  classical
  let entries (i : σ) (p : V × V) : Icc (-t : ℤ) t := ⟨X i p.1 p.2, mem_Icc.2 (abs_le.1 (small i p.1 p.2))⟩
  have injective : Function.Injective entries := fun i j e =>
    distinct (Matrix.ext fun u v => congrArg Subtype.val (congrFun e (u, v)))
  have : Fintype σ := .ofInjective entries injective
  refine ⟨this, (Fintype.card_le_of_injective _ injective).trans ?_⟩
  rw [Fintype.card_fun, Fintype.card_coe, Int.card_Icc, Fintype.card_prod]
  gcongr <;> omega

/-- Elements that detect the radical, and are independent modulo it, have an invertible Gram matrix. -/
theorem isUnit_gram {ι : Type} [Fintype ι] [DecidableEq ι] {b : ι → O.ring}
    (detects : ∀ x, (∀ j, O.trace (x * b j) = 0) → O.Radical x)
    (independent : LinearIndependent ℚ fun i y => (O.trace (b i * y) : ℚ)) :
    IsUnit (toRat (of fun i j => O.trace (b i * b j))) := by
  refine isUnit_iff_det_ne_zero.2 ((Int.cast_det _).symm.trans_ne (Int.cast_ne_zero.2 fun singular => ?_))
  obtain ⟨z, ne, zero⟩ := exists_vecMul_eq_zero_iff.2 singular
  have expand (y) : O.trace ((∑ i, z i • b i) * y) = ∑ i, z i * O.trace (b i * y) := by
    simp only [Finset.sum_mul, map_sum, smul_mul_assoc, map_zsmul, smul_eq_mul]
  have null := detects _ fun j => (expand _).trans (congrFun zero j)
  refine ne (funext fun i => Int.cast_eq_zero.1
    (Fintype.linearIndependent_iff.1 independent (fun i => z i) (funext fun y => ?_) i))
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  exact_mod_cast (expand y).symm.trans (null y)

/-- **There is a basis of small matrices**: take as many of them as are independent modulo the radical. -/
theorem SizeLE.exists_basis (h : O.SizeLE n) : ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (b : O.Basis ι),
    Fintype.card ι ≤ (2 * solutionBound n n 2 + 1) ^ (n * n) ∧
      ∀ i, EntriesLE (solutionBound n n 2) (b.vector i).val := by
  classical
  let form (x y : O.ring) : ℚ := O.trace (x * y)
  obtain ⟨B, sub, span, independent⟩ := exists_linearIndependent ℚ (form '' {x | EntriesLE (solutionBound n n 2) x.val})
  choose b small hb using fun i : B => sub i.2
  obtain ⟨_, card⟩ := exists_fintype_of_entriesLE (X := fun i => (b i).val) h.card_le
    (fun i j e => Subtype.ext (by rw [← hb, ← hb, Subtype.ext e])) small
  have detects (x) (zero : ∀ j, O.trace (x * b j) = 0) : O.Radical x := h.radical_of_small fun y hy => by
    have : Submodule.span ℚ B ≤ LinearMap.ker (LinearMap.proj x) := Submodule.span_le.2 fun φ hφ =>
      (congrFun (hb ⟨φ, hφ⟩) x).symm.trans (Int.cast_eq_zero.2 ((trace_comm ..).trans (zero _)))
    rw [trace_comm]
    exact (Int.cast_eq_zero (α := ℚ)).1 (this (span.ge (Submodule.subset_span ⟨y, hy, rfl⟩)))
  obtain ⟨gram, eq⟩ := isUnit_gram detects (show LinearIndependent ℚ fun i => form (b i) by rwa [funext hb])
  exact ⟨B, _, _, ⟨b, gram, congrFun₂ eq, detects⟩, card, small⟩

end Order
end ShiftConjugacy.Arithmetic
