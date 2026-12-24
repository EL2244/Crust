import Shared.Algebra.Fields.Basic

/-!
# Lang's theorem for `GLₙ`

Over an algebraically closed field that contains the field `F` with `q` elements, the equation `w = w^(q) B` has an
invertible solution for every invertible `B`, and its solutions form one coset of `GLₙ(F)`. This is needed only for the
geometric picture of Section 2.
-/

noncomputable section

open Finset Module Polynomial Submodule

namespace Lueck

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {q : ℕ}

/-- The equation of Artin and Schreier has a root. -/
theorem exists_pow_sub_self_eq [IsAlgClosed K] (hq : 1 < q) (z : K) : ∃ w : K, w ^ q - w = z := by
  have degree : (X ^ q - (X + C z) : K[X]).degree = (q : WithBot ℕ) := by
    rw [degree_sub_eq_left_of_degree_lt (by rw [degree_X_add_C, degree_X_pow]; exact_mod_cast hq), degree_X_pow]
  obtain ⟨w, root⟩ := IsAlgClosed.exists_root (X ^ q - (X + C z)) (by rw [degree]; exact_mod_cast Nat.ne_zero_of_lt hq)
  exact ⟨w, by simpa [← sub_sub, sub_eq_zero] using root⟩

/-- The recurrence `b (i + 1) = b i ^ q + a i * c`, started at zero, closes up with `b r ^ q = c` for some `c ≠ 0`. -/
theorem exists_closed_recurrence [IsAlgClosed K] (hq : 1 < q) (a : ℕ → K) {r : ℕ} (ha : ¬∀ i < r, a i = 0) :
    ∃ (c : K) (b : ℕ → K), c ≠ 0 ∧ b 0 = 0 ∧ (∀ i, b (i + 1) = b i ^ q + a i * c) ∧ b r ^ q = c := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ q from hq)
  -- As a function of `c`, the term `b i` is `c` times the polynomial `Q i`.
  let Q : ℕ → K[X] := Nat.rec 0 fun i Q => X * (X ^ q * Q ^ (q + 2)) + C (a i)
  have next (i : ℕ) : Q (i + 1) = X * (X ^ q * Q i ^ (q + 2)) + C (a i) := rfl
  have vanish (r : ℕ) (h : Q r = 0) : ∀ i < r, a i = 0 := by
    induction r with
    | zero => simp
    | succ r ih =>
      have last : a r = 0 := by simpa [next] using congrArg (eval 0) h
      exact Nat.forall_lt_succ_right.2 ⟨ih (by simpa [next, last, X_ne_zero] using h), last⟩
  have degree : 0 < (X * (X ^ q * Q r ^ (q + 2)) - C 1).natDegree := by
    rw [natDegree_sub_C, natDegree_X_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ (mt (vanish r) ha)))]
    exact Nat.succ_pos _
  obtain ⟨c, root⟩ := IsAlgClosed.exists_root _ (natDegree_pos_iff_degree_pos.1 degree).ne'
  have root : c * (c ^ q * (Q r).eval c ^ (q + 2)) = 1 := by simpa [sub_eq_zero] using root
  exact ⟨c, fun i => c * (Q i).eval c, left_ne_zero_of_mul_eq_one root, mul_eq_zero_of_right _ eval_zero,
    fun i => by simp [next]; ring, by linear_combination c * root⟩

section Semilinear

variable [IsAlgClosed K] (hq : 1 < q) {φ : V →+ V} (semilinear : ∀ (c : K) v, φ (c • v) = c ^ q • φ v)

include hq semilinear

/-- Both `φ` and `φ - 1` map the span of the fixed vectors onto itself. -/
theorem onto_span_fixed {w : V} (hw : w ∈ span K {v | φ v = v}) :
    ∃ x ∈ span K {v | φ v = v}, ∃ y ∈ span K {v | φ v = v}, φ x = w ∧ φ y - y = w := by
  suffices ∀ c : K, ∃ x ∈ span K {v | φ v = v}, ∃ y ∈ span K {v | φ v = v}, φ x = c • w ∧ φ y - y = c • w by
    simpa using this 1
  induction hw using span_induction with
  | mem w hw =>
    intro c
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq c (Nat.zero_lt_of_lt hq)
    obtain ⟨t, ht⟩ := exists_pow_sub_self_eq hq c
    refine ⟨s • w, smul_mem _ _ (subset_span hw), t • w, smul_mem _ _ (subset_span hw), ?_⟩
    simp only [semilinear, show φ w = w from hw, hs, ← sub_smul, ht, and_self]
  | zero => exact fun c => ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
  | add w w' _ _ h h' =>
    intro c
    obtain ⟨x, hx, y, hy, ex, ey⟩ := h c
    obtain ⟨x', hx', y', hy', ex', ey'⟩ := h' c
    exact ⟨_, add_mem hx hx', _, add_mem hy hy', by simp [add_sub_add_comm, ex, ey, ex', ey']⟩
  | smul a w _ h => exact fun c => mul_smul c a w ▸ h (c * a)

/-- The fixed vectors of an injective semilinear map span the space. Otherwise take `v` outside their span `W`, and the
first relation modulo `W` between its iterates. A combination of the earlier iterates is fixed modulo `W`, and can be
corrected to a fixed vector. -/
theorem span_fixed_eq_top [FiniteDimensional K V] (injective : Function.Injective φ) : span K {v | φ v = v} = ⊤ := by
  classical
  refine eq_top_iff'.2 fun v => by_contra fun outside => ?_
  let W := span K {v | φ v = v}
  let Relation (r : ℕ) := ∃ a : ℕ → K, φ^[r] v - ∑ i ∈ range r, a i • φ^[i] v ∈ W
  have normalize {r : ℕ} {b : ℕ → K} (top : b r ≠ 0) (h : ∑ i ∈ range (r + 1), b i • φ^[i] v ∈ W) : Relation r :=
    ⟨fun i => -((b r)⁻¹ * b i), by simpa [sum_range_succ, smul_sum, mul_smul, top, add_comm] using W.smul_mem (b r)⁻¹ h⟩
  have none (r : ℕ) : ¬Relation r := by
    induction r using Nat.strong_induction_on with | _ r first
    rintro ⟨a, relation⟩
    have back (r : ℕ) (h : φ^[r] v ∈ W) : v ∈ W := by
      induction r with
      | zero => exact h
      | succ r ih =>
        obtain ⟨x, hx, -, -, e, -⟩ := onto_span_fixed hq semilinear h
        exact ih (injective (e.trans (Function.iterate_succ_apply' ..)) ▸ hx)
    obtain ⟨c, b, nonzero, start, step, close⟩ := exists_closed_recurrence hq a (r := r) fun zero =>
      outside (back r (by
        rwa [sum_eq_zero fun i hi => by rw [zero i (mem_range.1 hi), zero_smul], sub_zero] at relation))
    let x (j : ℕ) := ∑ i ∈ range j, b (i + 1) • φ^[i] v
    have defect (j : ℕ) : φ (x j) = x j + b j ^ q • φ^[j] v - c • ∑ i ∈ range j, a i • φ^[i] v := by
      induction j with
      | zero => simp [x, start, Nat.ne_zero_of_lt hq]
      | succ j ih =>
        simp only [x, sum_range_succ, map_add, semilinear, Function.iterate_succ_apply'] at ih ⊢
        rw [ih, step j]
        module
    obtain ⟨-, -, y, hy, -, correction⟩ := onto_span_fixed hq semilinear (W.smul_mem c relation)
    have fixed : x r - y ∈ W := subset_span (show φ (x r - y) = x r - y by
      rw [map_sub, defect, close, eq_add_of_sub_eq correction]; module)
    have top : b r ≠ 0 := fun zero => nonzero (by rw [← close, zero, zero_pow (Nat.ne_zero_of_lt hq)])
    obtain _ | r := r
    · exact top start
    · exact first r r.lt_succ_self (normalize (b := fun i => b (i + 1)) top ((W.sub_mem_iff_left hy).1 fixed))
  -- With no relation at all, the iterates would be independent.
  have independent (r : ℕ) (b : ℕ → K) (h : ∑ i ∈ range r, b i • φ^[i] v = 0) : ∀ i < r, b i = 0 := by
    induction r with
    | zero => simp
    | succ r ih =>
      have last : b r = 0 := by_contra fun top => none r (normalize top (h ▸ W.zero_mem))
      exact Nat.forall_lt_succ_right.2 ⟨ih (by simpa [sum_range_succ, last] using h), last⟩
  have : LinearIndependent K fun i : Fin (finrank K V + 1) => φ^[i] v := Fintype.linearIndependent_iff.2 fun b h i => by
    simpa [Nat.le_of_lt_succ i.2] using independent _ (fun i => if h : i < finrank K V + 1 then b ⟨i, h⟩ else 0)
      (by simpa only [sum_range, Fin.is_lt, dite_true] using h) i i.2
  simpa using this.fintype_card_le_finrank

end Semilinear

section Matrices

variable (F : Type*) {n : Type*} [Field F] [Fintype F] [Algebra F K] [Fintype n] [DecidableEq n] {B w₀ : Matrix n n K}

/-- Raises the entries of a matrix to the power `q`. -/
def frobeniusMatrix : Matrix n n K →ₐ[F] Matrix n n K := (FiniteField.frobeniusAlgHom F K).mapMatrix

/-- The invertible solutions of Lang's equation. -/
def langFibre (B : Matrix n n K) : Set (Matrix n n K) := {w | IsUnit w ∧ w = frobeniusMatrix F w * B}

/-- **Lang's theorem.** The rows of `w` are a basis of vectors that `v ↦ v^(q) B` fixes. -/
theorem langFibre_nonempty [IsAlgClosed K] (hB : IsUnit B) : (langFibre F B).Nonempty := by
  let σ := FiniteField.frobeniusAlgHom F K
  let φ : (n → K) →+ n → K := .mk' (fun v => Matrix.vecMul (σ ∘ v) B) fun v w => by
    rw [← Matrix.add_vecMul]; exact congrArg (Matrix.vecMul · B) (funext fun _ => map_add σ _ _)
  have spans := span_fixed_eq_top (K := K) (φ := φ) (Fintype.one_lt_card (α := F))
    (fun c v => .trans (congrArg (Matrix.vecMul · B) (funext fun _ => map_mul σ _ _))
      (Matrix.smul_vecMul (σ c) (σ ∘ v) B))
    ((Matrix.vecMul_injective_of_isUnit hB).comp σ.injective.comp_left)
  obtain ⟨s, fixed, same, independent⟩ := exists_linearIndependent K {v | φ v = v}
  let basis := Basis.mk independent (by rw [Subtype.range_coe, same, spans])
  let e := (Pi.basisFun K n).indexEquiv basis
  exact ⟨.of fun i => (e i).val, Matrix.linearIndependent_rows_iff_isUnit.1 (independent.comp e e.injective),
    funext fun i => (fixed (e i).2).symm⟩

/-- The quotient of two solutions is fixed by the Frobenius map, so its entries lie in `F`. -/
theorem langFibre_eq_range (h : w₀ ∈ langFibre F B) :
    langFibre F B = Set.range fun g : GL n F => g.val.map (algebraMap F K) * w₀ := by
  obtain ⟨⟨w₀, rfl⟩, solves⟩ := h
  have unit (g : Matrix n n F) : IsUnit (g.map (algebraMap F K)) ↔ IsUnit g := by
    rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.mapMatrix_apply, ← RingHom.map_det, isUnit_map_iff,
      g.isUnit_iff_isUnit_det]
  have mem (g : Matrix n n K) : g * w₀ ∈ langFibre F B ↔ IsUnit g ∧ g = frobeniusMatrix F g := by
    rw [langFibre, Set.mem_ofPred_eq, map_mul, mul_assoc, ← solves, Units.mul_left_inj, Units.isUnit_mul_units]
  refine Set.ext fun w => ⟨fun hw => ?_, ?_⟩
  · obtain ⟨g, rfl⟩ : ∃ g : Matrix n n K, g * w₀ = w := ⟨_, Units.inv_mul_cancel_right w w₀⟩
    obtain ⟨invertible, fixed⟩ := (mem g).1 hw
    choose a ha using fun i j => (FiniteField.pow_card_eq_self_iff (K := F)).1 (congrFun₂ fixed i j).symm
    obtain rfl : (Matrix.of a).map (algebraMap F K) = g := Matrix.ext ha
    exact ⟨((unit _).1 invertible).unit, rfl⟩
  · rintro ⟨g, rfl⟩
    exact (mem _).2 ⟨(unit _).2 g.isUnit, Matrix.ext fun _ _ => ((FiniteField.frobeniusAlgHom F K).commutes _).symm⟩

theorem card_langFibre [IsAlgClosed K] (hB : IsUnit B) : Nat.card (langFibre F B) = Nat.card (GL n F) := by
  obtain ⟨w₀, h⟩ := langFibre_nonempty F hB
  rw [langFibre_eq_range F h]
  exact Nat.card_range_of_injective fun _ _ e =>
    Units.ext (Matrix.map_injective (algebraMap F K).injective (h.1.mul_right_cancel e))

end Matrices

end Lueck
