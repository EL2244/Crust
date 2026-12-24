import PermutedCodes.Tower.Powers
import Shared.Algebra.Codes.Basic
import Shared.Complexity.PolyTime.Search.Elimination

/-!
# A generator matrix in polynomial time

`Tower/Powers` describes `L(D P∞)` by a linear relation among explicit polynomials in the coordinates, and `Tower/Series`
tests such relations on truncated power series. So the algorithm expands the terms of the relation, solves for its
coefficients by Gaussian elimination, and evaluates the resulting fractions at the points. A series modulo `t ^ M` is handled
as a polynomial in the `M × M` shift matrix. Every size and every exponent is polynomial in `ℓ ^ r` and `D`.
-/

noncomputable section

namespace PermutedCodes.Tower

open Complexity Finset Matrix

variable {K : Type} [Field K] {ℓ r D M N : ℕ}

/-! ## The algorithm -/

variable (K) in
/-- Multiplication by `t`, modulo `t ^ M`. -/
def shift (M : ℕ) : Matrix (Fin M) (Fin M) K := .of fun i j => if i.1 = j.1 + 1 then 1 else 0

/-- A bound on the degrees of the terms of the relation. -/
def termDegree (ℓ r D : ℕ) : ℕ := power ℓ r * (D + denomOrder ℓ r + ℓ ^ (r + 1) * ℓ) + denomOrder ℓ r

/-- The number of coefficients of each series that are computed. -/
def precision (ℓ r D : ℕ) : ℕ := termDegree ℓ r D * ((r + 1) * ℓ ^ r) + 1

variable (K) in
/-- The linear system. The column of an unknown holds the series of its term, modulo `t ^ M`. -/
def system (ℓ r D M : ℕ) : Matrix (Fin M × Fin M) (Unknown ℓ r D) K :=
  .of fun p u => term ℓ D (fun i : Fin (r + 1) => series ℓ (M * ℓ ^ r) (shift K M) i) u p.1 p.2

/-- Takes a solution to the values of its fraction at the points `a i`. -/
def evaluation (ℓ D : ℕ) (a : Fin N → Fin (r + 1) → K) : Matrix (Fin N) (Unknown ℓ r D) K :=
  .of fun i u => u.elim (fun k => monomialAt ℓ (a i) k.1 / denom ℓ (a i)) fun _ => 0

/-- A matrix whose rows span the code of `L(D P∞)` at the points `a i`. -/
def generator (ℓ D : ℕ) (a : Fin N → Fin (r + 1) → K) : Matrix (Unknown ℓ r D) (Fin N) K :=
  (evaluation ℓ D a * kernelProjection (system K ℓ r D (precision ℓ r D)))ᵀ

/-! ## It is correct -/

theorem shift_pow_apply (k : ℕ) (i j : Fin M) : (shift K M ^ k) i j = if i.1 = j.1 + k then 1 else 0 := by
  induction k generalizing j with
  | zero => simp [Matrix.one_apply, Fin.ext_iff]
  | succ k ih =>
    simp only [pow_succ, Matrix.mul_apply, ih]
    simp only [shift, of_apply, mul_ite, mul_one, mul_zero, ← ite_and]
    split_ifs with h
    · rw [sum_eq_single ⟨j + 1, by omega⟩ (fun l _ ne => ite_eq_right fun h => ne (Fin.ext h.1)) (by simp)]
      exact ite_eq_left ⟨rfl, by simp only; omega⟩
    · exact sum_eq_zero fun l _ => ite_eq_right (by omega)

open Polynomial in
theorem aeval_shift_eq_zero_iff (p : K[X]) : aeval (shift K M) p = 0 ↔ X ^ M ∣ p := by
  refine ⟨fun h => X_pow_dvd_iff.2 fun d hd => ?_, ?_⟩
  · have := congrFun₂ h ⟨d, hd⟩ ⟨0, by omega⟩
    rw [aeval_eq_sum_range' (n := p.natDegree + M + 1) (by omega)] at this
    simpa [Matrix.sum_apply, shift_pow_apply, show d < p.natDegree + M + 1 by omega] using this
  · rintro ⟨q, rfl⟩
    have : shift K M ^ M = 0 := Matrix.ext fun i j => (shift_pow_apply M i j).trans (ite_eq_right (by omega))
    simp [this]

open MvPolynomial in
theorem totalDegree_mono_le {σ : Type} {x : ℕ → MvPolynomial σ K} (hx : ∀ i, (x i).totalDegree ≤ 1) (hℓ : 0 < ℓ) (k : ℕ) :
    (mono ℓ x r k).totalDegree ≤ k := by
  have pow (i n : ℕ) : (x i ^ n).totalDegree ≤ n := (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left n (hx i))
  induction r generalizing k with
  | zero => exact pow 0 k
  | succ r ih =>
    refine (totalDegree_mul _ _).trans (le_trans ?_ (Nat.div_add_mod k ℓ).le)
    exact add_le_add ((ih _).trans (Nat.le_mul_of_pos_left _ hℓ)) (pow _ _)

open MvPolynomial in
theorem totalDegree_term_le (hℓ : 0 < ℓ) (u : Unknown ℓ r D) :
    (term ℓ D (X : Fin (r + 1) → MvPolynomial (Fin (r + 1)) K) u).totalDegree ≤ termDegree ℓ r D := by
  have pow {p : MvPolynomial (Fin (r + 1)) K} {d m n : ℕ} (h : p.totalDegree ≤ d) (le : m ≤ n) :
      (p ^ m).totalDegree ≤ n * d := (totalDegree_pow _ _).trans (Nat.mul_le_mul le h)
  have monomial (k : ℕ) : (monomialAt ℓ (X : Fin (r + 1) → MvPolynomial _ K) k).totalDegree ≤ k :=
    totalDegree_mono_le (fun i => by split_ifs <;> simp) hℓ k
  have denom : (denom ℓ (X : Fin (r + 1) → MvPolynomial _ K)).totalDegree ≤ ℓ ^ (r + 1) * ℓ :=
    pow (totalDegree_add_le ((pow (totalDegree_X_le 0) le_rfl).trans_eq (mul_one ℓ)) ((totalDegree_X_le 0).trans hℓ)) le_rfl
  obtain k | k := u
  · exact (pow ((monomial k).trans (by omega)) le_rfl).trans (Nat.le_add_right _ _)
  · refine (totalDegree_mul _ _).trans ((add_le_add (pow denom (Nat.sub_le _ 1)) (monomial k)).trans ?_)
    simp only [termDegree, mul_add]
    omega

/-- The value of a quotient. -/
theorem hasValue_of_mul {F : Type} [Field F] [Algebra K F] {P : Place K F} {f g : F} {b c : K} (hg : P.HasValue g b)
    (hb : b ≠ 0) (h : P.HasValue (g * f) c) : P.HasValue f (c / b) := by
  have ⟨g0, unit⟩ := P.ord_add_of_mem (f := algebraMap K F b) (by simpa using hb)
    (Place.mem_of_le hg (by simp [P.ord_const]))
  rw [add_sub_cancel] at g0 unit
  have zero := h.sub (hg.mul (P.hasValue_const (c / b)))
  rw [mul_div_cancel₀ _ hb, sub_self, ← mul_sub, Place.hasValue_zero_iff] at zero
  rwa [Place.mul_mem_iff g0, unit, P.ord_const] at zero

namespace Level

variable (X : Level K ℓ r)

/-- The system says that the relation holds in the function field. -/
theorem system_mulVec_eq_zero_iff (hℓ : 2 ≤ ℓ) (v : Unknown ℓ r D → K) :
    system K ℓ r D (precision ℓ r D) *ᵥ v = 0 ↔ ∑ u, v u • term ℓ D X.coords u = 0 := by
  have test := X.aeval_eq_zero_iff hℓ (Φ := ∑ u, v u • term ℓ D MvPolynomial.X u) (M := precision ℓ r D)
    (MvPolynomial.totalDegree_finsetSum_le fun u _ =>
      (MvPolynomial.totalDegree_smul_le _ _).trans (totalDegree_term_le (by omega) u)) (Nat.lt_succ_self _)
  simp only [← aeval_shift_eq_zero_iff, map_sum, map_smul, map_term, map_series, MvPolynomial.aeval_X,
    Polynomial.aeval_X] at test
  rw [test, ← Matrix.ext_iff, _root_.funext_iff]
  simp [system, mulVec, dotProduct, Matrix.sum_apply, mul_comm (v _)]

variable [Fintype K]

/-- A fraction is evaluated at a point by substituting the point's coordinates. -/
theorem hasValue_fraction {f : X.F} {v : Unknown ℓ r D → K} (h : denom ℓ X.coords * f = numerator v X.coords)
    (a : Fin N → Point K ℓ r) (i : Fin N) : (X.placeAt (a i)).HasValue f ((evaluation ℓ D (a · |>.1) *ᵥ v) i) := by
  have coords := X.hasValue_placeAt (a i).2.2
  generalize X.placeAt (a i) = P at coords
  have monomial (k : ℕ) : P.HasValue (monomialAt ℓ X.coords k) (monomialAt ℓ (a i).1 k) :=
    mono_rel (by simpa using P.hasValue_const 1) .mul (fun j hj => by simpa only [dite_eq_left hj] using coords _) k
  have below : P.HasValue (denom ℓ X.coords) (denom ℓ (a i).1) := (((coords 0).pow ℓ).add (coords 0)).pow _
  have above : P.HasValue (denom ℓ X.coords * f) (∑ k, v (.inl k) * monomialAt ℓ (a i).1 k) :=
    h ▸ .sum fun k _ => (monomial k).smul _
  convert hasValue_of_mul below (pow_ne_zero _ (a i).2.1) above
  simp [evaluation, mulVec, dotProduct, Fintype.sum_sum_type, sum_div, mul_div_assoc, mul_comm (_ / _)]

/-- **The rows of `generator` span the evaluation code of `L(D P∞)`.** -/
theorem mem_ofGenerator_iff (hK : IsSquareField K ℓ) (a : Fin N → Point K ℓ r) (c : Fin N → K) :
    c ∈ LinearCode.ofGenerator (generator ℓ D (a · |>.1)) ↔
      ∃ f ∈ riemannRoch (Finsupp.single X.infinity D), ∀ i, (X.placeAt (a i)).HasValue f (c i) := by
  simp only [LinearCode.mem_ofGenerator, generator, vecMul_transpose, ← mulVec_mulVec,
    X.mem_riemannRoch_iff hK.two_le hK.card, ← X.system_mulVec_eq_zero_iff hK.two_le]
  constructor
  · rintro ⟨w, rfl⟩
    have h := mul_div_cancel₀ (numerator (kernelProjection (system K ℓ r D (precision ℓ r D)) *ᵥ w) X.coords)
      (X.denom_ne_zero hK.two_le)
    exact ⟨_, ⟨_, by rw [mulVec_mulVec, mul_kernelProjection, zero_mulVec], h⟩, X.hasValue_fraction h a⟩
  · rintro ⟨f, ⟨v, solves, h⟩, values⟩
    exact ⟨v, funext fun i => by rw [kernelProjection_mulVec _ solves]; exact (X.hasValue_fraction h a i).unique (values i)⟩

end Level

/-! ## It takes polynomial time -/

/-- A monomial is computed by a loop over the digits of its index. -/
theorem mono_eq_foldl {R : Type} [Monoid R] (x : ℕ → R) (k : ℕ) :
    mono ℓ x r k = (List.range r).foldl (fun m i => m * x (i + 1) ^ (k / ℓ ^ (r - (i + 1)) % ℓ)) (x 0 ^ (k / ℓ ^ r)) := by
  suffices ∀ s ≤ r, mono ℓ x s (k / ℓ ^ (r - s)) =
      (List.range s).foldl (fun m i => m * x (i + 1) ^ (k / ℓ ^ (r - (i + 1)) % ℓ)) (x 0 ^ (k / ℓ ^ r)) by
    simpa using this r le_rfl
  intro s hs
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [List.range_succ, List.foldl_append, ← ih (by omega), show r - s = r - (s + 1) + 1 by omega, pow_succ,
      ← Nat.div_div_eq_div_mul]
    rfl

section Time

variable [Fintype K] [Coded K] {α : Type} {e : α → Tree} {r D N M k n i : α → ℕ}

theorem ptime_div_pow (hk : PTime e k) (hn : PTime e n) : PTime e fun x => k x / ℓ ^ n x :=
  .natRecurrence (σ := fun x i => k x / ℓ ^ i) (f := fun _ _ m => m / ℓ) (fun _ _ _ => (Nat.div_div_eq_div_mul ..).symm) hn
    (by simpa using hk) (by polytime) hk.pbound fun _ _ _ => Nat.div_le_self _ _

theorem ptime_monomialAt {a : ∀ x, Fin (r x + 1) → K} (hr : PTime e r) (ha : PTime e a) (hk : PTime e k) :
    PTime e fun x => monomialAt ℓ (a x) (k x) := by
  simp only [monomialAt, mono_eq_foldl]
  polytime [ptime_div_pow]

theorem ptime_monomialAt_matrix {a : ∀ x, Fin (r x + 1) → Matrix (Fin (M x)) (Fin (M x)) K} (hM : PTime e M)
    (hr : PTime e r) (ha : PTime e a) (hk : PTime e k) : PTime e fun x => monomialAt ℓ (a x) (k x) := by
  simp only [monomialAt, mono_eq_foldl]
  polytime [ptime_div_pow]

theorem ptime_contraction {A B : ∀ x, Matrix (Fin (M x)) (Fin (M x)) K} (hM : PTime e M) (hA : PTime e A) (hB : PTime e B) :
    PTime e fun x => contraction ℓ (A x) (B x) := by
  polytime [PTime.sub']

theorem ptime_series (hM : PTime e M) (hn : PTime e n) (hi : PTime e i) :
    PTime e fun x => series ℓ (n x) (shift K (M x)) (i x) := by
  polytime [ptime_contraction]

theorem ptime_system (hM : PTime e M) (hr : PTime e r) (hJ : PTime e fun x => ℓ ^ r x) (hD : PTime e D) :
    PTime e fun x => system K ℓ (r x) (D x) (M x) := by
  have : PTime e fun x => ℓ ^ (r x + 1) := by simp only [pow_succ]; polytime
  have columns (A : ∀ x, Unknown ℓ (r x) (D x) → Matrix (Fin (M x)) (Fin (M x)) K) (hA : PTime e A) :
      PTime e fun x => Matrix.of fun (p : Fin (M x) × Fin (M x)) u => A x u p.1 p.2 := by polytime
  exact columns _ (by polytime [ptime_monomialAt_matrix, ptime_series])

/-- **The generator matrix is computed in time polynomial in `ℓ ^ r`, `D` and the number of points.** -/
theorem ptime_generator {a : ∀ x, Fin (N x) → Fin (r x + 1) → K} (hr : PTime e r) (hJ : PTime e fun x => ℓ ^ r x)
    (hD : PTime e D) (hN : PTime e N) (ha : PTime e a) : PTime e fun x => generator ℓ (D x) (a x) := by
  have : PTime e fun x => ℓ ^ (r x + 1) := by simp only [pow_succ]; polytime
  have := ptime_system (K := K) (M := fun x => precision ℓ (r x) (D x)) (by polytime) hr hJ hD
  polytime [ptime_monomialAt]

end Time

end PermutedCodes.Tower
