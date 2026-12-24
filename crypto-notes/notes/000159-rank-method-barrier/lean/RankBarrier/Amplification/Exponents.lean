import RankBarrier.Background.Generic
import Shared.LinearAlgebra.Determinant

/-!
# The exponents of a matrix of polynomials (Section 5.1)

Over power series in `t`, a square matrix `M(t)` can be brought to diagonal form, with entries `t^σ₁, …, t^σ_R`. The
argument needs only two statistics of these *exponents*, and both are dimensions of spaces of solutions of
`M u ≡ 0 (mod t^j)`. So we define them in that way, and do without the normal form.

* `exponentsAtLeast M j`, the number of exponents `σ ≥ j`, is the dimension of the space of values `u(0)`.
* `deficit M j`, which is `∑ min (j, σ) = jR - r_j`, is the dimension of the space of solutions modulo `t^j`.
-/

noncomputable section

namespace RankBarrier

open Matrix Polynomial Module

variable {S T K m n : Type} [CommRing S] [CommRing T] [Field K] {j : ℕ}

/-! ## Polynomials modulo `t^j` -/

/-- The value at `t = 0` of a vector of polynomials. -/
def atZero : (n → S[X]) →ₗ[S] n → S := (lcoeff S 0).compLeft n

/-- The first `j` coefficients of a vector of polynomials. -/
def jet (j : ℕ) : (n → S[X]) →ₗ[S] n × Fin j → S := .pi fun x => lcoeff S x.2 ∘ₗ .proj x.1

@[simp] theorem atZero_apply (u : n → S[X]) (b : n) : atZero u b = (u b).coeff 0 := rfl

@[simp] theorem jet_apply (u : n → S[X]) (x : n × Fin j) : jet j u x = (u x.1).coeff x.2 := rfl

theorem jet_eq_zero_iff {u : n → S[X]} : jet j u = 0 ↔ ∃ w : n → S[X], u = (X ^ j : S[X]) • w := by
  constructor
  · intro h
    choose w hw using fun b => (X_pow_dvd_iff (f := u b)).2 fun k hk => congrFun h (b, ⟨k, hk⟩)
    exact ⟨w, _root_.funext hw⟩
  · rintro ⟨w, rfl⟩
    exact _root_.funext fun x => X_pow_dvd_iff.1 (dvd_mul_right _ _) _ x.2.2

theorem exists_jet_eq (c : n × Fin j → S) : ∃ u : n → S[X], jet j u = c ∧ ∀ b, ∀ k ≥ j, (u b).coeff k = 0 := by
  refine ⟨fun b => ∑ k : Fin j, monomial k (c (b, k)), ?_, fun b k hk => ?_⟩
  · ext x
    simp [finsetSum_coeff, coeff_monomial, Fin.val_inj]
  · rw [finsetSum_coeff]
    exact Finset.sum_eq_zero fun i _ => by rw [coeff_monomial, ite_eq_right (by omega)]

/-- The matrix of the map `N_j` that `M` induces on vectors of polynomials modulo `t^j`. -/
def toeplitz (M : Matrix m n S[X]) (j : ℕ) : Matrix (m × Fin j) (n × Fin j) S :=
  .of fun x y => (M x.1 y.1 * X ^ (y.2 : ℕ)).coeff x.2

theorem toeplitz_map (M : Matrix m n S[X]) (φ : S →+* T) :
    (toeplitz M j).map φ = toeplitz (M.map (Polynomial.map φ)) j := by
  ext
  simp [toeplitz, coeff_mul_X_pow', apply_ite φ]

variable [Fintype n]

theorem toeplitz_mulVec_jet (M : Matrix m n S[X]) (u : n → S[X]) : toeplitz M j *ᵥ jet j u = jet j (M *ᵥ u) := by
  have entry (p q : S[X]) (i : Fin j) : ∑ k : Fin j, (p * X ^ (k : ℕ)).coeff i * q.coeff k = (p * q).coeff i := by
    rw [mul_comm p q, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun k l => q.coeff k * p.coeff l,
      Fin.sum_univ_eq_sum_range (fun k => coeff (p * X ^ k : S[X]) i * q.coeff k) j]
    simp only [coeff_mul_X_pow', ite_mul, zero_mul, ← Finset.sum_filter]
    exact Finset.sum_congr (by ext; simp; omega) fun _ _ => mul_comm _ _
  ext x
  simp [toeplitz, mulVec, dotProduct, Fintype.sum_prod_type, finsetSum_coeff, entry]

/-- The solutions of `M u = 0` modulo `t^j`. -/
abbrev kernelModulo (M : Matrix m n S[X]) (j : ℕ) : Submodule S (n × Fin j → S) := LinearMap.ker (toeplitz M j).mulVecLin

theorem jet_mem_kernelModulo {M : Matrix m n S[X]} {u : n → S[X]} :
    jet j u ∈ kernelModulo M j ↔ ∃ w : m → S[X], M *ᵥ u = (X ^ j : S[X]) • w := by
  rw [LinearMap.mem_ker, mulVecLin_apply, toeplitz_mulVec_jet, jet_eq_zero_iff]

/-- The values at `t = 0` of the solutions of `M u ≡ 0 (mod t^j)`. -/
def initialValues (M : Matrix m n S[X]) (j : ℕ) : Submodule S (n → S) := ((kernelModulo M j).comap (jet j)).map atZero

theorem mem_initialValues {M : Matrix m n S[X]} {u₀ : n → S} :
    u₀ ∈ initialValues M j ↔ ∃ (u : n → S[X]) (w : m → S[X]), M *ᵥ u = (X ^ j : S[X]) • w ∧ atZero u = u₀ := by
  simp only [initialValues, Submodule.mem_map, Submodule.mem_comap, jet_mem_kernelModulo, exists_and_right]

theorem initialValues_succ_le (M : Matrix m n S[X]) (j : ℕ) : initialValues M (j + 1) ≤ initialValues M j := fun _ h =>
  let ⟨u, w, hu, e⟩ := mem_initialValues.1 h
  mem_initialValues.2 ⟨u, (X : S[X]) • w, by rw [hu, pow_succ, mul_smul], e⟩

/-! ## Counting exponents -/

/-- The number of exponents of `M` that are at least `j`. -/
def exponentsAtLeast (M : Matrix m n K[X]) (j : ℕ) : ℕ := finrank K (initialValues M j)

/-- The number `n_j` of exponents of `M` that are equal to `j`. -/
def exponentsEqual (M : Matrix m n K[X]) (j : ℕ) : ℕ := exponentsAtLeast M j - exponentsAtLeast M (j + 1)

/-- The amount `jR - r_j` by which `M` falls short of full rank modulo `t^j`. -/
def deficit (M : Matrix m n K[X]) (j : ℕ) : ℕ := finrank K (kernelModulo M j)

theorem exponentsEqual_add_exponentsAtLeast (M : Matrix m n K[X]) (j : ℕ) :
    exponentsEqual M j + exponentsAtLeast M (j + 1) = exponentsAtLeast M j :=
  Nat.sub_add_cancel (Submodule.finrank_mono (initialValues_succ_le M j))

/-- Every unit of rank that is missing at `t = 0` is a positive exponent, either at most `J` or larger. -/
theorem card_le_rank_add_exponents (M : Matrix m n K[X]) (J : ℕ) : Fintype.card n ≤
    (M.map (coeff · 0)).rank + ∑ j ∈ Finset.Icc 1 J, exponentsEqual M j + exponentsAtLeast M (J + 1) := by
  induction J with
  | zero =>
    have : LinearMap.ker (M.map (coeff · 0)).mulVecLin ≤ initialValues M 1 := fun u₀ h => by
      obtain ⟨w, hw⟩ := (jet_eq_zero_iff (j := 1) (u := M *ᵥ fun b => C (u₀ b))).1 <| _root_.funext fun x => by
        simpa [mulVec, dotProduct, finsetSum_coeff] using congrFun (LinearMap.mem_ker.1 h) x.1
      exact mem_initialValues.2 ⟨_, w, hw, by ext; simp⟩
    rw [← rank_add_finrank_ker (M.map (coeff · 0))]
    simpa [exponentsAtLeast] using Submodule.finrank_mono this
  | succ J ih =>
    have := exponentsEqual_add_exponentsAtLeast M (J + 1)
    rw [Finset.sum_Icc_succ_top (by omega)]
    omega

/-- The solutions modulo `t^(j+1)` with initial value zero include `t` times the solutions modulo `t^j`. -/
theorem deficit_add_exponentsAtLeast_le (M : Matrix m n K[X]) (j : ℕ) :
    deficit M j + exponentsAtLeast M (j + 1) ≤ deficit M (j + 1) := by
  let head := LinearMap.funLeft K K fun b : n => (b, (0 : Fin (j + 1)))
  let tail := LinearMap.funLeft K K fun x : n × Fin j => (x.1, x.2.succ)
  have values : initialValues M (j + 1) ≤ (kernelModulo M (j + 1)).map head := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨jet (j + 1) u, hu, rfl⟩
  have shifts : kernelModulo M j ≤ (kernelModulo M (j + 1) ⊓ LinearMap.ker head).map tail := fun c hc => by
    obtain ⟨u, rfl, -⟩ := exists_jet_eq c
    obtain ⟨w, hw⟩ := jet_mem_kernelModulo.1 hc
    refine ⟨jet (j + 1) ((X : K[X]) • u), ⟨jet_mem_kernelModulo.2 ⟨w, ?_⟩, LinearMap.mem_ker.2 ?_⟩, ?_⟩
    · rw [mulVec_smul, hw, pow_succ', mul_smul]
    · ext; simp [head]
    · ext; simp [tail]
  have := Submodule.finrank_map_add_finrank_inf_ker head (kernelModulo M (j + 1))
  have := Submodule.finrank_mono values
  have := (Submodule.finrank_mono shifts).trans (Submodule.finrank_map_le _ _)
  unfold deficit exponentsAtLeast
  omega

/-- Each exponent `σ ≥ j` contributes `j` to the deficit. -/
theorem mul_exponentsAtLeast_le (M : Matrix m n K[X]) (j : ℕ) : j * exponentsAtLeast M j ≤ deficit M j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have := deficit_add_exponentsAtLeast_le M j
    rw [← exponentsEqual_add_exponentsAtLeast, mul_add] at ih
    rw [Nat.succ_mul]
    omega

/-- **The exponents sum to at most `aR`** (inequality (5.2)). A solution modulo `t^j` whose top `a` coefficients vanish is
an exact solution, and hence zero. -/
theorem deficit_le [DecidableEq n] {M : Matrix n n K[X]} {a : ℕ} (det : M.det ≠ 0)
    (degree : ∀ b c, (M b c).natDegree ≤ a) (j : ℕ) : deficit M j ≤ a * Fintype.card n := by
  rcases Nat.eq_zero_or_pos j with rfl | pos
  · exact (Submodule.finrank_le_card _).trans (by simp)
  let top := LinearMap.funLeft K K fun x : n × Fin a => (x.1, (⟨j - 1 - x.2, by omega⟩ : Fin j))
  by_contra large
  obtain ⟨c, hc, ne, zero⟩ := top.exists_mem_ne_zero_map_eq_zero (S := kernelModulo M j)
    (by simpa [deficit, mul_comm] using large)
  obtain ⟨u, rfl, high⟩ := exists_jet_eq c
  have short (b : n) (k : ℕ) (hk : j ≤ k + a) : (u b).coeff k = 0 := by
    rcases le_or_gt j k with h | h
    · exact high b k h
    · have : (u b).coeff (j - 1 - (j - 1 - k)) = 0 := congrFun zero (b, ⟨j - 1 - k, by omega⟩)
      rwa [Nat.sub_sub_self (by omega)] at this
  have exact : M *ᵥ u = 0 := _root_.funext fun b => Polynomial.ext fun k => by
    rcases lt_or_ge k j with h | h
    · exact congrFun ((toeplitz_mulVec_jet M u).symm.trans hc) (b, ⟨k, h⟩)
    simp only [mulVec, dotProduct, finsetSum_coeff, coeff_mul, Pi.zero_apply, coeff_zero]
    refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun x hx => ?_
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    rcases lt_or_ge a x.1 with h' | h'
    · rw [coeff_eq_zero_of_natDegree_lt ((degree b c).trans_lt h'), zero_mul]
    · rw [short c x.2 (by omega), mul_zero]
  exact det (exists_mulVec_eq_zero_iff.1 ⟨u, fun h => ne (by rw [h, map_zero]), exact⟩)

end RankBarrier
