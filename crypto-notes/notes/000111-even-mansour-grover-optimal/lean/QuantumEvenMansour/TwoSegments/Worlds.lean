import QuantumEvenMansour.TwoSegments.Coupling

/-! # States of the two worlds, and distances between them

Γ acts on each amplitude of the attacker separately. Here we put the amplitudes together. -/

noncomputable section
namespace QuantumEvenMansour.Majority
open Equiv Finset Matrix
open Fintype (card)
open scoped BigOperators

/-! ## Distance with respect to a density -/

section Distance
variable {Ω ι κ : Type} [Fintype Ω] [Fintype ι] [Fintype κ] {w : Ω → ℝ}

/-- The root mean square of `f - g`, when `ω` has the density `w`. -/
def distance (w : Ω → ℝ) (f g : Ω → ι → ℝ) : ℝ := √(𝔼 ω : Ω, w ω * sqLen (f ω - g ω))

theorem distance_self (f : Ω → ι → ℝ) : distance w f f = 0 := by simp [distance]

theorem distance_triangle (hw : ∀ ω, 0 ≤ w ω) (f g h : Ω → ι → ℝ) : distance w f h ≤ distance w f g + distance w g h := by
  have scale (ω : Ω) (v : ι → ℝ) : sqLen (√(w ω) • v) = w ω * sqLen v := by
    simp only [sqLen, Pi.smul_apply, smul_eq_mul, mul_pow, Real.sq_sqrt (hw ω), Finset.mul_sum]
  simpa only [distance, ← smul_add, sub_add_sub_cancel, scale] using
    sqrt_expect_sqLen_add_le (fun ω => √(w ω) • (f ω - g ω)) fun ω => √(w ω) • (g ω - h ω)

theorem distance_mulVec_le (hw : ∀ ω, 0 ≤ w ω) {M : Ω → Matrix κ ι ℝ} (hM : ∀ ω, IsContraction (M ω)) (f g : Ω → ι → ℝ) :
    distance w (fun ω => M ω *ᵥ f ω) (fun ω => M ω *ᵥ g ω) ≤ distance w f g :=
  Real.sqrt_le_sqrt <| expect_le_expect fun ω _ => mul_le_mul_of_nonneg_left (by rw [← mulVec_sub]; exact hM ω _) (hw ω)

theorem distance_mul_le (hw : ∀ ω, 0 ≤ w ω) {a : Ω → ι → ℝ} (ha : ∀ ω i, |a ω i| ≤ 1) (f g : Ω → ι → ℝ) :
    distance w (fun ω i => a ω i * f ω i) (fun ω i => a ω i * g ω i) ≤ distance w f g :=
  Real.sqrt_le_sqrt <| expect_le_expect fun ω _ => mul_le_mul_of_nonneg_left
    ((congrArg sqLen (funext fun _ => (mul_sub _ _ _).symm)).trans_le (sqLen_mul_le (ha ω) (f ω - g ω))) (hw ω)

end Distance

/-! ## The two worlds -/

/-- A sample of the real world: the key, the two shuffles and the two segments. -/
abbrev Sample (Key : Type) (ℓ : ℕ) (X : Type) : Type := Key × (Perm X × Perm X) × Layers ℓ X × Layers ℓ X

variable {X Key ι κ : Type} [Fintype X] [DecidableEq X] [AddCommGroup X] {ℓ s : ℕ} {R : Finset (Fin ℓ)}
  {k : Key → Bool → ℕ → X} {E : Key → Perm X}

/-- The state `ψ`, run in the real world. -/
def inReal (k : Key → Bool → ℕ → X) (ψ : (Bool × Fin ℓ → Perm X) → ι → ℝ) : Sample Key ℓ X → ι → ℝ :=
  fun ω => ψ (allRounds (k ω.1) ω.2.2)

/-- The state `f` of the ideal world, after Γ has made the lie true. -/
def madeTrue (k : Key → Bool → ℕ → X) (R : Finset (Fin ℓ)) (f : Key → (Bool × Fin ℓ → Perm X) → ι → ℝ) :
    Sample Key ℓ X → ι → ℝ :=
  fun ω i => Γ R ω.2.1 (fun H => f ω.1 (allRounds (k ω.1) H) i) ω.2.2

theorem madeTrue_const (odd : #R % 2 = 1) (v : ι → ℝ) : madeTrue k R (fun _ _ => v) = fun _ => v :=
  funext fun _ => funext fun _ => Γ_const odd _ _ _

/-- Γ commutes with the attacker's own operations. -/
theorem madeTrue_mulVec [Fintype ι] (M : Key → Matrix κ ι ℝ) (f : Key → (Bool × Fin ℓ → Perm X) → ι → ℝ) :
    madeTrue k R (fun K P => M K *ᵥ f K P) = fun ω => M ω.1 *ᵥ madeTrue k R f ω := by
  funext ω j
  have combination : (fun H => (M ω.1 *ᵥ f ω.1 (allRounds (k ω.1) H)) j) =
      ∑ i, M ω.1 j i • fun H => f ω.1 (allRounds (k ω.1) H) i := by
    funext H
    rw [Finset.sum_apply]
    rfl
  simp only [madeTrue, combination, map_sum, map_smul, Finset.sum_apply]
  rfl

variable [Fintype Key] [Fintype ι] [Fintype κ]

/-- Distance in the real world, where the segments compute `E K`. -/
abbrev realDistance (E : Key → Perm X) (f g : Sample Key ℓ X → ι → ℝ) : ℝ :=
  distance (fun ω => density (E ω.1) ω.2.2) f g

theorem realDistance_triangle (f g h : Sample Key ℓ X → ι → ℝ) :
    realDistance E f h ≤ realDistance E f g + realDistance E g h :=
  distance_triangle (fun _ => density_nonneg _ _) f g h

/-- Γ preserves distances. -/
theorem realDistance_madeTrue (odd : #R % 2 = 1) (f g : Key → (Bool × Fin ℓ → Perm X) → ι → ℝ) :
    realDistance E (madeTrue k R f) (madeTrue k R g) =
      √(𝔼 K : Key, 𝔼 P : Bool × Fin ℓ → Perm X, sqLen (f K P - g K P)) := by
  refine congrArg Real.sqrt ((expect_prod_type _).trans (expect_congr rfl fun K _ => ?_))
  simp only [sqLen, Finset.mul_sum, expect_sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have isometry := expect_density_mul_Γ_sq odd (E K)
    ((fun H => f K (allRounds (k K) H) i) - fun H => g K (allRounds (k K) H) i)
  simp only [map_sub] at isometry
  exact (expect_prod_type _).trans (isometry.trans (expect_allRounds (k K) fun P => (f K P - g K P) i ^ 2))

/-- A query almost commutes with Γ. -/
theorem realDistance_query_le {f : Key → (Bool × Fin ℓ → Perm X) → ι → ℝ} {x : ι → Point (Bool × Fin ℓ) X} {φ : ι → X → ℝ}
    {p : ι → ℝ} {γ : ℝ} (odd : #R = 2 * s + 1) (hφ : ∀ i y, |φ i y| ≤ 1) (total : ∑ i, p i ≤ γ)
    (small : ∀ i, InfluenceAtMost k R s (fun K P => f K P i) (x i) (p i)) :
    realDistance E (fun ω i => φ i (answer (allRounds (k ω.1) ω.2.2) (x i)) * madeTrue k R f ω i)
      (madeTrue k R fun K => query x φ (f K)) ≤ 5 * √γ := by
  have nonneg : 0 ≤ γ := (sum_nonneg fun i _ => (small i).1).trans total
  refine Real.sqrt_le_iff.2 ⟨by positivity, le_trans (b := ∑ i, 24 * p i) ?_ ?_⟩
  · rw [expect_congr rfl fun ω _ => congrArg _ (sqLen_sub_comm _ _)]
    simp only [sqLen, Finset.mul_sum, expect_sum_comm]
    refine sum_le_sum fun i _ => le_of_eq_of_le ?_ (expect_density_mul_commutator_sq_le odd (hφ i) (small i) E)
    exact (expect_prod_type _).trans (expect_congr rfl fun K _ => expect_prod_type _)
  · rw [← Finset.mul_sum, mul_pow, Real.sq_sqrt nonneg]
    linarith

/-- The length of a state of the real world. -/
theorem realDistance_zero (g : Key → (Bool × Fin ℓ → Perm X) → ι → ℝ) :
    realDistance E (fun ω => inReal k (g ω.1) ω) (fun _ => 0) = √(𝔼 K : Key, 𝔼 P : Bool × Fin ℓ → Perm X,
      if twoSegments (k K) P = E K then card (Perm X) * sqLen (g K P) else 0) := by
  refine congrArg Real.sqrt ((expect_prod_type _).trans (expect_congr rfl fun K _ => ?_))
  rw [expect_prod_type, ← expect_allRounds (k K)]
  simp only [inReal, Fintype.expect_const, sub_zero]
  refine expect_congr rfl fun H _ => ?_
  have computes : twoSegments (k K) (allRounds (k K) H) = endToEnd H.2 * endToEnd H.1 := by
    rw [← segment_rounds (k K true) H.2, ← segment_rounds (k K false) H.1]
    rfl
  rw [computes, density, ite_mul, zero_mul]

end QuantumEvenMansour.Majority
