import QuantumEvenMansour.TwoSegments.Shuffle
import QuantumEvenMansour.TwoSegments.OnSegment
import QuantumEvenMansour.TwoSegments.Approximation

/-! # The map Γ from the ideal world to the real one

Each segment carries out its own uniform shuffle. The real world is the part in which the two segments compute the cipher
that the attacker was given. Either shuffle alone makes that conditioning harmless. So when a query touches one segment,
the shuffle of the other one lets us estimate the error with the permutations uniform. -/

noncomputable section
namespace QuantumEvenMansour.Majority
open Equiv Finset
open Fintype (card)
open scoped BigOperators
variable {X : Type} {ℓ s : ℕ} {R : Finset (Fin ℓ)}

/-- The round permutations of both segments. -/
def allRounds [AddCommGroup X] (k : Bool → ℕ → X) (H : Layers ℓ X × Layers ℓ X) : Bool × Fin ℓ → Perm X :=
  join false (rounds (k false) H.1) (rounds (k true) H.2)

theorem allRounds_pair [AddCommGroup X] (k : Bool → ℕ → X) (b : Bool) (own other : Layers ℓ X) :
    allRounds k (pair b own other) = join b (rounds (k b) own) (rounds (k (!b)) other) := by
  funext ⟨b', c⟩
  cases b <;> cases b' <;> rfl

variable [Fintype X] [DecidableEq X]

/-- The product of all the majorities. -/
def Γ (R : Finset (Fin ℓ)) (ρ : Perm X × Perm X) : Operator (Layers ℓ X × Layers ℓ X) :=
  onSegment true (shuffle R ρ.2) * onSegment false (shuffle R ρ.1)

theorem Γ_pair (b : Bool) (ρ ρ' : Perm X) :
    Γ R (pair b ρ ρ') = onSegment (!b) (shuffle R ρ') * onSegment b (shuffle R ρ) := by
  cases b
  exacts [rfl, onSegment_comm _ _]

theorem Γ_const (odd : #R % 2 = 1) (ρ : Perm X × Perm X) (a : ℝ) (H : Layers ℓ X × Layers ℓ X) :
    Γ R ρ (fun _ => a) H = a := by
  change shuffle R ρ.2 (fun _ => shuffle R ρ.1 (fun _ => a) H.1) H.2 = a
  rw [shuffle_const odd, shuffle_const odd]

/-- The density of the segments that compute `E`, with respect to the uniform ones. -/
def density (E : Perm X) (H : Layers ℓ X × Layers ℓ X) : ℝ := if endToEnd H.2 * endToEnd H.1 = E then card (Perm X) else 0

theorem density_nonneg (E : Perm X) (H : Layers ℓ X × Layers ℓ X) : 0 ≤ density E H := by
  unfold density
  split_ifs <;> positivity

/-- The shuffle of the other segment hides the conditioning. -/
theorem expect_density_mul_shuffle_sq (odd : #R % 2 = 1) (E : Perm X) (b : Bool) (g : Layers ℓ X × Layers ℓ X → ℝ) :
    𝔼 ρ : Perm X, 𝔼 H : Layers ℓ X × Layers ℓ X, density E H * onSegment (!b) (shuffle R ρ) g H ^ 2 =
      𝔼 other : Layers ℓ X, 𝔼 own : Layers ℓ X, g (pair b own other) ^ 2 := by
  simp only [expect_pair b, onSegment_other]
  rw [expect_comm]
  refine Eq.trans (expect_congr rfl fun own _ => ?_) (expect_comm _ _ _)
  obtain ⟨T, target⟩ : ∃ T : Perm X, ∀ other : Layers ℓ X,
      endToEnd (pair b own other).2 * endToEnd (pair b own other).1 = E ↔ endToEnd other = T := by
    cases b
    · exact ⟨E * (endToEnd own)⁻¹, fun _ => eq_mul_inv_iff_mul_eq.symm⟩
    · exact ⟨(endToEnd own)⁻¹ * E, fun _ => eq_inv_mul_iff_mul_eq.symm⟩
  simp only [density, target]
  exact expect_shuffle_sq_given odd T _

/-- Γ is an isometry from the ideal world to the real one. -/
theorem expect_density_mul_Γ_sq (odd : #R % 2 = 1) (E : Perm X) (f : Layers ℓ X × Layers ℓ X → ℝ) :
    𝔼 ρ : Perm X × Perm X, 𝔼 H : Layers ℓ X × Layers ℓ X, density E H * Γ R ρ f H ^ 2 =
      𝔼 H : Layers ℓ X × Layers ℓ X, f H ^ 2 := by
  rw [expect_pair (Z := Perm X) false]
  simp only [Γ_pair, Module.End.mul_apply, expect_density_mul_shuffle_sq odd, onSegment_own, expect_shuffle_sq odd,
    Fintype.expect_const]
  rw [expect_pair false, expect_comm]

variable [AddCommGroup X]

theorem expect_allRounds (k : Bool → ℕ → X) (f : (Bool × Fin ℓ → Perm X) → ℝ) :
    𝔼 H : Layers ℓ X × Layers ℓ X, f (allRounds k H) = 𝔼 P : Bool × Fin ℓ → Perm X, f P := by
  rw [← expect_comp (joinEquiv false) f, expect_prod_type, expect_prod_type, ← expect_rounds (ℓ := ℓ) (k false)]
  exact expect_congr rfl fun H _ => expect_rounds (k true) fun P => f (join false (rounds (k false) H) P)

/-- **Lemma 8.3.** Γ almost commutes with a query whose influence is small. -/
theorem expect_density_mul_commutator_sq_le {Key : Type} [Fintype Key] {k : Key → Bool → ℕ → X}
    {f : Key → (Bool × Fin ℓ → Perm X) → ℝ} {x : Point (Bool × Fin ℓ) X} {p : ℝ} {φ : X → ℝ} (odd : #R = 2 * s + 1)
    (hφ : ∀ y, |φ y| ≤ 1) (small : InfluenceAtMost k R s f x p) (E : Key → Perm X) :
    𝔼 K : Key, 𝔼 ρ : Perm X × Perm X, 𝔼 H : Layers ℓ X × Layers ℓ X, density (E K) H *
      commutatorWith (Γ R ρ) (fun H => φ (answer (allRounds (k K) H) x)) (fun H => f K (allRounds (k K) H)) H ^ 2 ≤
      24 * p := by
  obtain ⟨⟨b, j⟩, y⟩ := x
  have asked (K : Key) (own other : Layers ℓ X) :
      φ (answer (allRounds (k K) (pair b own other)) ((b, j), y)) = phase (k K b) (j, y) φ own := by
    simp only [allRounds_pair, phase, answer, join, ite_true]
  have other (K : Key) := commutatorWith_onSegment_other (u := fun H => φ (answer (allRounds (k K) H) ((b, j), y))) (asked K)
  have own (K : Key) := commutatorWith_onSegment_own (u := fun H => φ (answer (allRounds (k K) H) ((b, j), y))) (asked K)
  simp only [expect_pair (Z := Perm X) b, Γ_pair, commutatorWith_mul, other, add_zero,
    expect_density_mul_shuffle_sq (show #R % 2 = 1 by omega), own, allRounds_pair]
  rw [expect_comm]
  refine expect_le univ_nonempty fun ρ _ => ?_
  have oneSegment := expect_commutator_shuffle_sq_le (Θ := Key × Layers ℓ X) (k := fun θ => k θ.1 b) (x := (j, y))
    (f := fun θ own => f θ.1 (join b own (rounds (k θ.1 (!b)) θ.2))) odd hφ small.1
    (fun swapRound U few => le_of_eq_of_le (sum_congr rfl fun A _ => (expect_prod_type _).trans <|
      expect_congr rfl fun K _ => expect_rounds (k K (!b)) fun other =>
        influence (k K b) (fun own => f K (join b own other)) (j, y) A U)
      (small.2 swapRound U few)) ρ
  rwa [expect_prod_type] at oneSegment

end QuantumEvenMansour.Majority
