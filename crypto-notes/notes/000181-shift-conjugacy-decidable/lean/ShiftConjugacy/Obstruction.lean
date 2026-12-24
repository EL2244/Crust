import ShiftConjugacy.Periods
import ShiftConjugacy.Obstruction.Numbering
import ShiftConjugacy.Obstruction.SignedSteps
import ShiftConjugacy.Obstruction.Wagoner
/-!
# The obstruction (Section 11)

Every shift equivalence over ℤ has a residue modulo k for each k. The residues add under composition, and their class in
the obstruction group is 0 if the equivalence comes from a conjugacy. With `Obstruction/Computation`, which computes
them, this does the work of Proposition 11.6.

The residues come from counting periodic orbits, as the sign-gyration invariants of Kim, Roush and Wagoner. Gyration is
counted in the opposite direction to the paper's, so their class is the negative of the one in Definition 11.5.

1. A step RS → SR with R, S ≥ 0 is a conjugacy. Its number modulo k adds up how far it turns the orbits of length k,
   with half a turn for each odd permutation of the orbits of length k/2, k/4, … (`Necklaces`, `Readings`).
2. In this combination the naming of parallel edges does not matter (`Swap`, `Recodings`). So the number depends only on
   R and S, and it satisfies the triangle identity (`Regrouping`, `PositiveSteps`).
3. It is periodic in the entries, and so extends to entries of either sign (`Periodicity`, `SignedSteps`).
4. Over ℤ every shift equivalence is a product of steps. By the triangle identity, the sum of their numbers does not
   depend on the choice of steps (`Wagoner`).

A conjugacy cannot turn an orbit that does not exist, but a step with negative entries can appear to. That is the
obstruction.
-/
namespace ShiftConjugacy
open Matrix SignGyration
variable {ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
variable {A : Matrix ι ι ℤ} {B : Matrix κ κ ℤ} {C : Matrix μ μ ℤ} {R : Matrix ι κ ℤ} {R' : Matrix κ μ ℤ}

/-- **The sign-gyration numbers of steps over ℤ satisfy the triangle identity.** -/
noncomputable def signGyrationCocycle : Wagoner.Cocycle (∀ k, ZMod k) where
  step R S := stepClass (number _) (number _) R S
  triangle R R' S := by rw [stepClass_triangle _ (number _)]

/-- **Over ℤ, every shift equivalence is a product of steps.** -/
theorem IsEquivalence.signedSteps (h : IsEquivalence A B R) : SignedSteps A B R :=
  let ⟨_, _, h⟩ := h; Wagoner.signedSteps h

/-- The residues of the equivalence R: the sum of the sign-gyration numbers over any product of steps that gives R. -/
noncomputable def residue (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) (R : Matrix ι κ ℤ) : ∀ k, ZMod k :=
  signGyrationCocycle.value A B R

/-- The residues of a single step are its sign-gyration numbers. -/
theorem residue_step (R : Matrix ι κ ℤ) (S : Matrix κ ι ℤ) :
    residue (R * S) (S * R) R = stepClass (number ι) (number κ) R S := signGyrationCocycle.value_step R S

/-- **Residues add under composition.** -/
theorem residue_mul (h : IsEquivalence A B R) (h' : IsEquivalence B C R') :
    residue A C (R * R') = residue A B R + residue B C R' := signGyrationCocycle.value_mul h.signedSteps h'

theorem residue_one (A : Matrix ι ι ℤ) : residue A A 1 = 0 := signGyrationCocycle.value_one A

/-- A conjugacy can only turn and exchange orbits that exist. -/
theorem ob_eq_zero_of_steps (hA : Mixing A) (h : PositiveSteps A B R) : Ob.mk (orbits A) (residue A B R) = 0 := by
  obtain ⟨q, hq⟩ := hA.eventually_orbits_pos
  clear hA
  induction h with
  | step S hR hS hA hB =>
    obtain ⟨R, rfl⟩ := Nonneg.exists_nat hR
    obtain ⟨S, rfl⟩ := Nonneg.exists_nat hS
    subst hA hB
    rw [residue_step, stepClass_toInt]
    rw [← toInt_mul] at hq ⊢
    exact ob_natClass _ _ R S hq
  | trans s s' ih ih' =>
    rw [← s.isEquivalence.orbits_eq s.nonneg.1 s'.nonneg.1] at ih'
    rw [residue_mul s.isEquivalence s'.isEquivalence, Ob.mk_add, ih hq, ih' hq, add_zero]

/-- The shift map is a conjugacy, so powers of A do not change the class. Hence it depends only on the isomorphism of
dimension modules. -/
theorem ob_pow_mul (hA : Mixing A) (h : IsEquivalence A B R) (a : ℕ) :
    Ob.mk (orbits A) (residue A B (A ^ a * R)) = Ob.mk (orbits A) (residue A B R) := by
  rw [residue_mul (.pow A a) h, Ob.mk_add, ob_eq_zero_of_steps hA (.pow hA.nonneg a), zero_add]

/-- **The class of a realizable isomorphism is 0.** -/
theorem ob_eq_zero_of_realizable (hA : Mixing A) (h : IsEquivalence A B R) (h' : RealizableBySteps A B R) :
    Ob.mk (orbits A) (residue A B R) = 0 :=
  let ⟨a, steps⟩ := h'; (ob_pow_mul hA h a).symm.trans (ob_eq_zero_of_steps hA steps)

attribute [irreducible] residue

end ShiftConjugacy
