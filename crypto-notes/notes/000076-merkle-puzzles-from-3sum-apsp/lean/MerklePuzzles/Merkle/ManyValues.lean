import MerklePuzzles.Merkle.Planting
import MerklePuzzles.Merkle.Preimages

/-!
# The one-way function (Lemma 9.6)

The function gives the index and the value of each of `m` draws. Almost always one of the values is defined, and a
preimage of the whole contains a preimage of that one. The inverter calls the attacker once, where the paper repeats
her until she has a constant probability of success.
-/

noncomputable section
namespace MerklePuzzles.Merkle

variable {S J V : Type} (Φ : S → J → Option V) {m : ℕ}

/-- A draw is an index and a point. This hides the point, and shows its value. -/
def withValue (draw : S × J) : S × Option V := (draw.1, Φ draw.1 draw.2)

/-- **The one-way function.** -/
def manyValues (m : ℕ) (draws : Fin m → S × J) : Fin m → S × Option V := fun t => withValue Φ (draws t)

variable [Finite S] [Nonempty S] [Fintype J] [Nonempty J] [NeZero m]
  (attacker : (Fin m → S × Option V) → Law (Fin m → S × J))

/-- The inverter for `Φ` hides its challenge among draws of its own. -/
def invertOne (challenge : S × V) : Law J :=
  (oneOfMany (withValue Φ) attacker (challenge.1, some challenge.2)).map (·.2)

/-- **Lemma 9.6.** The first term is the probability that no value is defined. -/
theorem inversion_manyValues {β : ℝ} (h : AlmostInjective Φ β) :
    ((unif (Fin m → S × J)).ex fun d => (attacker (manyValues Φ m d)).pr (manyValues Φ m · = manyValues Φ m d)) ≤
      (3 / 4) ^ m + m * anyPreimage Φ (invertOne Φ attacker) := by
  have undefined : ((unif (S × J)).pr fun d => ¬ Φ d.1 d.2 ≠ none) ≤ 3 / 4 := by
    rw [← unif_prod_unif, Law.pr_prod']
    refine Law.ex_le_const _ fun x => ?_
    rw [Law.pr_not]
    linarith [h.defined x]
  have inverts : ((unif (S × J)).ex fun d => (oneOfMany (withValue Φ) attacker (withValue Φ d)).pr
      fun k => Φ d.1 d.2 ≠ none ∧ withValue Φ k = withValue Φ d) ≤ anyPreimage Φ (invertOne Φ attacker) := by
    rw [ex_unif_pair]
    refine Law.ex_mono _ fun s => Law.ex_mono _ fun x => ?_
    rw [invertsAt, show withValue Φ (s, x) = (s, Φ s x) from rfl]
    rcases Φ s x with _ | y
    · simp
    · rw [Option.elim_some, invertOne, Law.pr_map]
      refine Law.pr_mono _ fun k right => ?_
      obtain ⟨rfl, value⟩ := Prod.mk.inj right.2
      exact value
  calc _ ≤ _ := Law.ex_mono _ fun d => Law.pr_mono _ fun _ => congrFun
    _ ≤ _ := le_oneOfMany (withValue Φ) attacker (fun d => Φ d.1 d.2 ≠ none) fun d k => withValue Φ k = withValue Φ d
    _ ≤ _ := add_le_add (pow_le_pow_left₀ (Law.pr_nonneg ..) undefined m)
      (mul_le_mul_of_nonneg_left inverts (Nat.cast_nonneg m))

end MerklePuzzles.Merkle
