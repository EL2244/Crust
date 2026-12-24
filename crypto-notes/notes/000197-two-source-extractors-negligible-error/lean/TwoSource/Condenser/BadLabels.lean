import TwoSource.Condenser.Guarantees

/-!
# There are few ways to be bad (Section 11.3)

Badness is defined from the bottom up. It depends on the law of the sources, but not on the second input.
-/

noncomputable section

namespace TwoSource.Elections.Guarantees

variable {Ω ι α Label Seed Advice β : Type} [Fintype Seed] [Nonempty Seed] [Fintype Advice] [Fintype β] [Nonempty β]
  {E : Elections α Label Seed Advice β} {m u L : ℕ} (G : E.Guarantees m u L)

/-- The set `B₀`: a seed is bad if it is not good for one of the sources. -/
def BadSeed (μ : Law Ω) (X : ι → Ω → α) (seed : Seed) : Prop := ∃ i, ¬GoodSeed E.extract μ X i (2 * G.t) G.ε seed

/-- The sets `Bⱼ`: a label of level 1 is bad if too many of its seeds are, and a longer label is bad if too many of its
symbols are. -/
def BadLabel (B₀ : Seed → Prop) : ℕ → Label → Prop
  | 0, _ => False
  | 1, z => z ∈ G.labels 1 ∧ ¬AtMost G.e fun a => a < E.W ∧ B₀ (E.sample z a)
  | j + 2, f => f ∈ G.labels (j + 2) ∧ ¬AtMost G.e fun c => c < E.W * E.W ∧ BadLabel B₀ (j + 1) (E.symbol (j + 1) f c)

theorem badSeed_rare [Fintype ι] {μ : Law Ω} {X : ι → Ω → α} (few : Fintype.card ι ≤ u)
    (sources : ∀ i, μ.IsSource (X i) L) (distinct : ∀ ω ∈ μ.support, Function.Injective (X · ω)) :
    (unif Seed).pr (G.BadSeed μ X) ≤ u * G.ε := by
  have u_le : u ≤ G.t := (Nat.le_mul_of_pos_right u G.m_pos).trans G.outputs_le
  refine ((unif Seed).pr_exists_le_card_mul_const fun i =>
    G.voters Ω ι μ X i (by omega) (sources i) fun ω hω j same => distinct ω hω same).trans ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast few) G.ε_nonneg

variable {B₀ : Seed → Prop}

/-- **Lemma 11.4.** The sampler makes the bad labels of level 1 few, and list recovery carries this up the tree. -/
theorem few_badLabels (rare : (unif Seed).pr B₀ ≤ u * G.ε) : ∀ j ≤ E.h, AtMost (2 ^ G.nameLength j) (G.BadLabel B₀ j)
  | 0, _ => atMost_of_forall_not fun _ => not_false
  | 1, _ => G.sampler B₀ rare
  | j + 2, hj => G.list_recovery (j + 1) j.succ_pos hj _ (few_badLabels rare (j + 1) (by omega))

/-- Every bad label has a name of `κ` bits. -/
theorem badLabels_named (rare : (unif Seed).pr B₀ ≤ u * G.ε) {j : ℕ} (hj : j ≤ E.h) :
    AtMost (2 ^ G.κ) (G.BadLabel B₀ j) :=
  (G.few_badLabels rare j hj).mono (Nat.pow_le_pow_right Nat.two_pos (G.nameLength_le j hj))

end TwoSource.Elections.Guarantees
