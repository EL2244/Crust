import FeistelBeyondBirthday.Definitions
import Shared.Probability.Part
import Shared.Probability.Events

/-! # The deletion method (part of Lemma 11.3)

Let `X` and `X'` be sets of blocks. On average, the fraction of all blocks that two random rounds take from `X` to `X'` is the product
of their densities. A few unlucky entries can make it much larger. But once the blocks that read those entries are deleted, it is at
most twice the average, and every two deleted entries halve the probability that this fails. -/

noncomputable section
namespace FeistelBeyondBirthday.ListRecovery
open Finset Function

/-- Markov's inequality, in a form that allows the threshold to be zero. -/
theorem markov {Ω : Type} (μ : Law Ω) {φ : Ω → ℝ} {c p : ℝ} (nonneg : ∀ ω, 0 ≤ φ ω) (hc : 0 ≤ c) (hp : 0 ≤ p)
    (mean : μ.ex φ ≤ p * c) : (μ.pr fun ω => c < φ ω) ≤ p := by
  obtain rfl | hc := hc.eq_or_lt
  · have zero := (μ.ex_eq_zero_iff nonneg).1 (le_antisymm (by simpa using mean) (μ.ex_nonneg _ nonneg))
    exact (Law.pr_eq_zero_iff.2 fun ω hω => (zero ω hω).not_gt).trans_le hp
  · exact (μ.pr_gt_le nonneg hc).trans ((div_le_iff₀ hc).2 mean)

variable {G : Type} [AddCommGroup G]

/-- Two rounds. On the way from `p` to `q` they read the entries `p.2` and `q.1`. -/
def twoRounds (f : (G → G) × (G → G)) (p : G × G) : G × G := feistelRound f.2 (feistelRound f.1 p)

theorem twoRounds_eq_iff (f : (G → G) × (G → G)) (p q : G × G) : twoRounds f p = q ↔ (f.1 p.2, f.2 q.1) = q - p := by
  simp only [Prod.ext_iff, Prod.fst_sub, Prod.snd_sub, eq_sub_iff_add_eq']
  exact and_congr_right fun h : p.1 + f.1 p.2 = q.1 => by rw [← h]; rfl

/-- The tables `f` and `f'` have the same entries outside `Z`. -/
def AgreeOutside (Z : Finset G) (f f' : (G → G) × (G → G)) : Prop := ∀ y ∉ Z, f.1 y = f'.1 y ∧ f.2 y = f'.2 y

variable [Fintype G]

/-- The density of the blocks that go from `X` to `X'` and read no entry in `Z`. -/
def survivors (X X' : G × G → Prop) (Z : Finset G) (f : (G → G) × (G → G)) : ℝ :=
  (unif (G × G)).pr fun p => X p ∧ X' (twoRounds f p) ∧ p.2 ∉ Z ∧ (twoRounds f p).1 ∉ Z

theorem survivors_le_of_agree (X X' : G × G → Prop) {Z : Finset G} {f f' : (G → G) × (G → G)} (agree : AgreeOutside Z f f') :
    survivors X X' Z f ≤ survivors X X' Z f' := by
  refine Law.pr_mono _ fun p h => ?_
  have : twoRounds f' p = twoRounds f p := by
    rw [twoRounds_eq_iff, ← (agree _ h.2.2.1).1, ← (agree _ h.2.2.2).2, ← twoRounds_eq_iff]
  rwa [this]

variable [DecidableEq G]

/-- Going from `p` to `q` has probability `1 / N`, whatever the other entries are. -/
theorem pr_twoRounds_and_le (p q : G × G) {E : (G → G) × (G → G) → Prop}
    (blind : ∀ f f', AgreeOutside {p.2, q.1} f f' → E f → E f') :
    ((unif _).pr fun f => E f ∧ twoRounds f p = q) ≤ (unif _).pr E / Fintype.card (G × G) := by
  classical
  have part : IsPart (fun f : (G → G) × (G → G) => (f.1 p.2, f.2 q.1)) fun f u => (update f.1 p.2 u.1, update f.2 q.1 u.2) :=
    ⟨by simp, by simp, by simp⟩
  refine (congrArg (Law.pr · _) (part.law_eq fun f => f)).trans_le ?_
  rw [Law.pr_eq _ E, ← Law.ex_div_const]
  refine (unif _).ex_mono fun f => (Law.pr_mono (unif (G × G)) (E' := fun u => E f ∧ u = q - p) fun u h => ?_).trans ?_
  · exact ⟨blind _ _ (fun y hy => by simp_all) h.1, by simpa [twoRounds_eq_iff] using h.2⟩
  · by_cases h : E f <;> simp only [h, true_and, false_and, pr_unif_eq] <;> simp

/-- **Deletion.** Except with probability `2⁻ⁱ`, deleting `2 i` entries (beyond any given ones) leaves at most twice the average.

If `2 i + 2` entries are not enough, then for each survivor, `2 i` entries are not enough after its own two are deleted. That is
independent of its being a survivor, so Markov's inequality carries the induction. -/
theorem deletion (X X' : G × G → Prop) (i : ℕ) (Z₀ : Finset G) :
    ((unif _).pr fun f => ∀ Z : Finset G, #Z ≤ 2 * i →
      2 * (unif _).pr X * (unif _).pr X' < survivors X X' (Z₀ ∪ Z) f) ≤ (1 / 2) ^ i := by
  classical
  induction i generalizing Z₀ with
  | zero => simpa using Law.pr_le_one _ _
  | succ i ih =>
    let stuck (p q : G × G) (f) := ∀ Z : Finset G, #Z ≤ 2 * i →
      2 * (unif _).pr X * (unif _).pr X' < survivors X X' (Z₀ ∪ {p.2, q.1} ∪ Z) f
    let Φ (f) := (unif (G × G)).pr fun p => X p ∧ X' (twoRounds f p) ∧ stuck p (twoRounds f p) f
    have one_path (p q) : ((unif _).pr fun f => stuck p q f ∧ twoRounds f p = q) ≤ (1 / 2) ^ i / Fintype.card (G × G) :=
      (pr_twoRounds_and_le p q fun f f' agree h Z hZ => (h Z hZ).trans_le (survivors_le_of_agree X X' fun y hy =>
        agree y fun h => hy (mem_union_left _ (mem_union_right _ h)))).trans (by gcongr; exact ih _)
    have one_start (p) : ((unif _).pr fun f => X' (twoRounds f p) ∧ stuck p (twoRounds f p) f) ≤ (unif _).pr X' * (1 / 2) ^ i := by
      refine ((Law.pr_mono _ fun f h => ⟨twoRounds f p, by simpa using h.1, h.2, rfl⟩).trans
        (Law.pr_exists_mem_le_card_mul _ (univ.filter X') fun q _ => one_path p q)).trans_eq ?_
      rw [pr_unif]; ring
    have mean : (unif _).ex Φ ≤ (unif _).pr X * ((unif _).pr X' * (1 / 2) ^ i) := by
      rw [Law.pr_eq _ X, ← Law.ex_mul_const]
      refine (Law.ex_comm _ _ _).trans_le (Law.ex_mono _ fun p => ?_)
      change ((unif _).pr fun f => X p ∧ X' (twoRounds f p) ∧ stuck p (twoRounds f p) f) ≤ _
      by_cases h : X p
      · simpa only [h, true_and, ite_true, one_mul] using one_start p
      · simp [h]
    refine (Law.pr_mono _ (E' := fun f => 2 * (unif _).pr X * (unif _).pr X' < Φ f) fun f h => ?_).trans
      (markov _ (fun _ => Law.pr_nonneg _ _) ?_ (by positivity) (mean.trans_eq (by ring)))
    · refine (h ∅ (by simp)).trans_le (Law.pr_mono _ fun p hp => ⟨hp.1, hp.2.1, fun Z hZ => ?_⟩)
      have := card_le_two (a := p.2) (b := (twoRounds f p).1)
      rw [union_assoc]
      exact h _ ((card_union_le _ _).trans (by omega))
    · exact mul_nonneg (mul_nonneg zero_le_two (Law.pr_nonneg _ _)) (Law.pr_nonneg _ _)

end FeistelBeyondBirthday.ListRecovery
