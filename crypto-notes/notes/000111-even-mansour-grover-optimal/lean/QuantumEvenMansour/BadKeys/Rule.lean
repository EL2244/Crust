import QuantumEvenMansour.BadKeys.Properties
import QuantumEvenMansour.BadKeys.Commutator

/-! # From bad keys for one interval to good keys for all

What we ask of the bad keys of one interval is almost classical: they stay bad, and a random new entry makes few keys bad.
The commutator bound follows for any number of intervals together. -/

noncomputable section
namespace QuantumEvenMansour.BadKeys
open Finset Blocks
open Fintype (card)
open scoped BigOperators
variable {ρ X Key σ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype X] [DecidableEq X] [AddCommGroup X]
  [Fintype Key] [Nonempty Key] {w t : ℕ} {η η' : ℝ}

/-- A rule for the bad keys of one interval. -/
structure IsBadRule (w : ℕ) (round : ℕ → ρ) (k : Key → ℕ → X) (t : ℕ) (η : ℝ) (bad : Database ρ X → Key → Prop) : Prop where
  empty : ∀ K, ¬bad (fun _ => ∅) K
  mono : ∀ {I J K}, J ≤ I → bad J K → bad I K
  few_long : ∀ I, Bounded t I → ∀ x, ((unif Key).pr fun K => ¬bad I K ∧ Long w (fun i => I (round i)) (k K) x) ≤ η
  /-- A random new entry in `J` makes at most a fraction `b J` of the keys bad, and `b` is small in every experiment. -/
  slow : ∃ b : Database ρ X → ℝ, (∀ I, 0 ≤ b I) ∧ Monotone b ∧
    (∀ x J, IsBase x J → Bounded t J → overAnswers x J (fun I => (unif Key).pr fun K => bad I K ∧ ¬bad J K) ≤ b J) ∧
    ∀ (ι : Type) [Fintype ι] (h : Database ρ X → ι → ℝ), Reachable t h → ∑ I, b I * sqLen (h I) ≤ η

theorem IsBadRule.weaken {round : ℕ → ρ} {k : Key → ℕ → X} {bad : Database ρ X → Key → Prop}
    (rule : IsBadRule w round k t η bad) (le : η ≤ η') : IsBadRule w round k t η' bad :=
  have ⟨b, nonneg, mono, slow, small⟩ := rule.slow
  ⟨rule.empty, rule.mono, fun I bounded x => (rule.few_long I bounded x).trans le,
    b, nonneg, mono, slow, fun ι _ h reach => (small ι h reach).trans le⟩

/-- A key is good if no interval finds it bad. -/
theorem isGoodRule_of_badRules [Fintype σ] {round : σ → ℕ → ρ} {k : σ → Key → ℕ → X} {bad : σ → Database ρ X → Key → Prop}
    (rule : ∀ s, IsBadRule w (round s) (k s) t η (bad s)) :
    IsGoodRule w round k t (8 * card σ * η) fun K I => ∀ s, ¬bad s I K := by
  classical
  refine ⟨fun K s => (rule s).empty K, fun I bounded s x => ?_, fun ι _ h x reach => ?_⟩
  · have few := (rule s).few_long I bounded x
    have one : (1 : ℝ) ≤ card σ := Nat.one_le_cast.2 (Fintype.card_pos_iff.2 ⟨s⟩)
    refine le_trans (Law.pr_mono _ fun K h => by exact ⟨h.1 s, h.2⟩) (few.trans ?_)
    exact le_mul_of_one_le_left ((Law.pr_nonneg _ _).trans few) (by linarith)
  choose b nonneg mono slow small using fun s => (rule s).slow
  let a (K : Key) (I : Database ρ X) : ℝ := if ∀ s, ¬bad s I K then 1 else 0
  have keep_eq (K) (h : Database ρ X → ι → ℝ) : keep (fun I => ∀ s, ¬bad s I K) h = scale (a K) h := by
    funext I i
    simp only [keep, scale, a]
    split_ifs <;> simp
  have changes {I J} (le : J ≤ I) : 𝔼 K : Key, (a K I - a K J) ^ 2 ≤ ∑ s, (unif Key).pr fun K => bad s I K ∧ ¬bad s J K := by
    refine le_trans ?_ (Law.pr_exists_le _ _)
    rw [pr_eq_expect]
    refine expect_le_expect fun K _ => ?_
    have stays (s) : bad s J K → bad s I K := (rule s).mono le
    simp only [a]
    split_ifs <;> norm_num <;> grind
  simp only [keep_eq]
  refine (expect_commutator_le a (b := fun I => ∑ s, b s I) (fun I => sum_nonneg fun s _ => nonneg s I)
    (fun I J le => sum_le_sum fun s _ => mono s le) (fun x J base bounded => ?_) reach x).trans ?_
  · refine le_trans ?_ (sum_le_sum fun s _ => slow s x J base bounded)
    unfold overAnswers
    rw [expect_comm, ← expect_sum_comm]
    exact expect_le_expect fun y _ => changes (le_extend x J y)
  · simp only [sum_mul]
    rw [sum_comm, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((sum_le_sum fun s _ => small s ι h reach).trans (by simp)) (by norm_num)

end QuantumEvenMansour.BadKeys
