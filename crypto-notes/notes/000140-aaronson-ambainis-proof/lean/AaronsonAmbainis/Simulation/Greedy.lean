import AaronsonAmbainis.Basics.Subcubes
import AaronsonAmbainis.Basics.Trees
import Shared.Probability.Events
import Shared.Probability.Product

/-!
# Read the heavy coordinates

The classical algorithm of Section 7.2: while some unread coordinate has expected weight above `ξ`, given the answers so
far, read it. Each query accounts for more than `ξ` of the total weight `L`, so the algorithm soon stops.
-/

noncomputable section
namespace AaronsonAmbainis
open Finset QueryTree

variable {Ω : ProductSpace} {W : Ω → Ω.Coord → ℝ} {L ξ : ℝ}

namespace Subcube

/-- The distribution of the input, given that it lies in `C`. -/
def law (C : Subcube Ω) : Law Ω := Ω.law.map C.fill

@[simp] theorem law_whole : (whole Ω).law = Ω.law := by simp only [law, funext whole_fill, Law.map_id]

/-- Conditioning on the answer to one more query. -/
theorem ex_answer {C : Subcube Ω} {i : Ω.Coord} (hi : i ∈ C.free) (φ : Ω.Value i → Ω → ℝ) :
    C.law.ex (fun x => φ (x i) x) = (Ω.marginal i).ex fun v => (C.fix i v).law.ex (φ v) := by
  simp only [law, Law.ex_map, ProductSpace.law]
  rw [Law.ex_pi_update _ i, Law.ex_comm]
  simp only [← fix_fill hi, fix_fill_self]

theorem pr_answer {C : Subcube Ω} {i : Ω.Coord} (hi : i ∈ C.free) (E : Ω.Value i → Ω → Prop) :
    C.law.pr (fun x => E (x i) x) = (Ω.marginal i).ex fun v => (C.fix i v).law.pr (E v) := by
  classical exact ex_answer hi fun v x => if E v x then 1 else 0

/-- In `C`, every free coordinate has expected weight at most `ξ`. -/
def IsLight (C : Subcube Ω) (W : Ω → Ω.Coord → ℝ) (ξ : ℝ) : Prop := ∀ i ∈ C.free, C.law.ex (W · i) ≤ ξ

end Subcube

/-- The tree `𝒯_ξ`, from the node `C` on. Its output is the subcube in which it stops. -/
def greedy (W : Ω → Ω.Coord → ℝ) (ξ : ℝ) (C : Subcube Ω) : QueryTree Ω (Subcube Ω) :=
  if h : ∃ i ∈ C.free, ξ < C.law.ex (W · i) then readOne h.choose fun v => greedy W ξ (C.fix h.choose v)
  else output C
termination_by C.free.card
decreasing_by exact card_erase_lt_of_mem h.choose_spec.1

/-- Induction along the tree, which either stops in a light subcube or reads a heavy coordinate. -/
theorem greedy_induction (W : Ω → Ω.Coord → ℝ) (ξ : ℝ) {P : Subcube Ω → Prop}
    (stop : ∀ C : Subcube Ω, C.IsLight W ξ → greedy W ξ C = output C → P C)
    (read : ∀ C : Subcube Ω, ∀ i ∈ C.free, ξ < C.law.ex (W · i) →
      greedy W ξ C = readOne i (fun v => greedy W ξ (C.fix i v)) → (∀ v, P (C.fix i v)) → P C) (C : Subcube Ω) : P C := by
  induction C using greedy.induct W ξ with
  | case1 C h ih => exact read C _ h.choose_spec.1 h.choose_spec.2 (by rw [greedy, dite_eq_left h]) ih
  | case2 C h => exact stop C (fun i hi => not_lt.1 fun heavy => h ⟨i, hi, heavy⟩) (by rw [greedy, dite_eq_right h])

/-- A bound on the expected error that holds in every light subcube holds for the tree. -/
theorem greedy_error_le {error : Subcube Ω → Ω → ℝ} {δ : ℝ} (h : ∀ C : Subcube Ω, C.IsLight W ξ → C.law.ex (error C) ≤ δ)
    (C : Subcube Ω) : C.law.ex (fun x => error ((greedy W ξ C).eval x) x) ≤ δ := by
  induction C using greedy_induction W ξ with
  | stop C light tree => rw [tree]; exact h C light
  | read C i hi _ tree ih =>
    rw [tree]
    exact (Subcube.ex_answer hi fun v x => error ((greedy W ξ (C.fix i v)).eval x) x).trans_le (Law.ex_le_const _ ih)

/-- **Display (7.2), first part.** From any node, at most `L / ξ` more queries are expected. -/
theorem greedy_mean_queries_le (h : AreWeights W L) (hξ : 0 < ξ) (C : Subcube Ω) :
    C.law.ex (fun x => (greedy W ξ C).queries x) ≤ L / ξ := by
  suffices C.law.ex (fun x => (greedy W ξ C).queries x) * ξ ≤ C.law.ex fun x => ∑ i ∈ C.free, W x i from
    (le_div_iff₀ hξ).2 (this.trans (Law.ex_le_const _ fun x =>
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => h.nonneg x i).trans (h.sum_le x)))
  induction C using greedy_induction W ξ with
  | stop C _ tree => simpa [tree] using Law.ex_nonneg C.law _ fun x => sum_nonneg (s := C.free) fun i _ => h.nonneg x i
  | read C i hi heavy tree ih =>
    have later := Law.ex_mono (Ω.marginal i) ih
    rw [Law.ex_mul_const, ← Subcube.ex_answer hi, ← Subcube.ex_answer hi] at later
    simp only [tree, queries_readOne, ← add_sum_erase _ _ hi, Nat.cast_add, Nat.cast_one, Law.ex_add, Law.ex_const,
      add_mul, one_mul]
    exact add_le_add heavy.le later

/-- If `r` more queries are unlikely from every node, they are unlikely from the node reached after `j` queries. -/
theorem greedy_restart {r : ℕ} {p : ℝ} (h : ∀ C : Subcube Ω, C.law.pr (fun x => r ≤ (greedy W ξ C).queries x) ≤ p)
    (C : Subcube Ω) (j : ℕ) :
    C.law.pr (fun x => j + r ≤ (greedy W ξ C).queries x) ≤ p * C.law.pr fun x => j ≤ (greedy W ξ C).queries x := by
  induction C using greedy_induction W ξ generalizing j with
  | stop C _ tree =>
    obtain _ | j := j
    exacts [by simpa using h C, by simp [tree]]
  | read C i hi _ tree ih =>
    obtain _ | j := j
    · simpa using h C
    have later := Law.ex_mono (Ω.marginal i) (ih · j)
    rw [Law.ex_const_mul, ← Subcube.pr_answer hi, ← Subcube.pr_answer hi] at later
    simpa only [tree, queries_readOne, add_comm j 1, add_assoc, Nat.add_le_add_iff_left] using later

/-- **Display (7.2), second part.** The number of queries has an exponential tail. -/
theorem greedy_queries_tail (h : AreWeights W L) (hL : 0 < L) (hξ : 0 < ξ) (C : Subcube Ω) (k : ℕ) :
    C.law.pr (fun x => k * ⌈2 * L / ξ⌉₊ ≤ (greedy W ξ C).queries x) ≤ 1 / 2 ^ k := by
  have markov (C : Subcube Ω) : C.law.pr (fun x => ⌈2 * L / ξ⌉₊ ≤ (greedy W ξ C).queries x) ≤ 1 / 2 := by
    simp only [Nat.ceil_le]
    refine (Law.pr_ge_le _ (fun _ => Nat.cast_nonneg _) (by positivity)).trans ((div_le_iff₀ (by positivity)).2 ?_)
    exact (greedy_mean_queries_le h hξ C).trans_eq (by ring)
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, pow_succ, ← div_div]
    exact (greedy_restart markov C _).trans (by linarith)

end AaronsonAmbainis
