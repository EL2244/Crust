import BraidConjugacy.Tubes.Exponent
import BraidConjugacy.Tubes.Matching

/-!
# The algorithm

Find the tubes of both tuples. Compare the contents of all pairs of tubes by recursion. Choose a braid outside that
takes tubes to tubes with conjugate contents, and assemble a conjugator. This is Section 18 of the paper.

In the rigid case the braid outside is `ψ * g ^ t`. With the budget `some s` the algorithm tries every `t ≤ s`, and its
answer is short enough to write out. With no budget it finds `t` by the Chinese remainder theorem, and succeeds whenever
the tuples are conjugate.
-/

noncomputable section

namespace BraidConjugacy.OuterAlgorithm

open Finset Complexity

variable (O : OuterAlgorithm) (budget : Option ℕ) (I : Problem)

/-- The outer algorithm has produced two frames, of which the first has several tubes that the first tuple permutes. -/
def Splits : Prop := I.Permutes (O.frame I) ∧ (O.frame' I).Valid I.1 ∧ 2 < #(O.frame I).2

open Classical in
/-- The pairs of tubes whose contents are compared. -/
def comparisons : TubePairs :=
  if O.Splits I then
    (sorted (O.frame I).tubes).flatMap fun A =>
      (sorted ((O.frame' I).tubes.filter fun A' => #A' = #A)).map fun A' => (A, A')
  else []

/-- The exponents that are tried for a candidate `(ψ, g)`, when `R` lists the pairs of tubes with conjugate contents. -/
def exponents (R : TubePairs) (c : Word × Word) : List (Binary ℕ) :=
  budget.elim [exponent I.1 (O.frame I) R c.1 c.2] fun s => (List.range (s + 1)).map Binary.mk

/-- The braids that are tried outside the tubes: one for the flexible case, and the others for the rigid case. -/
def choices (R : TubePairs) : List Choice :=
  (O.realize I ((O.frame I).tubes.image fun A => (A, I.partner (O.frame I) (O.frame' I) R A)), [], ⟨0⟩) ::
    (O.candidates I).flatMap fun c => (O.exponents budget I R c).map fun t => (c.1, c.2, t)

/-- The test that a choice has to pass. -/
def Works (R : TubePairs) (c : Choice) : Prop :=
  O.Splits I ∧ I.Admissible (O.frame I) c.1 c.2.1 ∧ ∀ B ∈ (O.frame I).tubes, I.comparedFor c B ∈ R

open Classical in
/-- The first choice that passes the test. -/
def choose (R : TubePairs) : Option Choice := (O.choices budget I R).find? (O.Works I R ·)

/-- One call of the algorithm, given the answers for the contents of the tubes. -/
def step (answer : Finset ℕ × Finset ℕ → Option PowerWord) : Option PowerWord :=
  if I.1 ≤ 1 then some [] else
    (O.choose budget I ((O.comparisons I).filter fun k => (answer k).isSome)).map fun c =>
      I.assemble (O.frame I) c fun k => (answer k).getD []

variable {O budget I} {k : Finset ℕ × Finset ℕ} {p : PowerWord} {R : TubePairs} {c : Choice}

theorem mem_comparisons :
    k ∈ O.comparisons I ↔ O.Splits I ∧ k.1 ∈ (O.frame I).tubes ∧ k.2 ∈ (O.frame' I).tubes ∧ #k.2 = #k.1 := by
  rw [comparisons]
  split_ifs with h
  · simp only [List.mem_flatMap, List.mem_map, mem_sorted, mem_filter]
    exact ⟨by rintro ⟨A, a, A', b, rfl⟩; exact ⟨h, a, b⟩, fun ⟨_, a, b⟩ => ⟨_, a, _, b, rfl⟩⟩
  · simp [h]

theorem Splits.one_lt (h : O.Splits I) : 1 < #(O.frame I).tubes := by
  have := h.1.valid.card_tubes
  have := h.2.2
  omega

theorem card_lt_of_mem_comparisons (h : k ∈ O.comparisons I) : #k.1 < I.1 := by
  obtain ⟨splits, mem, -⟩ := mem_comparisons.1 h
  obtain ⟨B, hB, ne⟩ := exists_mem_ne splits.one_lt k.1
  rw [← splits.1.valid.sum_card_tubes]
  exact single_lt_sum ne mem hB (Frame.tube_nonempty hB).card_pos fun _ _ _ => Nat.zero_le _

/-- **The algorithm.** -/
def solve (O : OuterAlgorithm) (budget : Option ℕ) (I : Problem) : Option PowerWord :=
  O.step budget I fun k => if _ : k ∈ O.comparisons I then O.solve budget (I.contents k.1 k.2) else none
termination_by I.1
decreasing_by exact card_lt_of_mem_comparisons ‹_›

open Classical in
theorem works_of_choose (h : O.choose budget I R = some c) : O.Works I R c := of_decide_eq_true (List.find?_some h :)

/-- Induction over the calls that contribute to an answer. -/
@[elab_as_elim] theorem solve_induction {P : Problem → PowerWord → Prop} (h : O.solve budget I = some p)
    (base : ∀ I : Problem, I.1 ≤ 1 → P I [])
    (step : ∀ I R c (inner : Finset ℕ × Finset ℕ → PowerWord), R.Sublist (O.comparisons I) →
      O.choose budget I R = some c → (∀ k ∈ R, P (I.contents k.1 k.2) (inner k)) →
      P I (I.assemble (O.frame I) c inner)) : P I p := by
  induction hn : I.1 using Nat.strong_induction_on generalizing I p with | _ n ih => ?_
  rw [solve, OuterAlgorithm.step] at h
  by_cases small : I.1 ≤ 1
  · rw [ite_eq_left small] at h
    exact Option.some.inj h ▸ base I small
  rw [ite_eq_right small] at h
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 h
  refine step I _ c _ List.filter_sublist hc fun k hk => ?_
  obtain ⟨mem, solved⟩ := List.mem_filter.1 hk
  rw [dite_eq_left mem] at solved ⊢
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 solved
  rw [hq]
  exact ih _ (hn ▸ card_lt_of_mem_comparisons mem) hq rfl

/-- **Every answer is a conjugator.** -/
theorem solve_sound (h : O.solve budget I = some p) :
    I.Valid → OnStrands 0 I.1 (expand p) ∧ I.Conjugator (braid (expand p)) := by
  refine solve_induction h (fun I small valid => ⟨onStrands_nil, one_mem _, fun f hf => ?_⟩)
    fun I R c inner sub hc ih _ => ?_
  · rw [eq_one_of_mem_Br (valid f hf).1.mem small, eq_one_of_mem_Br (valid f hf).2.mem small, mul_one, one_mul]
  obtain ⟨splits, ok, mem⟩ := works_of_choose hc
  refine Problem.assemble_correct splits.1 ok ?_
  rintro B hB _ rfl
  exact ih _ (mem B hB) (Problem.valid_contents (mem_comparisons.1 (sub.subset (mem B hB))).2.2.2)

/-- The exponents in an answer keep to the budget. -/
theorem exponent_le {s : ℕ} (h : O.solve (some s) I = some p) : ∀ f ∈ p, f.2.val ≤ s + 1 := by
  refine solve_induction h (by simp) fun I R c inner _ hc ih => ?_
  have le : c.2.2.val ≤ s + 1 := by
    have := List.mem_of_find?_eq_some hc
    simp only [choices, exponents, Option.elim, List.mem_cons, List.mem_flatMap, List.mem_map, List.mem_range] at this
    obtain rfl | ⟨_, -, _, ⟨t, lt, rfl⟩, rfl⟩ := this
    exacts [Nat.zero_le _, lt.le]
  simp only [Problem.assemble, List.forall_mem_cons, List.forall_mem_flatMap, List.forall_mem_append,
    List.forall_mem_map]
  exact ⟨by simp, le, fun b hb =>
    ⟨⟨by simp, ih _ ((works_of_choose hc).2.2 _ (mem_image_of_mem _ (mem_sorted.1 hb)))⟩, by simp⟩⟩

end BraidConjugacy.OuterAlgorithm
