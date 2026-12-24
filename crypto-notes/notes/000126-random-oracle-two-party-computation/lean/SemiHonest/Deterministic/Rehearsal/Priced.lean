import SemiHonest.Deterministic.Rehearsal.Rules

/-!
# Tests that pay for their queries

A party chooses its test among all algorithms, with a price on each query in place of a budget. Such algorithms can be combined
by first running a cheap test, and any one of them can be cut short.
-/

noncomputable section
namespace SemiHonest.Deterministic
open Cryptography

variable {Z V M : Type} {t B S : ℕ}

/-- Some randomized algorithm reads the first `t` messages of each run `ω`, accepts with probability `h ω`, and asks at most
`c ω` queries on average. -/
def Priced (t : ℕ) (h c : Run Z V M → ℝ) : Prop :=
  ∃ T : List M → Law (QueryAlg Z V Bool), ∀ ω, h ω = (T (ω.1.take t)).pr (·.run ω.2 = true) ∧
    ((T (ω.1.take t)).ex fun a => (a.asked ω.2).length) ≤ c ω

/-- Whatever an algorithm within its budget has seen can be turned into an acceptance probability. -/
theorem Test.of_trace {α : Type} [Finite V] (T : List M → Law α) (alg : α → QueryAlg Z V Bool) (few : ∀ a, (alg a).AtMost S)
    (φ : Bool × List (Z × V) → ℝ) (bounds : ∀ w, 0 ≤ φ w ∧ φ w ≤ 1) :
    Test t S fun ω : Run Z V M => (T (ω.1.take t)).ex fun a => φ ((alg a).run ω.2, (alg a).trace ω.2) :=
  ⟨_, fun l => .mix (T l) fun a =>
    CheapTest.after (n := 0) (few a).withTrace.hasQueries fun w => .const (bounds w).1 (bounds w).2, by simp⟩

namespace Priced
variable {F h c h' c' : Run Z V M → ℝ}

theorem nonneg (p : Priced t h c) (ω : Run Z V M) : 0 ≤ h ω := let ⟨_, e⟩ := p; (e ω).1 ▸ Law.pr_nonneg _ _

theorem le_one (p : Priced t h c) (ω : Run Z V M) : h ω ≤ 1 := let ⟨_, e⟩ := p; (e ω).1 ▸ Law.pr_le_one _ _

theorem cost_nonneg (p : Priced t h c) (ω : Run Z V M) : 0 ≤ c ω :=
  let ⟨_, e⟩ := p; (Law.ex_nonneg _ _ fun _ => Nat.cast_nonneg _).trans (e ω).2

theorem reject : Priced t (fun _ : Run Z V M => 0) fun _ => 0 := ⟨fun _ => .pure (.ret false), by simp [Law.pr_pure]⟩

theorem accept : Priced t (fun _ : Run Z V M => 1) fun _ => 0 := ⟨fun _ => .pure (.ret true), by simp [Law.pr_pure]⟩

/-- Run the test `F`, and then one algorithm or the other according to its verdict. -/
theorem branch (hF : Test t B F) (p : Priced t h c) (p' : Priced t h' c') :
    Priced t (fun ω => F ω * h ω + (1 - F ω) * h' ω) fun ω => B + (F ω * c ω + (1 - F ω) * c' ω) := by
  obtain ⟨T, e⟩ := p
  obtain ⟨T', e'⟩ := p'
  obtain ⟨F₀, cheap, eF⟩ := hF
  choose G cheap eG using cheap
  choose A few eA using cheap
  refine ⟨fun l => (A l).bind fun a => (T l).bind fun yes => (T' l).map fun no =>
    a.bind fun b => if b then yes else no, fun ω => ?_⟩
  have verdict (x y : ℝ) : F ω * x + (1 - F ω) * y = (A (ω.1.take t)).ex fun a => if a.run ω.2 = true then x else y := by
    rw [Law.ex_ite, eF, eG, eA, Law.pr_map]
  simp only [verdict, Law.pr_bind, Law.pr_map, Law.ex_bind, Law.ex_map]
  constructor
  · refine Law.ex_congr _ fun a => ?_
    cases run : a.run ω.2 <;> simp [run, (e ω).1, (e' ω).1, Law.pr_eq]
  · rw [← Law.ex_const (A (ω.1.take t)) B, ← Law.ex_add]
    refine Law.ex_mono_support _ fun a ha => ?_
    have : ((a.asked ω.2).length : ℝ) ≤ B := by exact_mod_cast (few _ a ha).length_le ω.2
    cases run : a.run ω.2 <;> simp [run, Law.ex_add] <;> linarith [(e ω).2, (e' ω).2]

private theorem run_cutOff (a : QueryAlg Z V Bool) (H : Z → V) :
    (a.cutOff (fun _ => 1) false S).run H = true ↔ a.run H = true ∧ (a.asked H).length ≤ S := by
  induction a generalizing S with
  | ret b => simp [QueryAlg.cutOff]
  | ask z k ih => cases S <;> simp [QueryAlg.cutOff, ih]

/-- Stop and reject in place of asking query number `S + 1`. By Markov's inequality this seldom matters, and afterwards the
number of queries can itself be measured by a test. -/
theorem cutOff [Finite V] (p : Priced t h c) (pos : 0 < S) :
    ∃ g d, Priced t g d ∧ Test t S g ∧ (Test t S fun ω => d ω / S) ∧ ∀ ω, g ω ≤ h ω ∧ h ω ≤ g ω + c ω / S ∧ d ω ≤ c ω := by
  obtain ⟨T, e⟩ := p
  let cut (a : QueryAlg Z V Bool) := a.cutOff (fun _ => 1) false S
  have few (a) : (cut a).AtMost S := a.atMost_cutOff false S
  refine ⟨fun ω => (T (ω.1.take t)).pr fun a => (cut a).run ω.2 = true,
    fun ω => (T (ω.1.take t)).ex fun a => ((cut a).asked ω.2).length, ⟨fun l => (T l).map cut, fun ω => ⟨rfl, le_rfl⟩⟩,
    ?_, ?_, fun ω => ⟨?_, ?_, ?_⟩⟩
  · exact (Test.of_trace T cut few (fun w => if w.1 then 1 else 0) fun w => by split_ifs <;> norm_num).congr
      fun ω => (Law.pr_eq _ _).symm
  · refine (Test.of_trace T cut few (fun w => min 1 ((w.2.length : ℝ) / S)) fun w => ⟨by positivity, min_le_left _ _⟩).congr
      fun ω => ?_
    rw [← Law.ex_div_const]
    refine Law.ex_congr _ fun a => ?_
    rw [QueryAlg.length_trace, min_eq_right (div_le_one_of_le₀ (mod_cast (few a).length_le ω.2) S.cast_nonneg)]
  · exact (e ω).1 ▸ Law.pr_mono _ fun a accepts => ((run_cutOff a ω.2).1 accepts).1
  · grw [← (e ω).2, ← Law.pr_gt_le _ (fun _ => Nat.cast_nonneg _) (Nat.cast_pos.2 pos), (e ω).1]
    refine Law.pr_le_add _ fun a accepts => ?_
    simpa [cut, run_cutOff, accepts] using le_or_gt _ S
  · exact (Law.ex_mono _ fun a => mod_cast (a.asked_cutOff_prefix _ _ _).length_le).trans (e ω).2

end Priced
end SemiHonest.Deterministic
