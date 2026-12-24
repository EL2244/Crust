import OTCombiners.Candidates
import Shared.Complexity.PolyTime.Calculus.Matrix
/-!
# Broken candidates, and candidates with an unconditional guarantee

A protocol in the clear hides everything from one party and nothing from the other. Next to ideal candidates, it shows
that any set can be the set of broken candidates. So both parts of `OneUnconditionalGuaranteeSuffices` ask something of
the combiner: the first candidate can be unbroken, and it can have a guarantee while the second is unbroken.
-/
noncomputable section
namespace OTCombiners
open Complexity Shared

/-- Alice learns nothing if she sends both bits. Bob learns only his bit if he says his choice and she answers. -/
def inTheClear : Party → OT twoMessages
  | .alice =>
    { next v := fit (v.messages.head?.elim [] fun _ => v.input)
      output v := (v.messages.getD 1 []).getD (v.input.getD 0 false).toNat false }
  | .bob =>
    { next v := fit (v.messages.head?.elim v.input fun choice => [v.input.getD (choice.getD 0 false).toNat false])
      output v := (v.messages.getD 1 []).getD 0 false }

/-- A short string, padded to the length of a message. -/
def said (κ : ℕ) (l : Bitstring) : Bitstring := List.ofFn (fit l : Tape (3 * κ + 6))

theorem getD_said (κ : ℕ) (l : Bitstring) (i : Bool) : (said κ l).getD i.toNat false = l.getD i.toNat false := by
  simp [said, fit, show i.toNat < 3 * κ + 6 by have := i.toNat_le; omega, -List.ofFn_succ]

theorem view_inTheClear (κ : ℕ) (q : Party) (e : Inputs κ) : ∀ p, (inTheClear p).view κ q e = e.view κ q
    (p.casesOn [said κ [], said κ [e.bit false, e.bit true]] [said κ [e.choice], said κ [e.bit e.choice]])
  | .alice => rfl
  | .bob => by
    refine congrArg (fun b => e.view κ q [said κ [e.choice], said κ [b]])
      (show [e.bit false, e.bit true].getD ((said κ [e.choice]).getD false.toNat false).toNat false = _ from ?_)
    rw [getD_said]
    obtain ⟨_, _ | _, _⟩ := e <;> rfl

theorem inTheClear_isCorrect (p : Party) : (inTheClear p).IsCorrect := fun κ => Law.pr_eq_zero _ fun ⟨_, c, _⟩ =>
  not_not_intro <| by
    rw [view_inTheClear]
    cases p <;> cases c
    exacts [getD_said κ [_, _] false, getD_said κ [_, _] true, getD_said κ [_] false, getD_said κ [_] false]

theorem not_brokenBy_inTheClear (p : Party) (Z : View → Bool) : ¬ (inTheClear p).BrokenBy p Z := by
  -- Flipping the hidden bit does not change the view.
  have blind (κ) : (inTheClear p).advantage p Z κ = 0 := by
    let flip (e : Inputs κ) := e.decoy (e.secretFrom p).2 p
    have involutive : Function.Involutive flip := fun e => by simp [flip]
    have view : ∀ e, (inTheClear p).view κ p (flip e) = (inTheClear p).view κ p e :=
      fun ⟨_, c, _⟩ => by simp only [view_inTheClear]; cases p <;> cases c <;> rfl
    have half := pr_unif_comp (law_bijective involutive.bijective)
      fun e => Z ((inTheClear p).view κ p e) = e.hiddenFrom p
    simp only [view] at half
    simp only [flip, Inputs.hiddenFrom_decoy, Bool.eq_not, Law.pr_not] at half
    rw [OT.advantage]
    linarith
  simpa only [OT.BrokenBy, blind, inTheClear_isCorrect p _, add_zero] using NonNegligible.not_zero

/-- The other party reads the hidden bit off the messages. -/
def overhear : Party → View → Bool
  | .alice, v => (v.messages.getD 1 []).getD (1 - (v.input.getD 0 false).toNat) false
  | .bob, v => (v.messages.getD 0 []).getD 0 false

theorem brokenBy_overhear (p : Party) : (inTheClear p).BrokenBy p.other (overhear p) :=
  NonNegligible.of_frequently (δ := 1 / 2) (by norm_num) <| .of_forall fun κ => by
    rw [inTheClear_isCorrect p κ, OT.advantage, Law.pr_eq_one _ fun ⟨_, c, _⟩ => by
      rw [view_inTheClear]
      cases p <;> cases c
      exacts [getD_said κ [_, _] true, getD_said κ [_, _] false, getD_said κ [_] false, getD_said κ [_] false]]
    norm_num

/-- **For each role there is a correct protocol that no function breaks in that role.** -/
theorem exists_unconditional_guarantee (p : Party) :
    ∃ P : OT twoMessages, P.IsCorrect ∧ ∀ Z, ¬ P.BrokenBy p Z :=
  ⟨inTheClear p, inTheClear_isCorrect p, not_brokenBy_inTheClear p⟩

variable {m : ℕ}

/-- The candidates in `J` run in the clear, and the others are ideal. -/
theorem exists_mixed (J : Finset (Fin m)) (p : Party) (Z : View → Bool) :
    ∃ candidates : Fin m → OT twoMessages, (∀ j, (candidates j).IsCorrect) ∧
      (∀ j ∈ J, candidates j = inTheClear p) ∧ broken candidates Z = J := by
  let mixed (π : Oracles m) (j : Fin m) : OT twoMessages := if j ∈ J then inTheClear p else candidate π j
  have answers (x : Call m ⊕ View) : Computes (oracle fun _ => False)
      (fun π => Sum.elim (call (mixed π)) (fun v => [Z v]) x) 1 := by
    obtain ⟨j, c⟩ | v := x
    · by_cases h : j ∈ J
      · exact (Computes.const (call (fun _ => inTheClear p) (j, c))).congr fun π => by cases c <;> simp [call, mixed, h]
      · exact (computes_call _ (j, c)).congr fun π => by cases c <;> simp [call, mixed, h]
    · exact .const _
  obtain ⟨π, secure⟩ := (MeasureTheory.ae_all_iff.2 fun j : Fin m => no_reduction_breaks (mayInvert := fun _ => False)
    (j := j) not_false (fun _ => Law.pure ()) (.const 1) fun _ x => ⟨0, Nat.zero_le _, answers x⟩).exists
  refine ⟨mixed π, fun j => ?_, fun j hj => ite_eq_left hj, Finset.ext fun j => ?_⟩
  · dsimp only [mixed]
    split_ifs
    exacts [inTheClear_isCorrect p, candidate_isCorrect π j]
  simp only [broken, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨q, R, breaks⟩ => by_contra fun hj => secure j q R ?_, fun hj => ⟨p.other, ?_⟩⟩
  · rw [show mixed π j = candidate π j from ite_eq_right hj] at breaks
    simpa [OT.BrokenBy, candidate_isCorrect π j _] using breaks
  · rw [show mixed π j = inTheClear p from ite_eq_left hj]
    have fast : PolyTime fun v => overhear p v := by cases p <;> dsimp only [overhear] <;> polytime
    exact ⟨⟨⟨fun _ => 0, fun x _ => .inr x.2, fun x _ => overhear p x.2⟩, fun _ => [],
      ⟨by polytime, by polytime, by polytime, 0, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩, .const 0⟩,
      brokenBy_overhear p⟩

/-- **Any set can be the set of broken candidates,** and these can have an unconditional guarantee. -/
theorem exists_broken_eq (J : Finset (Fin m)) (p : Party) (Z : View → Bool) :
    ∃ candidates : Fin m → OT twoMessages, (∀ j, (candidates j).IsCorrect) ∧
      (∀ j ∈ J, ∀ Z', ¬ (candidates j).BrokenBy p Z') ∧ broken candidates Z = J :=
  let ⟨candidates, correct, clear, eq⟩ := exists_mixed J p Z
  ⟨candidates, correct, fun j hj => by rw [clear j hj]; exact not_brokenBy_inTheClear p, eq⟩

/-- The construction that runs the candidate `j` and ignores the others. -/
def runCandidate (j : Fin m) : Construction (Call m) where
  shape := twoMessages
  next := ⟨fun _ => 1, fun v _ => (j, .inl v), fun _ l => l.headD []⟩
  output := ⟨fun _ => 1, fun v _ => (j, .inr v), fun _ l => (l.headD []).headD false⟩

/-- **Running a candidate that may be broken is not a combiner.** -/
theorem not_isCombiner_runCandidate {𝒜 ℬ : Set (Finset (Fin m))} {j : Fin m} (tolerated : {j} ∈ 𝒜 ∪ ℬ) :
    ¬ IsCombiner 𝒜 ℬ twoMessages (runCandidate j) := fun combiner => by
  have attack (p : Party) : ∃ candidates : Fin m → OT twoMessages, (∀ j, (candidates j).IsCorrect) ∧
      ((runCandidate j).run (call candidates)).BrokenBy p.other (overhear p) ∧
        broken candidates (overhear p) = {j} := by
    obtain ⟨candidates, correct, clear, eq⟩ := exists_mixed {j} p (overhear p)
    have same : (runCandidate j).run (call candidates) = candidates j :=
      congrArg (OT.mk · _) (funext fun v => fit_ofFn ((candidates j).next v))
    exact ⟨candidates, correct, (same.trans (clear j (Finset.mem_singleton_self j))) ▸ brokenBy_overhear p, eq⟩
  rcases tolerated with h | h
  · obtain ⟨candidates, correct, breaks, eq⟩ := attack .bob
    exact (combiner.secure candidates correct _).1 breaks (eq ▸ h)
  · obtain ⟨candidates, correct, breaks, eq⟩ := attack .alice
    exact (combiner.secure candidates correct _).2 breaks (eq ▸ h)

end OTCombiners
