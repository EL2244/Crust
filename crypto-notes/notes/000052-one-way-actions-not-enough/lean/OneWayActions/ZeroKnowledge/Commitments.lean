import OneWayActions.Definitions.ZeroKnowledge
import OneWayActions.Machines.Calculus
import OneWayActions.ZeroKnowledge.ThreeMessages

/-!
# From commitments to zero knowledge

A language is in SZK if each instance defines an efficient commitment that hides perfectly on yes-instances and binds
perfectly on no-instances. The protocol is that of `ThreeMessages`. What is left to check is that the verifier and the
simulator are efficient, and that two commitments to a bit make one commitment to two bits.
-/

noncomputable section
namespace OneWayActions
open Complexity Cryptography

variable {α : Type} {O : Oracle}

/-- A list can be searched with a test that uses the oracle. -/
theorem oTime_find? {e : α → Tree} {X : α → Type} [∀ a, Coded (X a)] {l : ∀ a, List (X a)} (test : ∀ a, X a → Bool)
    (hl : PTime e l) (h : OTime (ext e X) (fun p => test p.1 p.2) fun _ => O) :
    OTime e (fun a => (l a).find? (test a)) fun _ => O :=
  ((OTime.map (O := fun _ => O) (f := fun a x => (x, test a x)) hl (PTime.var.oTime.pair h)).apply
    fun _ tested => (tested.find? (·.2)).map (·.1)).congr fun a => by simp [Function.comp_def]

variable [Coded α] {L : Set α}

namespace ThreeMessages
variable {m : α → ℕ} {commit : ∀ x, Str 2 → Str (m x) → Str (m x)} {ρ : ∀ x, Law (Str (m x))}

/-- Given its random choices, the simulator runs in polynomial time. -/
theorem oTime_simulate {r k : α → ℕ} {ask : ∀ x, Str (r x) × List (Str 2 × Str (m x)) → Str 2} (hm : PTime enc m)
    (hk : PTime enc k) (hcommit : O.Efficient fun x (t : Str 2 × Str (m x)) => commit x t.1 t.2) (hask : O.Efficient ask) :
    OTime (ext enc fun x => Str (r x) × (Fin (k x) → Str 2 × Str (m x)))
      (fun p => simulate (commit p.1) (ask p.1) p.2) fun _ => O := by
  -- What can be computed from the random choices together with one attempt.
  let withAttempt := ext (ext enc fun x => Str (r x) × (Fin (k x) → Str 2 × Str (m x))) fun p => Str 2 × Str (m p.1)
  have input : PTime withAttempt fun q => q.1.1 := PTime.self.weaken.weaken
  have coins : PTime withAttempt fun q => q.1.2.1 := by unfold withAttempt; ptime
  have attempt : PTime withAttempt fun q => q.2 := by unfold withAttempt; ptime
  have firstRound := (hask.call input (coins.pair .nil).oTime).pair (hcommit.call input attempt.oTime)
  have challenge := hask.call input (firstRound.apply (fun q round => (q.1.2.1, [round]))
    (coins.weaken.pair (PTime.var.cons .nil)))
  have right := challenge.apply (fun q b => decide (b = q.2.1)) (.decide (.eq .var attempt.fst.weaken))
  have view := firstRound.apply (fun q round => (q.1.2.1, [round, q.2]))
    (coins.weaken.pair (PTime.var.cons (attempt.weaken.cons .nil)))
  -- Search the attempts for a right guess, and output its view.
  have found := oTime_find? (e := ext enc fun x => Str (r x) × (Fin (k x) → Str 2 × Str (m x)))
    (l := fun p => List.ofFn p.2.2) (fun p t => ThreeMessages.challenge (ask p.1) p.2.1 (commit p.1 t.1 t.2) = t.1)
    (by ptime) right
  exact (found.apply fun _ t => t.getD (0, fun _ => 0)).bind (fun p t => viewOf (commit p.1) (ask p.1) p.2.1 t) view

/-- Every efficient verifier can be simulated. -/
theorem isZeroKnowledge (hm : PTime enc m) (hcommit : O.Efficient fun x (t : Str 2 × Str (m x)) => commit x t.1 t.2)
    (hρ : PApprox enc ρ) (hides : ∀ x ∈ L, ∀ b, (ρ x).map (commit x b) = (ρ x).map (commit x 0)) :
    O.IsZeroKnowledge L (fun x => verifier (commit x)) fun x => prover (commit x) (ρ x) := by
  intro r ask hr hask
  have input : PTime enc fun p : α × List Bool => p.1 := PTime.self.fst
  have hr := hr.ptime
  have hm := hm.pull _ input
  have hρ := hρ.pull _ input
  -- Fair coins come exponentially close to the simulator's random choices.
  obtain ⟨choices, sample, close⟩ := PApprox.exists_sample (e := enc) (k := fun p : α × List Bool => codeLength p.1)
    (ν := fun p => (unif (Str (r p))).prod (((unif (Str 2)).prod (ρ p.1)).iid (Fin (3 * codeLength p.1))))
    (by ptime) (by ptime)
  have efficient := oTime_simulate (commit := fun p : α × List Bool => commit p.1) (k := fun p => 3 * codeLength p.1)
    hm (by ptime) (Oracle.efficient_iff.2 (hcommit.call input.weaken PTime.var.oTime)) hask
  refine ⟨fun p => (choices p).map (simulate (commit p.1) (ask p)), fun k => 1 / 2 ^ k + 1 / 2 ^ k,
    Oracle.draws_iff.2 ((OSample.of_pSample sample).map _ efficient), Negligible.inv_two_pow.add .inv_two_pow,
    fun x mem aux => ?_⟩
  -- Three attempts for each bit of the instance are enough, since `(3 / 4) ^ 3 ≤ 1 / 2`.
  refine (((close (x, aux)).map _).trans ((close_simulate (ask (x, aux)) (hides x mem) _ _).mono ?_)).statDist_le
  rw [pow_mul, ← one_div_pow]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

/-- Commitments to two bits put the language in SZK. -/
theorem inSZK (hm : PTime enc m) (hcommit : O.Efficient fun x (t : Str 2 × Str (m x)) => commit x t.1 t.2)
    (hρ : PApprox enc ρ) (hides : ∀ x ∈ L, ∀ b, (ρ x).map (commit x b) = (ρ x).map (commit x 0))
    (binds : ∀ x ∉ L, ∀ b b' a a', commit x b a = commit x b' a' → b = b') : O.InSZK L := by
  have sizes : PTime enc fun x => (2, 2, 2, m x) := by ptime
  have ask : PTime (ext enc fun x => Str 2 × List (Str 2 × Str (m x))) fun p => if p.2.2 = [] then 0 else p.2.1 := by ptime
  have answers (i : ℕ) : PTime (ext enc fun x => Str 2 × List (Str 2 × Str (m x))) fun p => answer p.2.2 i := by
    unfold answer
    ptime
  have accepts := (hcommit.call PTime.self.weaken (PTime.var.fst.pair (answers 1)).oTime).apply
    (fun p c => decide (c = answer p.2.2 0)) (.decide (.eq .var (answers 0).weaken))
  refine ⟨fun x => verifier (commit x), fun x => prover (commit x) (ρ x), ?_⟩
  exact
    { sizes := sizes.polyTime
      ask := Oracle.efficient_iff.2 ask.oTime
      accepts := Oracle.efficient_iff.2 accepts
      complete := fun x mem => le_trans (by norm_num) (complete (hides x mem))
      sound := fun x notMem cheat => (sound (binds x notMem) cheat).trans (by norm_num)
      zeroKnowledge := isZeroKnowledge hm hcommit hρ hides }

end ThreeMessages

/-! ## From one bit to two -/

section Twice
variable {r c : ℕ} (commit : F2 → Str r → Str c) (ρ : Law (Str r))

/-- Two commitments to one bit each, with openings and commitments padded to the same length. -/
def commitTwice (b : Str 2) (a : Str (r + r + (c + c))) : Str (r + r + (c + c)) :=
  Fin.append (fun _ => 0) (Fin.append (commit (b 0) (left (left a))) (commit (b 1) (right (left a))))

variable (c) in
/-- Two independent openings, padded likewise. -/
def twoOpenings : Law (Str (r + r + (c + c))) := (ρ.prod ρ).map fun a => Fin.append (Fin.append a.1 a.2) fun _ => 0

variable {commit ρ}

theorem commitTwice_hides (hides : ∀ b, ρ.map (commit b) = ρ.map (commit 0)) (b : Str 2) :
    (twoOpenings c ρ).map (commitTwice commit b) = (twoOpenings c ρ).map (commitTwice commit 0) := by
  have independent (b : Str 2) : (twoOpenings c ρ).map (commitTwice commit b) =
      ((ρ.map (commit (b 0))).prod (ρ.map (commit (b 1)))).map fun y => Fin.append (fun _ => 0) (Fin.append y.1 y.2) := by
    simp [twoOpenings, commitTwice, Law.prod]
  rw [independent, independent, hides (b 0), hides (b 1)]
  rfl

theorem commitTwice_binds (binds : ∀ b b' a a', commit b a = commit b' a' → b = b') (b b' a a')
    (same : commitTwice commit b a = commitTwice commit b' a') : b = b' := by
  have first := congrArg (fun y => left (right y)) same
  have second := congrArg (fun y => right (right y)) same
  simp only [commitTwice, left_append, right_append] at first second
  exact funext (Fin.forall_fin_two.2 ⟨binds _ _ _ _ first, binds _ _ _ _ second⟩)

end Twice

/-- **A language is in SZK** if its instances define commitments to a bit that hide on yes-instances and bind on
no-instances. -/
theorem Oracle.inSZK_of_commitments {r c : α → ℕ} {commit : ∀ x, F2 → Str (r x) → Str (c x)} {ρ : ∀ x, Law (Str (r x))}
    (hr : PTime enc r) (hc : PTime enc c) (hcommit : O.Efficient fun x (t : F2 × Str (r x)) => commit x t.1 t.2)
    (hρ : PApprox enc ρ) (hides : ∀ x ∈ L, ∀ b, (ρ x).map (commit x b) = (ρ x).map (commit x 0))
    (binds : ∀ x ∉ L, ∀ b b' a a', commit x b a = commit x b' a' → b = b') : O.InSZK L := by
  have first := hcommit.call (e := ext enc fun x => Str 2 × Str (r x + r x + (c x + c x)))
    (x := fun p => (p.2.1 0, left (left p.2.2))) PTime.self.weaken (PTime.oTime (by ptime))
  have second := hcommit.call (e := ext enc fun x => Str 2 × Str (r x + r x + (c x + c x)))
    (x := fun p => (p.2.1 1, right (left p.2.2))) PTime.self.weaken (PTime.oTime (by ptime))
  have both := (first.pair second).apply fun p y => Fin.append (fun _ : Fin (r p.1 + r p.1) => 0) (Fin.append y.1 y.2)
  exact ThreeMessages.inSZK (commit := fun x => commitTwice (commit x)) (ρ := fun x => twoOpenings (c x) (ρ x))
    (by ptime) (efficient_iff.2 both) (by unfold twoOpenings; ptime) (fun x mem => commitTwice_hides (hides x mem))
    fun x notMem => commitTwice_binds (binds x notMem)

end OneWayActions
