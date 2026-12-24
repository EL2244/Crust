import KeysThatCompose.Derivations
import KeysThatCompose.Formulas.RunningTime.FirstLine
import KeysThatCompose.Formulas.Soundness
import KeysThatCompose.Statements.Logic

/-!
# Running a proof in the logic of cosets (Section 7)

`Derivations` runs any sequence of lines and rounds as a key agreement. What remains is to make such a sequence from a
derivation in the logic, of which the parties are given only the formulas.

* `Positions`, `Lines`: a formula shares a bit among its literals, and so is a line.
* `Gadgets`, `LiteralRules`: each rule about literals is a move by Bob alone, followed by at most three rounds.
* `Gates`, `Shapes`, `Wiring`: the parties find the rules that lead from one formula to the next, and wire them
  together.
* `Rounds`, `Derivation`: so a step takes as many rounds as Table 2 says, and the steps are run one after the other.
* `FirstLine`: a formula that looks true hides Alice's bit.
* `RunningTime`: all this takes polynomial time.
* `Soundness`: as a by-product, the rules are sound.
-/

noncomputable section
namespace KeysThatCompose
open Complexity Cryptography Derivations Filter

theorem rules_are_sound : Logic.RulesAreSound := fun _ _ _ _ _ _ _ _ _ _ derives => derives.sound

namespace Logic

-- Points are deeply nested tables, so the terms for their codes are long.
set_option synthInstance.maxSize 1024

variable {L : Level} [Robust L] {G X : ℕ → Type} [∀ n, Coded (G n)] [∀ n, Group (G n)] [∀ n, Finite (G n)]
  [∀ n, Coded (X n)] [∀ n, Bits (X n)] [∀ n, Coded (Idx (X n))] [∀ n, MulAction (G n) (X n)]
  {H : ∀ n, ℕ → Subgroup (G n)} {ν : ∀ n, Law (X n)} {start : ∀ n, Formula (G n)}
  {lines : ∀ n, List (ℕ × Formula (G n))} {goal : ∀ n, Literal (G n)} {test : ∀ n, X n × X n → Bool}
  {places : ℕ → Finset Position} {known : ∀ n, Finset (Literal (G n))} (hG : PGroup enc G)
  (draw : PApprox (ext enc fun _ => ℕ) fun p => uniformIn (H p.1 p.2)) (hX : PAction enc G X) (blocks : PSpace enc X)
  (hstart : PTime enc start)
include hG draw hX blocks hstart

/-- The parties can write down their lines and rounds. -/
theorem runnable [∀ n, DecidableEq (G n)] (hplaces : PTime enc places) (hknown : PTime enc known)
    (hlines : PTime enc lines) (htest : PTime (ext enc fun n => X n × X n) fun p => test p.1 p.2) :
    Runnable (fun n (x : X n) => derivation (places n) (known n) (H n) x (fun y => test n (x, y)) (start n) (lines n))
      (fun _ x => point x) fun n => rounds (lines n) :=
  have _ := Listed.coeFinset hplaces
  have _ := Listed.coeFinset hknown
  { derivation := by ptime [pderivation]
    action := Wreath.paction (by ptime) (.pi (.const (Fin 3)) hX) }

/-- If the first formula looks true, then the first line hides Alice's bit. -/
theorem hides_of_looksTrue (hplaces : PTime enc places) (hknown : PTime enc known)
    (covers : ∀ n, Covers (places n) (known n) (start n))
    (looks : L fun n S ε => (start n).Holds (LooksTrue (H n) (ν n) S ε)) :
    L fun n => Hides (ν n) fun x =>
      ((start n).line (S := known n) (places n) (H n)).holding (point (S := known n) x) := by
  have := Listed.coeFinset hplaces
  have := this.bounded
  have := Listed.coeFinset hknown
  obtain ⟨gates, few, near⟩ := exists_nearCirc_forall (e := enc) (k := fun n => n)
    (f := fun n (i : Finset (Share (places n)) × Share (places n) × F2) (y : X n × X n) =>
      plant (known n) (H n) (start n) i.1 i.2.1 i.2.2 y) (by ptime) .self (by ptime) (by ptime) (by ptime)
  refine reduce_with_loss looks (fun _ _ _ _ _ h hS hε => h.mono fun _ looks => Indist.mono looks hS hε) (by monotonic)
    few (fun n => 6 * Fintype.card (Share (places n))) (by ptime) (.of_forall fun n S ε tiny _ holds => ?_)
  refine (holds.hides _ (covers n) (by positivity) (le_trans (by positivity) tiny) fun U v a => near n (U, v, a)).mono
    le_rfl ?_
  push_cast
  linarith [mul_le_mul_of_nonneg_left tiny (Nat.cast_nonneg (Fintype.card (Share (places n))))]

/-- **Theorem 7.3,** at any level of security. -/
theorem keyAgreement_of_derives (hν : PApprox enc ν) (hlines : PTime enc lines)
    (htest : PTime (ext enc fun n => X n × X n) fun p => test p.1 p.2)
    (derives : ∀ n, Derives (H n) (start n) (lines n) (.lit (goal n)))
    (looks : L fun n S ε => (start n).Holds (LooksTrue (H n) (ν n) S ε))
    (refutes : L fun n _ ε => NearlyAll (ν n) ε fun x => Refutes (H n) (fun y => test n (x, y)) x (goal n)) :
    KeyAgreementIn (fun n => 2 * rounds (lines n) + 3) L := by
  classical
  obtain ⟨places, known, hplaces, hknown, covers⟩ :
      ∃ (places : ℕ → Finset Position) (known : ∀ n, Finset (Literal (G n))), PTime enc places ∧ PTime enc known ∧
        ∀ n, ∀ A ∈ start n :: (lines n).map (·.2), Covers (places n) (known n) A :=
    ⟨fun n => placesIn (start n :: (lines n).map (·.2)), fun n => literalsIn (start n :: (lines n).map (·.2)), by ptime,
      by unfold literalsIn; ptime, fun _ _ => covers_of_mem⟩
  exact (runnable hG draw hX blocks hstart hplaces hknown hlines htest).keyAgreement hν
    (.of_forall fun n x => (derives n).valid x _ (covers n))
    (Robust.error_le refutes (.of_forall fun n => (ν n).pr_mono fun _ => mt ((derives n).reveals (covers n))))
    (hides_of_looksTrue hG draw hX blocks hstart hplaces hknown (fun n => covers n _ List.mem_cons_self) looks)

end Logic

theorem running_a_proof : Logic.RunningAProof := by
  intro G _ _ _ H C ν groups masks cipher hν start lines goal hstart hlines derives test htest
  have draw : PApprox (ext enc fun _ => ℕ) fun p => uniformIn (H p.1 p.2) :=
    (Drawable.papprox masks).pull (fun p : Σ _ : ℕ, ℕ => (p.1, p.2)) .self
  have group : PGroup enc G := groups.pgroup (μ := fun n => uniformIn (H n 0)) (by ptime)
  exact Logic.keyAgreement_of_derives group draw (cipher.paction .self) (cipher.pspace .self) hstart.ptime hν.papprox
    hlines.ptime (efficient_iff.1 htest) derives (AsLongAs.intro (.of_forall fun _ _ _ => And.left))
    (AsLongAs.intro (.of_forall fun _ _ _ => And.right))

end KeysThatCompose
