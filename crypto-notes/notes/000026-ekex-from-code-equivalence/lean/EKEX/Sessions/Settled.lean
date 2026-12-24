import EKEX.Definitions.Program
import EKEX.Sessions.Accepted
import EKEX.Sessions.HashInputs
import Shared.Algebra.Codes.Volume

/-! # A session without Alice's search

Unless a wrong string has Bob's tag, the course of a session is settled by the coins alone: it ends at the first batch that
is accepted or stopped. The hash function then only fills in the tags and the key, from one input for each batch. -/

noncomputable section
namespace EKEX
open Complexity Function

/-- How a batch ends: the program stops; too few or too many runs are kept; Alice cannot match the tag; or there is a key. -/
inductive Fate
  | stopped | failed | unmatched | accepted
  deriving DecidableEq

namespace Fate

/-- The batches of the list that are played. -/
def reached (v : Fin 8 → Fate) : List (Fin 8) → List (Fin 8)
  | [] => []
  | l :: later => l :: if v l = accepted ∨ v l = stopped then [] else reached v later

/-- The batch that gives the key. -/
def winner (v : Fin 8 → Fate) : List (Fin 8) → Option (Fin 8)
  | [] => none
  | l :: later => if v l = accepted then some l else if v l = stopped then none else winner v later

/-- What is sent after the runs of a batch, if Bob's string hashes to `y`. -/
def ending (salt : Salt) (y : Block) : Fate → Option (Salt × Tag × Option Tag)
  | stopped | failed => none
  | unmatched => some (salt, y.tag, none)
  | accepted => some (salt, y.tag, some y.conf)

@[simp] theorem ending_withKey (v : Fate) (salt : Salt) (y : Block) (k : Key) :
    v.ending salt (y.withKey k) = v.ending salt y := by
  cases v <;> simp only [ending, Block.tag_withKey, Block.conf_withKey]

variable {v : Fin 8 → Fate}

theorem winner_eq_none (h : ∀ l, v l ≠ accepted) (ls : List (Fin 8)) : winner v ls = none := by
  induction ls <;> simp [winner, *]

theorem winner_ne_none (going : ∀ l, v l ≠ stopped) {l : Fin 8} (h : v l = accepted) {ls : List (Fin 8)} (mem : l ∈ ls) :
    winner v ls ≠ none := by
  induction ls <;> grind [winner]

theorem winner_eq_some (going : ∀ l, v l ≠ stopped) {l : Fin 8} (h : v l = accepted) (first : ∀ l' < l, v l' ≠ accepted) :
    winner v (List.finRange 8) = some l := by
  have key : ∀ ls : List (Fin 8), ls.Pairwise (· < ·) → l ∈ ls → winner v ls = some l := by
    intro ls
    induction ls with
    | nil => simp
    | cons a ls ih =>
      intro sorted mem
      rw [List.pairwise_cons] at sorted
      rcases List.mem_cons.1 mem with rfl | mem
      · simp [winner, h]
      · simp [winner, first a (sorted.1 l mem), going, ih sorted.2 mem]
  exact key _ (List.pairwise_lt_finRange 8) (List.mem_finRange l)

end Fate

variable {P : Protocol}

def Protocol.verdict (P : Protocol) (B : Batch P.Messages P.runs) : Fate :=
  if P.Accepts B then .accepted else if B.keptCount < P.fewest ∨ P.most < B.keptCount then .failed else .unmatched

@[simp] theorem Protocol.verdict_ne_stopped (B : Batch P.Messages P.runs) : P.verdict B ≠ .stopped := by
  unfold verdict; split_ifs <;> simp

@[simp] theorem Protocol.verdict_eq_accepted {B : Batch P.Messages P.runs} : P.verdict B = .accepted ↔ P.Accepts B := by
  unfold verdict; split_ifs <;> simp [*]

@[simp] def Outcome.verdict {L : ℕ} : Outcome P L → Fate
  | .completed B => P.verdict B
  | .stopped _ => .stopped

@[simp] def Outcome.string {L : ℕ} : Outcome P L → Fin P.runs → Bool
  | .completed B => B.bobString
  | .stopped _ => fun _ => false

namespace Implementation
variable (I : Implementation P)

/-- What the coins of a session determine. -/
abbrev Play : Type := (Fin 8 → Outcome P I.length) × (Fin 8 → Salt)

attribute [simp] sent

/-- The input that Bob hashes in batch `l`. -/
def point (s : I.Play) (l : Fin 8) : Block := keyInput l (s.2 l) (s.1 l).string

/-- The result of going through the batches `ls`, if Bob's input in batch `l` hashes to `y l`. -/
def settle (s : I.Play) (y : Fin 8 → Block) (ls : List (Fin 8)) : I.Result where
  records := (Fate.reached (fun l => (s.1 l).verdict) ls).map fun l =>
    (I.sent (s.1 l), (s.1 l).verdict.ending (s.2 l) (y l))
  aliceKey := (Fate.winner (fun l => (s.1 l).verdict) ls).map fun l => (y l).key
  bobKey := (Fate.winner (fun l => (s.1 l).verdict) ls).map fun l => (y l).key

def settled (H : Hash) (s : I.Play) : I.Result := I.settle s (fun l => H (I.point s l)) (List.finRange 8)

/-- In some batch, Alice tries a wrong string that has Bob's tag. -/
def Collides (H : Hash) (s : I.Play) : Prop :=
  ∃ l B, s.1 l = .completed B ∧
    ∃ x, B.Tries x ∧ x ≠ B.bobString ∧ (H (keyInput l (s.2 l) x)).tag = (H (keyInput l (s.2 l) B.bobString)).tag

theorem derive_eq_settled {H : Hash} {s : I.Play} (h : ¬I.Collides H s) :
    I.derive H s.1 s.2 (List.finRange 8) = I.settled H s := by
  unfold settled
  induction List.finRange 8 with
  | nil => rfl
  | cons l ls ih =>
    rw [derive]
    cases outcome : s.1 l with
    | stopped sent => simp [settle, Fate.reached, Fate.winner, Fate.ending, outcome]
    | completed B =>
      have only (x) (hx : B.Tries x ∧ (H (keyInput l (s.2 l) x)).tag = (H (keyInput l (s.2 l) B.bobString)).tag) :
          x = B.bobString := by_contra fun ne => h ⟨l, B, outcome, x, hx.1, ne, hx.2⟩
      simp only [ih]
      split
      next bad =>
        have v : P.verdict B = .failed := by
          rw [Protocol.verdict, ite_eq_right fun a => by have := a.1; have := a.2.1; omega, ite_eq_left bad]
        simp [settle, Fate.reached, Fate.winner, Fate.ending, outcome, v]
      next good =>
        split
        next found =>
          have spec := I.first_mem B _ found
          have e := only _ spec
          rw [e] at spec
          have v : P.verdict B = .accepted :=
            Protocol.verdict_eq_accepted.2 ⟨by omega, by omega, spec.1.2⟩
          simp [e, settle, Fate.reached, Fate.winner, Fate.ending, outcome, v, point]
        next missed =>
          have v : P.verdict B = .unmatched := by
            rw [Protocol.verdict, ite_eq_right fun a =>
              missed ⟨B.bobString, ⟨fun i hi => (Bool.and_eq_true_iff.1 hi).1, a.2.2⟩, rfl⟩, ite_eq_right good]
          simp [settle, Fate.reached, Fate.winner, Fate.ending, outcome, v, point]

/-- Alice tries fewer than 3 · 2³² strings in each of eight batches, and a tag has 256 bits. -/
theorem pr_collides (hW : P.runs ≤ 696) (s : I.Play) : (unif Hash).pr (I.Collides · s) ≤ 3 / 2 ^ 221 := by
  refine (Law.pr_exists_le_card_mul_const _ (p := 3 * 2 ^ 32 * (1 / 2 ^ 256)) fun l => ?_).trans (by norm_num)
  cases s.1 l with
  | stopped sent => rw [Law.pr_eq_zero _ fun _ ⟨_, e, _⟩ => by cases e]; positivity
  | completed B =>
    have few : (Finset.univ.filter fun x => hammingDist x B.aliceString ≤ 4).card ≤ 3 * 2 ^ 32 := by
      rw [Code.card_ball, Fintype.card_bool, Fintype.card_fin, Code.ballVolume_two]
      refine (Finset.sum_le_sum fun j _ => Nat.choose_le_choose j hW).trans ?_
      simp only [Nat.choose_eq_descFactorial_div_factorial]
      decide
    refine le_trans (Law.pr_mono _ ?_) <| (Law.pr_exists_mem_le_card_mul _
      ((Finset.univ.filter fun x => hammingDist x B.aliceString ≤ 4).erase B.bobString) fun x hx =>
        pr_same_tag (p := keyInput l (s.2 l) x) (p' := keyInput l (s.2 l) B.bobString) fun e =>
          Finset.ne_of_mem_erase hx (keyInput_injective (by omega) _ _ e).symm).trans ?_
    · rintro H ⟨_, ⟨⟩, x, tries, ne, same⟩
      exact ⟨x, by simp [ne, tries.2], same⟩
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_erase_le.trans few) (by positivity)

/-- A session that gives a key is the same as the session of the exact batches that it is coupled with. -/
theorem settled_eq_exact {o : Fin 8 → Outcome P I.length} {B : Fin 8 → Batch P.Messages P.runs}
    (coupled : ∀ l B', o l = .completed B' → B l = B')
    (key : Fate.winner (fun l => (o l).verdict) (List.finRange 8) ≠ none) (H : Hash) (salt : Fin 8 → Salt) :
    I.settled H (o, salt) = I.settled H (fun l => .completed (B l), salt) := by
  unfold settled
  revert key
  induction List.finRange 8 with
  | nil => exact fun key => (key rfl).elim
  | cons l ls ih =>
    intro key
    cases outcome : o l with
    | stopped sent => simp only [Fate.winner, outcome] at key; simp at key
    | completed B' =>
      obtain rfl := coupled l B' outcome
      by_cases a : P.Accepts (B l)
      · simp [-Outcome.verdict, Outcome.verdict.eq_1, settle, Fate.reached, Fate.winner, outcome, a, point]
      · have := ih (by simpa [-Outcome.verdict, Outcome.verdict.eq_1, Fate.winner, outcome, a] using key)
        simp only [settle, Result.mk.injEq, point, Outcome.verdict.eq_1] at this
        simp only [settle, Result.mk.injEq, point, Fate.reached, Fate.winner, outcome, Outcome.verdict.eq_1,
          Protocol.verdict_eq_accepted, Protocol.verdict_ne_stopped, a, or_self, ite_false, List.map_cons,
          List.cons.injEq, true_and]
        exact this

end Implementation
end EKEX
