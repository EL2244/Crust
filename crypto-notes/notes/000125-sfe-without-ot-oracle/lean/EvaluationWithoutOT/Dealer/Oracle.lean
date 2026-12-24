import EvaluationWithoutOT.Sessions.Oracle

/-!
# The dealer who leaks (Section 8.1)

Each session has a dealer, who picks an outcome and a secret phase `τ`. In every phase each role has a backup bit. These
are independent coins before `τ`, and equal the outcome from `τ` on. The dealer's clock is a sequence of long random
tags, which the two roles obtain in turn. Whoever presents the first `k` tags sees the backup bits of past phases, and
all of them if the dealer has leaked. A higher level costs more, has more leaks, and shows everything one tag earlier.

The session also has the coins of the referee of Section 8.3. No request reads them.
-/

noncomputable section
namespace EvaluationWithoutOT
open Finset

/-- The law on `1, …, W` that exceeds `v` with probability `S v`. -/
def lawOfSurvival (S : ℕ → ℝ) (W : ℕ) (step : ∀ v, S (v + 1) ≤ S v) (first : S 0 = 1) (last : S W = 0) : Law ℕ :=
  (Law.ofFinset (range W) (fun v => S v - S (v + 1)) (fun v _ => sub_nonneg.2 (step v))
    (by rw [sum_range_sub', first, last, sub_zero])).map (· + 1)

/-- A cell that is 1 with probability `p`, and otherwise 0. -/
def bitLaw (p : ℝ) : Law ℕ := (coin p).map Bool.toNat

/-- The parameters of the dealer at one security parameter. -/
structure Dealer where
  keys : ℕ
  /-- The phases are `0, …, W`. -/
  W : ℕ
  W_pos : 0 < W
  /-- The levels are `0, …, levels`. Each level but the lowest adds `groups` leaks. -/
  levels : ℕ
  groups : ℕ
  /-- The level `l` costs `base ^ l`. -/
  base : ℕ

namespace Dealer

/-- The cells of a session. -/
inductive Addr
  | tag (i : ℕ)
  | outcome
  /-- The secret phase `τ`. -/
  | time
  /-- The backup bit of a role in the phase `v`, if `v < τ`. -/
  | coin (j : Role) (v : ℕ)
  /-- The phase in which a leak occurs. It is seen at the levels above `l`. -/
  | leak (l e : ℕ)
  /-- Whether the referee is silent in his step `m`, if the backup bits that are 1 are those in `z`. -/
  | referee (m : ℕ) (z : Finset (Role × ℕ))
  deriving DecidableEq

abbrev Session := Addr → ℕ

/-- A bit for each role and phase. -/
abbrev Bits := Role → ℕ → Bool

/-- The backup bits (Figure 3). -/
def backup (x : Session) : Bits := fun j v => if v < x .time then x (.coin j v) = 1 else x .outcome = 1

/-- The bits of the phases below `v` are the same. -/
def AgreeBelow (v : ℕ) (z z' : Bits) : Prop := ∀ j, ∀ w < v, z j w = z' j w

variable (d : Dealer)

/-! ## The clock -/

/-- The phase after `k` tags. -/
def phase (k : ℕ) : ℕ := k / (d.levels + 4)

/-- The number of tags. The last two are sent in the phase `W`. -/
def length : ℕ := d.W * (d.levels + 4) + 1

/-- The role that obtains the tag `i`, counting from 0. -/
def turn (i : ℕ) : Role := i % 2 = 1

/-- The first `k` tags. -/
def tags (x : Session) (k : ℕ) : Word := (List.range k).map fun i => x (.tag i)

/-- The word is a prefix of the session's tags. -/
def Valid (w : Word) (x : Session) : Prop := w.length ≤ d.length ∧ w = tags x w.length

open Classical in
/-- How far the keys of the roles `J` can take a valid word of length `k`. -/
def reach (J : Set Role) (k : ℕ) : ℕ :=
  if turn k ∉ J then k else if turn (k + 1) ∉ J then min (k + 1) d.length else d.length

/-! ## Requests -/

/-- After `k` tags, the level `l` has published the phases below this one. -/
def published (l k : ℕ) : ℕ := d.phase (k + l - (d.levels + 1))

/-- After `k` tags, the level `l` sees the leaks up to this phase. -/
def horizon (l k : ℕ) : ℕ := d.phase (k + l + 2)

/-- After `k` tags, the level `l` has seen a leak. -/
def Leaked (l k : ℕ) (x : Session) : Prop := ∃ l' < l, ∃ e < d.groups, x (.leak l' e) ≤ d.horizon l k

/-- What is known of the backup bits, of `τ` and of the times of the leaks. -/
@[ext] structure Revealed where
  bits : Role → ℕ → Option Bool
  time : ℕ
  leaks : ℕ → ℕ → ℕ

open Classical in
/-- The paper's `Λ`: what the level `l` shows to everybody after `k` tags. A time that has not yet come is cut off. -/
def revealed (l k : ℕ) (x : Session) : Revealed where
  bits j v := if v < d.published l k ∨ d.Leaked l k x ∧ v ≤ d.W then some (backup x j v) else none
  time := min (x .time) (d.published l k)
  leaks l' e := if l' < l ∧ e < d.groups then min (x (.leak l' e)) (d.horizon l k + 1) else 0

structure Request where
  level : ℕ
  word : Word

@[ext] structure Reply where
  tags : Word
  /-- The backup bits of the roles whose keys were shown, up to the current phase. -/
  own : Role → ℕ → Option Bool
  revealed : Revealed

open Classical in
/-- What the level `l` tells the holder of the keys of the roles `J` after `k` tags. -/
def reply (J : Set Role) (l k : ℕ) (x : Session) : Reply where
  tags := tags x k
  own j v := if j ∈ J ∧ v ≤ d.phase k then some (backup x j v) else none
  revealed := d.revealed l k x

open Classical in
/-- One request does the work of the paper's Tag, Test, Backup and Leak. A valid word is extended as far as the shown
keys allow, and the reply is all that can be learned there. -/
def serve (J : Set Role) (r : Request) (x : Session) : Option Reply :=
  if d.Valid r.word x then some (d.reply J (min r.level d.levels) (d.reach J r.word.length) x) else none

/-! ## The dealer's coins -/

/-- The probability that `τ > v`. -/
def survival (v : ℕ) : ℝ := ((d.W - v : ℕ) / d.W) ^ 2

theorem survival_anti {u v : ℕ} (h : u ≤ v) : d.survival v ≤ d.survival u := by unfold survival; gcongr

/-- The law of `τ`. A late phase is less likely than an early one (Section 3.3). -/
def timeLaw : Law ℕ :=
  lawOfSurvival d.survival d.W (fun v => d.survival_anti (Nat.le_succ v)) (by simp [survival, d.W_pos.ne'])
    (by simp [survival])

/-- The probability that a given leak has occurred by the phase `v`. -/
def leakProb (v : ℕ) : ℝ := if v = 0 then 0 else min 1 (512 / ((d.W - v : ℕ) + 1))

theorem leakProb_le_succ (v : ℕ) : d.leakProb v ≤ d.leakProb (v + 1) := by
  rw [leakProb, leakProb, ite_eq_right (Nat.succ_ne_zero v)]
  split_ifs
  · positivity
  · gcongr; omega

/-- The law of the phase in which a given leak occurs. -/
def leakLaw : Law ℕ :=
  lawOfSurvival (1 - d.leakProb ·) d.W (fun v => sub_le_sub_left (d.leakProb_le_succ v) 1) (by simp [leakProb])
    (by norm_num [leakProb, d.W_pos.ne'])

/-- The random cells that requests read. -/
def dealerCells : Finset Addr :=
  (range d.length).image .tag ∪ {.outcome, .time} ∪ (univ ×ˢ range (d.W + 1)).image (fun c => .coin c.1 c.2) ∪
    (range d.levels ×ˢ range d.groups).image fun c => .leak c.1 c.2

def dealerCellLaw : Addr → Law ℕ
  | .tag _ => unifOn (range (2 * d.keys ^ 2 + 1)) nonempty_range_add_one
  | .time => d.timeLaw
  | .leak _ _ => d.leakLaw
  | _ => bitLaw (1 / 2)

/-! ## The referee's coins

A new phase begins, then the previous one is published, and so on. So at the *stage* `i` the phases below `dealt i` have
begun and those below `i / 2` are public. The referee's *step* `m` leads from the stage `m` to the next. -/

/-- The number of phases that have begun at the stage `i`. -/
def dealt (i : ℕ) : ℕ := (i + 1) / 2 + 1

/-- The probability that `τ` is not yet public at the stage `i` and that the bits dealt are those of `z`, divided by the
probability that uniform bits are those of `z`. -/
def density (i : ℕ) (z : Bits) : ℝ :=
  4 ^ dealt i * (randomCells d.dealerCells d.dealerCellLaw).pr fun x =>
    i / 2 ≤ x .time ∧ AgreeBelow (dealt i) (backup x) z

/-- A lower bound on the ratio of any two densities before and after the step `m`. -/
def evenness (m : ℕ) : ℝ :=
  d.survival (m / 2 + 1) / (d.survival (m / 2 + 1) + 16 * (d.survival (m / 2 - 1) - d.survival (m / 2 + 1)))

/-- The referee is silent with the probability that undoes the change in density, as in rejection sampling. -/
def silence (m : ℕ) (z : Bits) : ℝ := d.evenness m * d.density m z / d.density (m + 1) z

/-! ## The oracle -/

/-- The referee has a coin for each step and each pattern of backup bits. -/
def cells : Finset Addr :=
  d.dealerCells ∪ (range (2 * d.W) ×ˢ (univ ×ˢ range (d.W + 1)).powerset).image fun c => .referee c.1 c.2

def cellLaw : Addr → Law ℕ
  | .referee m z => bitLaw (d.silence m fun j v => (j, v) ∈ z)
  | a => d.dealerCellLaw a

def service : Service Addr Request (Option Reply) where
  keys := d.keys
  cells := d.cells
  cellLaw := d.cellLaw
  serve := d.serve
  price r := d.base ^ min r.level d.levels

/-- The coin-tossing oracle, with the dealer `Δ κ` at the security parameter `κ`. -/
abbrev services (Δ : ℕ → Dealer) : ℕ → Service Addr Request (Option Reply) := fun κ => (Δ κ).service

end Dealer
end EvaluationWithoutOT
