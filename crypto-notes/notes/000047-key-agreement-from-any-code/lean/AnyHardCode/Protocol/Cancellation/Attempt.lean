import AnyHardCode.Protocol.Attempts

/-! # Why Eve cannot follow: the cancellation of Sections 3.3 and 9.1

Alice uses one random bit as her secret throughout. Bob's bit is a guess at hers. He makes real requests down to some line
and empty ones after it, and the relay lets his right guesses end one line earlier than his wrong ones. In the signed count
of the runs everything cancels, except for the runs that end at the top. -/

noncomputable section
namespace AnyHardCode.Cancellation
open Complexity Attempt

variable {m : ℕ}

/-- Bob has `4 m + 1` plans, of the following three forms. -/
abbrev Plan (m : ℕ) : Type := Option (Fin m × (F2 ⊕ F2))

/-- He goes to the bottom and reads Alice's bit. -/
@[match_pattern] abbrev Plan.read : Plan m := none

/-- He guesses `1` and stops at line `j + e`. -/
@[match_pattern] abbrev Plan.stop (j : Fin m) (e : F2) : Plan m := some (j, .inl e)

/-- He guesses `0` and relays at line `j`. This plan is listed twice. -/
@[match_pattern] abbrev Plan.relay (j : Fin m) (e : F2) : Plan m := some (j, .inr e)

/-- Real requests before round `j`, the move `last` in it, and empty requests after it. -/
def movesUntil (j : ℕ) (last : Move Unit) (r : ℕ) : Move Unit := if r < j then .ask 1 else if r = j then last else .ask 0

/-- One run of Construction 9.1. -/
def attempt (m : ℕ) : Attempt m Unit F2 (Plan m) where
  planA := unif F2
  planB := unif (Plan m)
  secret a _ _ := a
  move b r _ := match b with
    | .read => movesUntil m (.relay 0 ()) r
    | .stop j e => movesUntil j (.ask e) r
    | .relay j _ => movesUntil j (.relay 0 ()) r
  legal b j _ _ _ _ := by split <;> grind [movesUntil]
  announce _ _ := 0
  keeps _ _ := true
  bitA a := a
  bitB b read := match b with
    | .read => read ()
    | .stop .. => 1
    | .relay .. => 0

/-- The line at which a run ends, when Alice's bit is `a`. -/
def lastLine (a : F2) : Plan m → ℕ
  | .read => m
  | .stop j e => j + e.val
  | .relay j _ => j + a.val

variable (m) in
/-- The view of a run that ends at line `j`. -/
def endingAt (a : F2) (j : ℕ) : View m Unit where
  kind r _ := if r < j then 1 else 0
  secret r _ := if r < j then a else 0
  announced _ := 0
  kept := true

theorem kind_movesUntil (j : ℕ) (last : Move Unit) (r : ℕ) (held : Unit → F2) :
    (movesUntil j last r).kind held = if r < j + (last.kind held).val then 1 else 0 := by
  rcases F2.eq_zero_or_one (last.kind held) with kind | kind <;> simp only [kind, ZMod.val_zero, ZMod.val_one] <;>
    grind [movesUntil, Move.kind]

theorem view_eq (a : F2) (b : Plan m) : (attempt m).view (a, b) = endingAt m a (lastLine a b) := by
  have kinds (r : Fin m) (i) : (attempt m).kinds (a, b) r i = if r < lastLine a b then 1 else 0 :=
    match b with
    | .read => by simp [kinds, attempt, lastLine, movesUntil]
    | .stop .. => kind_movesUntil ..
    | .relay .. => (kind_movesUntil ..).trans (by rw [Move.kind_relay, zero_add]; rfl)
  simp only [view, kinds, ite_mul, one_mul, zero_mul]
  rfl

theorem score_read (u a : F2) : (attempt m).score u (a, .read) = if a = u then 1 else -1 := by
  simp [score, kept, kinds, attempt, movesUntil]

theorem score_stop (u a : F2) (j e) : (attempt m).score u (a, .stop j e) = if 1 = u then 1 else -1 := rfl

theorem score_relay (u a : F2) (j e) : (attempt m).score u (a, .relay j e) = if 0 = u then 1 else -1 := rfl

theorem ex_plans (φ : F2 × Plan m → ℝ) : (attempt m).plans.ex φ = (unif F2).ex fun a => (φ (a, .read) +
    ∑ j, (φ (a, .stop j 0) + φ (a, .stop j 1) + (φ (a, .relay j 0) + φ (a, .relay j 1)))) / (4 * m + 1) :=
  (unif F2).ex_congr fun a => (ex_unif (Plan m) fun b => φ (a, b)).trans <| by
    simp [Fintype.sum_option, Fintype.sum_prod_type, F2.sum_univ, mul_comm]

/-- Bob's guess is slightly more likely to be right than wrong, because of the plan in which he reads. -/
theorem correlation_eq : (attempt m).correlation = 1 / (4 * m + 1) := by
  show ((attempt m).plans.ex fun w => (attempt m).score w.1 w) = _
  simp [ex_plans, ex_unif_F2, score_read, score_stop, score_relay]

/-- **The cancellation.** Weighted by Bob's guess, the runs telescope to those that end at the top, and these do not show
Alice's bit. -/
theorem hides : (attempt m).Hides := fun f => by
  let D (a : F2) (j : ℕ) := f (endingAt m a j)
  have telescope (a) : ∑ j : Fin m, (D a j - D a (j + 1)) = D a 0 - D a m := by
    rw [← Finset.sum_range_sub', Finset.sum_range]
  have top : D 1 0 = D 0 0 := by simp [D, endingAt]
  calc _ = (unif F2).ex fun a =>
        (if a = 1 then 1 else -1) * (D a m + ∑ j : Fin m, (D a j - D a (j + 1))) / (4 * m + 1) := by
        rw [ex_plans]
        refine Law.ex_congr _ fun a => ?_
        simp only [score_read, score_stop, score_relay, view_eq, lastLine, mul_add, Finset.mul_sum]
        congr! 3 with j
        rcases F2.eq_zero_or_one a with rfl | rfl <;> simp [D, ZMod.val_one] <;> ring
    _ = 0 := by simp [telescope, ex_unif_F2, top, neg_div]

end AnyHardCode.Cancellation
