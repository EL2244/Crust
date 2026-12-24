import TwoSource.Condenser
import TwoSource.Condenser.Evaluation
import TwoSource.Seeded.Time
import TwoSource.GoodSeeds.Time
import TwoSource.NorCircuits.Time
import TwoSource.FoldedCodes.Time

/-!
# The condenser runs in polynomial time

Every parameter is polynomial in `s`, and there are `h = ⌈log n' / log s⌉` levels. So a tree has `s ^ O(h)` vertices,
which is polynomial in `s` and `n'`.
-/

noncomputable section

namespace TwoSource

open Complexity Condenser

universe u

variable {A : Type u} {e : A → Tree} {s n n' : A → ℕ}

@[ptime] theorem ptime_levels (hs : PTime e s) (hn : PTime e n') : PTime e fun a => levels (s a) (n' a) := by
  unfold levels
  ptime

@[ptime] theorem ptime_seedLength (hs : PTime e s) : PTime e fun a => Condenser.seedLength (s a) :=
  (hs.powConst 7).powConst c₁

@[ptime] theorem ptime_ratio (hs : PTime e s) : PTime e fun a => ratio (s a) := by
  unfold ratio
  ptime

@[ptime] theorem ptime_voteLength (hs : PTime e s) : PTime e fun a => voteLength (s a) :=
  (PTime.const 2).clog ((ptime_seedLength hs).powConst c₀)

/-- The least power of `s` above `n` is at most `s n`. -/
theorem pbound_pow_clog (hs : PTime e s) (hn : PTime e n) : PBound e fun a => s a ^ Nat.clog (s a) (n a) := by
  refine ((hs.pbound.mul hn.pbound).add (.const 1)).of_le fun a => ?_
  rcases le_or_gt (s a) 1 with small | large
  · simp [Nat.clog_of_left_le_one small]
  rcases (n a).eq_zero_or_pos with zero | pos
  · simp [zero]
  · exact (Nat.pow_clog_lt_mul large pos).le.trans (Nat.le_succ _)

theorem ptime_two_pow_voteLength (hs : PTime e s) : PTime e fun a => 2 ^ voteLength (s a) :=
  (PTime.const 2).powNat (ptime_voteLength hs) (pbound_pow_clog (.const 2) ((ptime_seedLength hs).powConst c₀))

@[ptime] theorem ptime_width (hs : PTime e s) : PTime e fun a => width (s a) := by
  have := ptime_two_pow_voteLength hs
  unfold width
  ptime

@[ptime] theorem ptime_growth (hs : PTime e s) (hn : PTime e n') : PTime e fun a => growth (s a) (n' a) := by
  unfold growth
  ptime

/-- Any polynomial in `s`, raised to the number of levels, is polynomial. -/
theorem pbound_pow_levels {f : ℕ → ℕ} (hf : PTime enc f) (hs : PTime e s) (hn : PTime e n') :
    PBound e fun a => f (s a) ^ levels (s a) (n' a) := by
  obtain ⟨c, hc⟩ := PBound.exists_le_pow (α := {s : ℕ // 2 ≤ s}) (n := Subtype.val)
    (hf.pbound.pull Subtype.val .self) Subtype.property
  refine ((pbound_pow_clog hs hn).pow c).of_le fun a => ?_
  rcases le_or_gt (s a) 1 with small | large
  · simp [levels, Nat.clog_of_left_le_one small]
  · exact (Nat.pow_le_pow_left (hc ⟨s a, large⟩) _).trans_eq (pow_right_comm ..)

@[ptime] theorem ptime_points (hs : PTime e s) (hn : PTime e n') : PTime e fun a => points (s a) (n' a) :=
  ((ptime_width hs).mulNat (ptime_width hs)).mulNat
    ((ptime_ratio hs).powNat (ptime_levels hs hn) (pbound_pow_levels (ptime_ratio .self) hs hn))

variable {x : ∀ a, BitString (n a)}

theorem efficient_elections {y : ∀ a, Label (s a) (n' a)} (hs : PTime e s) (hn : PTime e n') (hx : PTime e x)
    (hy : PTime e y) : Elections.Efficient e (fun a => elections (s a) (n a) (n' a)) x y := by
  have longest := pbound_pow_levels (f := fun s => ratio s + 1) (by ptime) hs hn
  have length_le (a : A) {j : ℕ} (hj : j ≤ levels (s a) (n' a)) :
      ratio (s a) ^ j ≤ (ratio (s a) + 1) ^ levels (s a) (n' a) :=
    (Nat.pow_le_pow_left (Nat.le_succ _) j).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hj)
  refine ⟨ptime_levels hs hn, ptime_width hs, ?W₀, ?size, hy, ?short, ?symbol, ?vote⟩
  case W₀ => dsimp only; ptime [ptime_two_pow_voteLength]
  case size =>
    exact pbound_pow_levels (f := fun s => width s + rootFanIn (2 ^ voteLength s) + 1)
      (by ptime [ptime_two_pow_voteLength]) hs hn
  case short =>
    obtain ⟨b, hb, le⟩ := Bounded.list (e := e) (β := fun a => ZMod (fieldSize (points (s a) (n' a))))
      (by ptime) longest
    exact ⟨b, hb, fun a j hj f c => le a ⟨_, (length_foldedSymbol _ _ f c).trans_le (length_le a hj.le)⟩⟩
  case symbol =>
    have length : PTime (ext e fun _ => ℕ) fun p => ratio (s p.1) ^ min p.2 (levels (s p.1) (n' p.1)) :=
      PTime.powNat (by ptime) (by ptime) ((longest.pull _ ptree_ext).of_le fun p => length_le p.1 (min_le_right _ _))
    exact ⟨fun a j => foldedSymbol (generator (points (s a) (n' a))) (ratio (s a) ^ min j (levels (s a) (n' a))),
      fun a j hj => by dsimp only; rw [min_eq_left hj.le], by ptime⟩
  case vote =>
    simp only [Elections.value, Elections.seedOf, Elections.adviceOf, adviceBits]
    unfold labelBits binDigit
    ptime

@[ptime] theorem ptime_condenser {y : ∀ a, BitString (n' a)} (hs : PTime e s) (hx : PTime e x) (hy : PTime e y) :
    PTime e fun a => condenser (s a) (x a) (y a) :=
  have hn : PTime e n' := .of_listed_fin hy.listed
  have length := (ptime_ratio hs).powNat (ptime_levels hs hn) (pbound_pow_levels (ptime_ratio .self) hs hn)
  (efficient_elections hs hn hx (by unfold rootLabel; ptime)).result (hs.powConst 3)

end TwoSource
