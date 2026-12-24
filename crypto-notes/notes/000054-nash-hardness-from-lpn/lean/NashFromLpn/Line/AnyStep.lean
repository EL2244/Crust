import NashFromLpn.Line.Pebbling
import Shared.Complexity.PolyTime.Binary.Nat

/-!
# Any step of the walk is found quickly (Lemma 8.2(d))

The walk is exponentially long, but its state after `u` steps is computed in polynomial time from the binary digits of `u`. We
find the part that contains step `u`, record the effect of the earlier parts, and go on recursively in that part.
-/

noncomputable section
namespace NashFromLpn.Walk
open Complexity

/-! ## The recursion -/

/-- A short list of moves with the same effect as the first `u` steps. -/
def summary : ℕ → ℕ → List Node
  | 0, u => if u = 0 then [] else [[]]
  | d + 1, u => finished d u ++ below (side d u) (summary d (within d u))

theorem pebbled_summary (d u : ℕ) : pebbled (summary d u) = config d u := by
  induction d generalizing u with
  | zero => cases u <;> simp [summary, config, seq]
  | succ d ih =>
    rw [config_descend]
    ext (_ | _) <;> simp [summary, ih, config]

theorem summary_short (d u : ℕ) : (summary d u).length ≤ 4 * d + 1 ∧ ∀ p ∈ summary d u, p.length ≤ d := by
  induction d generalizing u with
  | zero => grind [summary]
  | succ d ih =>
    have : (finished d u).length ≤ 4 ∧ ∀ p ∈ finished d u, p.length ≤ 1 := by unfold finished; split_ifs <;> simp
    have := ih (within d u)
    grind [summary, below]

theorem length_move_le (d u : ℕ) : (move d u).length ≤ d := by
  have := @length_le_of_mem_seq d
  grind [move]

/-- The number of steps that the walker has made in the subtree that it is in, `j` levels below the root. -/
def clock (d u : ℕ) : ℕ → ℕ
  | 0 => u
  | j + 1 => within (d - (j + 1)) (clock d u j)

theorem within_clock {d h : ℕ} (lt : h < d) (u : ℕ) : within h (clock d u (d - (h + 1))) = clock d u (d - h) := by
  rw [show d - h = d - (h + 1) + 1 by omega, clock, show d - (d - (h + 1) + 1) = h by omega]

theorem clock_le (d u j : ℕ) : clock d u j ≤ u := by
  induction j with
  | zero => rfl
  | succ j ih => exact (Nat.sub_le ..).trans ih

/-! ## Its running time

`PTime e x` says that `x a` is computed in polynomial time from the code `e a`. `BTime` says this of a number in binary. -/

variable {α : Type} {e : α → Tree} {d u j : α → ℕ}

@[ptime] theorem btime_steps (hd : PTime e d) : BTime e fun a => steps (d a) :=
  BTime.congr (f := fun a => 4 ^ (d a + 1) / 3) (by polytime) fun a => by have := three_mul_steps (d a); omega

@[ptime] theorem btime_clock (hd : PTime e d) (hu : BTime e u) (hj : PTime e j) : BTime e fun a => clock (d a) (u a) (j a) :=
  let ⟨_, hk, digits⟩ := hu.exists_length
  .recurrence (σ := fun a => clock (d a) (u a)) (fun a i v => within (d a - (i + 1)) v) (fun _ _ _ => rfl) hk.pbound
    (fun a _ _ => (clock_le ..).trans_lt (digits a)) hj hu (by polytime)

/-- A recursion that follows the walker down the tree takes polynomial time, if its results are short. They are worked out from
the leaves upward, with `clock` supplying the argument on each level. -/
theorem ptime_descend {β : Type} [Coded β] {f : ℕ → ℕ → β} {Short : α → β → Prop} (step : ℕ → ℕ → β → β)
    (recursion : ∀ h v, f (h + 1) v = step h v (f h (within h v))) (small : SmallIf e Short)
    (short : ∀ a, ∀ h ≤ d a, ∀ v, Short a (f h v)) (hleaf : PolyTime fun v : Binary ℕ => f 0 v.val)
    (hstep : PolyTime fun x : ℕ × Binary ℕ × β => step x.1 x.2.1.val x.2.2) (hd : PTime e d) (hu : BTime e u) :
    PTime e fun a => f (d a) (u a) := by
  obtain ⟨bound, polynomial, le⟩ := small
  let time (a : α) (h : ℕ) := clock (d a) (u a) (d a - h)
  have first := hleaf.call (e := e) (x := fun a => ⟨time a 0⟩) (by polytime)
  have next := hstep.call (e := ext (ext e fun _ => ℕ) fun _ => β) (x := fun p => (p.1.2, ⟨time p.1.1 (p.1.2 + 1)⟩, p.2))
    (by polytime)
  have upward (a : α) (h : ℕ) (lt : h < d a) : f (h + 1) (time a (h + 1)) = step h (time a (h + 1)) (f h (time a h)) := by
    simp only [time, recursion, within_clock lt]
  exact (PTime.recurrence_of_small (σ := fun a h => f h (time a h)) (f := fun a h => step h (time a (h + 1))) upward hd first next
    polynomial fun a h hh => le a _ (short a h hh _)).congr fun a => by simp [time, clock]

/-- **Lemma 8.2(d),** for the next move, -/
@[ptime] theorem ptime_move (hd : PTime e d) (hu : BTime e u) : PTime e fun a => move (d a) (u a) :=
  ptime_descend (fun h v p => if v = 2 * steps h ∨ 4 * steps h < v then [] else side h v :: p) move_descend
    (.length_le hd.pbound (.const F2)) (fun _ _ le _ => (length_move_le ..).trans le)
    ((PTime.const []).congr fun _ => List.length_eq_zero_iff.1 (Nat.le_zero.1 (length_move_le ..))).polyTime (by polytime) hd hu

/-- and for the configuration. -/
@[ptime] theorem ptime_config (hd : PTime e d) (hu : BTime e u) : PTime e fun a => config (d a) (u a) := by
  have : PTime e fun a => summary (d a) (u a) :=
    ptime_descend (fun h v l => finished h v ++ below (side h v) l) (fun _ _ => rfl)
      (.list (n := fun a => 4 * d a + 1) (by polytime) (.length_le hd.pbound (.const F2)))
      (fun _ h _ v => by have := summary_short h v; grind) (by unfold summary; polytime) (by polytime) hd hu
  simp only [← pebbled_summary]
  polytime

end NashFromLpn.Walk
