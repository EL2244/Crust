import SizeDepth.LowerBound.PlainMachine
import SizeDepth.LowerBound.OneCell

/-!
# Refereeing a path with local rules

Step 2 of the proof of Lemma 9.2. The paper checks the path with the circuit of Pippenger and Fischer. Since quantifiers are
at hand, we use three more blocks of them instead. The existential player writes down the history of the path: the state and
the cells under the heads, at each step. The universal player names a cell, and the existential player shows, by following
that cell through the history, that it was read correctly.
-/

namespace SizeDepth.Reduction

open Complexity

/-- A head that writes `x` on a blank tape. Following a cell through this sweep looks up one bit of `x`. -/
def sweep (x : List Bool) (k : ℕ) : Access := ⟨none, x[k]?, .right⟩

theorem position_sweep (x : List Bool) (k : ℕ) : position (sweep x) k = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [position, ih]; rfl

theorem content_sweep (x : List Bool) (p : ℤ) (k : ℕ) : content (sweep x) p none k = if p < k then tapeOf x p else none := by
  induction k with
  | zero => simp only [content, tapeOf]; grind
  | succ k ih => rw [content, ih, position_sweep]; simp only [sweep, tapeOf]; grind

theorem content_sweep_of_le {x : List Bool} {r : ℕ} (long : x.length ≤ r) (p : ℤ) : content (sweep x) p none r = tapeOf x p := by
  rw [content_sweep, tapeOf]
  grind

theorem readsRight_sweep (x : List Bool) (p : ℤ) (r : ℕ) : ReadsRight (sweep x) p none r := fun k _ on => by
  rw [content_sweep, on, position_sweep, ite_eq_right (lt_irrefl _)]
  rfl

namespace PlainMachine

variable {Q τ : Type} (M : PlainMachine Q τ) (x : List Bool) (a : ℕ → Bool) (L r : ℕ)

/-- What the head on the tape `t` does in a step. -/
def access (t : τ) (v : View Q τ) : Access := ⟨v.read t, M.write v t, M.move v t⟩

/-- The history `h` starts in the first state, follows the moves `a` and the program, and ends in an accepting state. Nothing is
said yet about whether it reads what is on the tapes. -/
def Obeys (h : ℕ → View Q τ) : Prop :=
  ((h 0).state = M.start ∧ M.accepting (h r).state) ∧ (∀ k < r, (h k).choice = M.pick a k (h k).state) ∧
    ∀ k < r, (h (k + 1)).state = M.next (h k)

variable [DecidableEq τ]

/-- The history reads every cell correctly. -/
def Honest (h : ℕ → View Q τ) : Prop := ∀ t p, ReadsRight (fun k => M.access t (h k)) p ((M.initial x).tape t p) r

/-- The true history. -/
def history (k : ℕ) : View Q τ := (M.path x a k).view (M.pick a k (M.path x a k).state)

/-- As long as a history is the true one, it determines the heads and the tapes. -/
theorem tapes_of_history {h : ℕ → View Q τ} {k : ℕ} (same : ∀ j < k, h j = M.history x a j) (t : τ) :
    position (fun k => M.access t (h k)) k = (M.path x a k).head t ∧
      ∀ p, content (fun k => M.access t (h k)) p ((M.initial x).tape t p) k = (M.path x a k).tape t p := by
  induction k with
  | zero => exact ⟨rfl, fun _ => rfl⟩
  | succ k ih =>
    obtain ⟨head, tape⟩ := ih fun j hj => same j (by omega)
    simp only [position, content, head, tape, same k k.lt_succ_self]
    exact ⟨rfl, fun _ => rfl⟩

theorem accepting_iff_history : M.accepting (M.path x a r).state ↔ ∃ h, M.Obeys a r h ∧ M.Honest x r h := by
  constructor
  · refine fun accepts => ⟨M.history x a, ⟨⟨rfl, accepts⟩, fun _ _ => rfl, fun _ _ => rfl⟩, fun t p k _ on => ?_⟩
    obtain ⟨head, tape⟩ := M.tapes_of_history x a (k := k) (fun _ _ => rfl) t
    rw [tape, on, head]
    rfl
  · rintro ⟨h, ⟨⟨start, accepts⟩, picks, next⟩, honest⟩
    suffices ∀ k ≤ r, (h k).state = (M.path x a k).state ∧ ∀ j < k, h j = M.history x a j from (this r le_rfl).1 ▸ accepts
    intro k hk
    induction k with
    | zero => exact ⟨start, nofun⟩
    | succ k ih =>
      obtain ⟨state, earlier⟩ := ih (by omega)
      have read : (h k).read = fun t => (M.path x a k).tape t ((M.path x a k).head t) := funext fun t =>
        let ⟨head, tape⟩ := M.tapes_of_history x a earlier t
        (honest t _ k hk head.symm).trans (tape _)
      have now : h k = M.history x a k := by rw [history, Config.view, ← read, ← state, ← picks k hk]
      exact ⟨(next k hk).trans (congrArg M.next now), Nat.forall_lt_succ_right.2 ⟨earlier, now⟩⟩

/-- The table `d` follows the cell named by `bits` through the history on every tape, and through a sweep that tells what it
holds on the input tape at the start. The entries for the digit `i` at the time `k` are in the row `(r + 1) i + k`. -/
def Defends (h : ℕ → View Q τ) (bits : ℕ → Bool) (d : ℕ → Option τ → Digit) : Prop :=
  (∀ t, Follows (fun k => t.elim (sweep x k) (M.access · (h k))) bits L r fun i k => d ((r + 1) * i + k) t) ∧
    ∀ t, (d ((r + 1) * L) t).held = if t = some M.input then (d ((r + 1) * L + r) none).held else none

variable {x L r}

theorem honest_iff_defends (long : x.length ≤ r) (digits : r ≤ 2 ^ L) (h : ℕ → View Q τ) :
    M.Honest x r h ↔ ∀ bits, ∃ d, M.Defends x (L + 1) r h bits d := by
  constructor
  · intro honest bits
    obtain ⟨c, low, high, eq⟩ := exists_digits L bits
    have row (i) {k} (hk : k ≤ r) : ((r + 1) * i + k) / (r + 1) = i ∧ ((r + 1) * i + k) % (r + 1) = k :=
      (Nat.div_mod_unique r.succ_pos).2 ⟨Nat.add_comm .., Nat.lt_succ_of_le hk⟩
    refine ⟨fun j t => counter (fun k => t.elim (sweep x k) (M.access · (h k))) (-c)
      (t.bind ((M.initial x).tape · (-c))) (j / (r + 1)) (j % (r + 1)), fun t => ?_, fun t => ?_⟩
    · refine ReadsRight.follows (p := -c) (s := t.bind ((M.initial x).tape · (-c))) ?_ (by omega) (by simpa using eq)
        fun i k hk => by simp only [row i hk]
      cases t
      exacts [readsRight_sweep x _ r, honest _ _]
    · simp only [(row _ le_rfl).2, Nat.mul_mod_right, counter, content]
      cases t <;> simp [initial, content_sweep_of_le long]
  · intro defends t p k hk on
    have := natAbs_position_le (fun k => M.access t (h k)) k
    have near : p.natAbs + r ≤ 2 ^ (L + 1) := by omega
    obtain ⟨d, follows, start⟩ := defends (-p).testBit
    have looked : (d ((r + 1) * (L + 1) + r) none).held = content (sweep x) p (d ((r + 1) * (L + 1)) none).held r :=
      ((follows none).readsRight near).2
    have right : ReadsRight (fun k => M.access t (h k)) p (d ((r + 1) * (L + 1)) (some t)).held r :=
      ((follows (some t)).readsRight near).1
    rw [start (some t), looked, start none] at right
    simpa [initial, content_sweep_of_le long] using right k hk on

/-- **The referee.** A path accepts if and only if there is a history that can be defended against every challenge. -/
theorem accepting_iff_defends (long : x.length ≤ r) (digits : r ≤ 2 ^ L) :
    M.accepting (M.path x a r).state ↔ ∃ h, ∀ bits, ∃ d, M.Obeys a r h ∧ M.Defends x (L + 1) r h bits d := by
  simp only [accepting_iff_history, M.honest_iff_defends long digits, exists_and_left, forall_and, forall_const]

end PlainMachine

end SizeDepth.Reduction
