import Toolkit.Background
/-!
# Handing out the error-free samples

Some of the `m` samples are marked, and each marked one is to be replaced by an error-free sample that has not been used. A
running count of the marks finds it, in a number of steps that is linear in `m`.
-/
namespace Toolkit.CheapSampler
open Finset
variable {m J : ℕ}

/-- The number of marked samples among the first `k`. -/
def count (marked : Fin m → Bool) (k : ℕ) : ℕ := Nat.count (fun i => ∃ h : i < m, marked ⟨i, h⟩) k

/-- The first `J` marked samples are each sent to an error-free one, and every other sample stays where it is. -/
def slot (J : ℕ) (marked : Fin m → Bool) (i : Fin m) : Fin (m + J) :=
  if h : marked i ∧ count marked i < J then Fin.natAdd m ⟨_, h.2⟩ else Fin.castAdd J i

variable {marked : Fin m → Bool}

theorem count_lt {i : Fin m} (mark : marked i) {k : ℕ} (later : i < k) : count marked i < count marked k :=
  Nat.count_strict_mono ⟨i.2, mark⟩ later

theorem count_all : count marked m = #{i | marked i} := by
  rw [count, Nat.count_eq_card_filter_range, card_filter, sum_range]; simp

/-- No sample is used twice. -/
theorem slot_injective : Function.Injective (slot J marked) := fun i j same => by
  have values := congrArg Fin.val same
  unfold slot at values
  split_ifs at values with hi hj <;> simp only [Fin.val_natAdd, Fin.val_castAdd] at values
  · rcases lt_trichotomy i j with lt | eq | gt
    · have := count_lt hi.1 lt; omega
    · exact eq
    · have := count_lt hj.1 gt; omega
  all_goals omega

/-- If there are enough error-free samples, then the marked samples lose their errors and the others keep them. -/
theorem append_slot {R : Type} [Zero R] (enough : count marked m ≤ J) (e : Fin m → R) (i : Fin m) :
    Fin.append e 0 (slot J marked i) = if marked i then 0 else e i := by
  by_cases mark : marked i
  · rw [slot, dite_eq_left ⟨mark, (count_lt mark i.2).trans_le enough⟩, Fin.append_right, ite_eq_left mark]; rfl
  · rw [slot, dite_eq_right fun h => mark h.1, Fin.append_left, ite_eq_right mark]

/-! ## Steps -/

variable {B : Operations}

/-- If each state follows from the one before in `c` steps, then one pass lists them all. -/
theorem scan_steps {X C : Type} [Layout X] {c : ℕ} (N : ℕ) (state : ℕ → X → C) (first : Computes B (state 0) 1)
    (next : ∀ i, ∃ step : X × C → C, Computes B step c ∧ ∀ x, state (i + 1) x = step (x, state i x)) :
    Computes B (fun x (i : Fin (N + 1)) => state i x) (N * (c + 1) + 2) := by
  have stored (N : ℕ) : ∃ (S : Type) (_ : Layout S) (store : X → S), Computes B store (N * c + 1) ∧
      ∀ i ≤ N, ∃ read : S → C, Computes B read 0 ∧ ∀ x, read (store x) = state i x := by
    induction N with
    | zero => exact ⟨C, _, state 0, first.le (by omega), fun i h => ⟨id, Computes.id, by rw [Nat.le_zero.1 h]; simp⟩⟩
    | succ N ih =>
      obtain ⟨S, _, store, steps, reads⟩ := ih
      obtain ⟨last, free, isLast⟩ := reads N le_rfl
      obtain ⟨step, cheap, isNext⟩ := next N
      have extend := Computes.pair (Computes.id (X := X × S)).snd
        (Program.call₂ cheap Computes.id.fst (Program.call free Computes.id.snd))
      refine ⟨S × C, _, _, (Program.call₂ extend Computes.id steps).le (le_of_eq (by ring)), fun i h => ?_⟩
      rcases Nat.le_succ_iff.1 h with old | rfl
      · obtain ⟨read, free, reads⟩ := reads i old
        exact ⟨fun s => read s.1, Program.call free Computes.id.fst, reads⟩
      · exact ⟨Prod.snd, Computes.id.snd, fun x => by simp only [isLast, Nat.succ_eq_add_one, isNext]⟩
  obtain ⟨S, _, store, steps, reads⟩ := stored N
  choose read free reads using fun i : Fin (N + 1) => reads i (Nat.le_of_lt_succ i.2)
  exact Computes.congr ((Program.call (Computes.array (f := fun s i => read i s) free) steps).le (by cost))
    fun x => funext fun i => (reads i x).symm

/-- The counter is one cell, and is advanced by reading a table of successors. -/
theorem count_steps :
    Computes B (fun (marked : Fin m → Bool) (i : Fin (m + 1)) => (count marked i : ZMod (m + 1))) (8 * m + 3) := by
  have scan := scan_steps (B := B) (c := 6) m
    (fun i (x : (Fin m → Bool) × (ZMod (m + 1) → ZMod (m + 1))) => x.2^[count x.1 i] 0) (Computes.const (y := 0)) fun i => by
      by_cases h : i < m
      · refine ⟨_, Computes.iteCell (Computes.decideTrue (Computes.id.fst.fst.get (i := ⟨i, h⟩)))
          (Computes.id.fst.snd.lookupCell Computes.id.snd) Computes.id.snd, fun x => ?_⟩
        by_cases mark : x.1 ⟨i, h⟩ <;>
          simp [count, Nat.count_succ, h, mark, Function.iterate_succ_apply', -Function.iterate_succ]
      · exact ⟨_, Computes.id.snd.le (by omega), fun x => by simp [count, Nat.count_succ, h]⟩
  refine Computes.congr ((Program.call₂ scan Computes.id (Computes.const (y := (· + 1)))).le (by simp; omega))
    fun marked => funext fun i => by simp

theorem val_count {k : ℕ} (h : k ≤ m) : (count marked k : ZMod (m + 1)).val = count marked k :=
  ZMod.val_natCast_of_lt (Nat.lt_succ_of_le ((Nat.count_le _).trans h))

theorem enough_steps : Computes B (fun marked : Fin m → Bool => decide (count marked m ≤ J)) (9 * m + 6) :=
  have compare := Computes.tableCell (B := B) fun k : ZMod (m + 1) => decide (k.val ≤ J)
  Computes.congr ((Program.call compare (count_steps.get (i := .last m))).le (by simp; omega))
    fun _ => by simp only [Fin.val_last, val_count le_rfl]

/-- Two more tables say, for each value of the counter, whether an error-free sample is left, and which. -/
theorem slot_steps : Computes B (slot (m := m) J) (25 * m + 5) := by
  rcases Nat.eq_zero_or_pos m with rfl | pos
  · exact (Computes.array (c := 0) fun i : Fin 0 => i.elim0).le (by simp)
  let left (k : ZMod (m + 1)) := decide (k.val < J)
  let which (k : ZMod (m + 1)) : Fin (m + J) := if h : k.val < J then Fin.natAdd m ⟨_, h⟩ else ⟨0, by omega⟩
  have choose : Computes B (fun (p : ((Fin m → Bool) × (Fin (m + 1) → ZMod (m + 1))) ×
      (ZMod (m + 1) → Bool) × (ZMod (m + 1) → Fin (m + J))) (i : Fin m) =>
      if p.1.1 i = true ∧ p.2.1 (p.1.2 i.castSucc) = true then p.2.2 (p.1.2 i.castSucc) else Fin.castAdd J i) (15 * m) := by
    wire; cost
  refine Computes.congr ((Program.call₂ choose (Computes.id.pair count_steps) (Computes.const (y := (left, which)))).le
    (by simp; omega)) fun marked => funext fun i => ?_
  have value := val_count (marked := marked) i.2.le
  by_cases h : marked i = true ∧ count marked i < J <;> simp [slot, left, which, value, h]

end Toolkit.CheapSampler
