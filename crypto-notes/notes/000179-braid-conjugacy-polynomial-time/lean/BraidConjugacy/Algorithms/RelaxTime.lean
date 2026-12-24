import BraidConjugacy.Algorithms.Relax
import BraidConjugacy.Algorithms.Clock
import BraidConjugacy.Counting.Lassos
import BraidConjugacy.Braids.Time

/-!
# Relaxation takes polynomial time

A simple loop has polynomially many simple lassos, so polynomially many moves are enough.
-/

noncomputable section

namespace BraidConjugacy

open FreeGroup Complexity

variable {lo hi m n H H' : ℕ} {read : Word → Word} {s x : F}

/-- A bound on the number of simple lassos of a loop of size `H` among `n` pegs. -/
def moveBound (n H : ℕ) : ℕ := (n + H + 2) ^ 40

/-- A bound on the length of the braid that relaxation finds for such a loop. -/
def relaxBound (n H : ℕ) : ℕ := (moveBound n H + n) * n

@[polytime] theorem polyTime_moveBound : PolyTime fun p : ℕ × ℕ => moveBound p.1 p.2 := by polytime

@[polytime] theorem polyTime_relaxBound : PolyTime fun p : ℕ × ℕ => relaxBound p.1 p.2 := by polytime

theorem relaxBound_mono (h : m ≤ n) (h' : H ≤ H') : relaxBound m H ≤ relaxBound n H' :=
  Nat.mul_le_mul (Nat.add_le_add (Nat.pow_le_pow_left (by omega) _) h) h

open Classical in
theorem simpleLassos_eq (c : F) (w : Word) : simpleLassos c w =
    (List.range w.length).countP fun t => Simple (c * (mk (w.take (t + 1)) * (mk (w.take t))⁻¹) * c⁻¹) := by
  induction w generalizing c with
  | nil => rfl
  | cons l w ih =>
    have cons (u : Word) : (mk (l :: u) : F) = mk [l] * mk u := rfl
    rw [simpleLassos, ih, List.length_cons, List.range_succ_eq_map, List.countP_cons, List.countP_map, Nat.add_comm]
    congr 1
    · congr 1
      funext t
      simp only [Function.comp, List.take_succ_cons, cons (w.take _), mul_assoc, mul_inv_rev]
    · simp only [List.take_succ_cons, List.take_zero, ← one_eq_mk, inv_one, mul_one, decide_eq_true_eq]

theorem IsLoop.simpleLassos_le (h : IsLoop n x) (small : Small H x) : simpleLassos 1 x.toWord ≤ moveBound n H := by
  classical
  rw [simpleLassos_eq, List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  exact card_simple_lassos_le h small fun t ht => by simpa [lassoAt, FreeGroup.norm] using ht

/-- The code `c` writes `s` as a standard loop moved by a short braid on the strands `lo, …, hi - 1`. -/
structure Straightens (n lo hi : ℕ) (c : LoopCode) (s : F) : Prop where
  loop_eq : loop c = s
  onStrands : OnStrands lo hi c.1
  isStandard : IsStandard lo hi c.2
  length_le : ∀ H, Small H s → c.1.length ≤ relaxBound n H

/-- **Relaxation finds a short code.** Its length depends on the size of the loop, and not on the estimate `H`. -/
theorem straightens_relax (reads : Reads lo hi m read s) (hm : hi < m) (hn : hi ≤ n) (simple : Simple s)
    (mem : s ∈ Fr lo hi) (ne : s ≠ 1) (small : Small H s) :
    Straightens n lo hi (relax lo hi (moveBound n H) read) s := by
  have isLoop : IsLoop n s := ⟨Fr_mono (Nat.zero_le _) hn mem, ne, simple⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := relax_spec reads hm simple mem ne (isLoop.simpleLassos_le small)
  exact ⟨h₁, h₂, h₃, fun H small => h₄.trans (Nat.mul_le_mul (Nat.add_le_add (isLoop.simpleLassos_le small) hn) hn)⟩

/-! ## The running time -/

theorem codeLength_pair {α β : Type} [Coded α] [Coded β] (p : α × β) :
    codeLength p = codeLength p.1 + codeLength p.2 + 1 := by
  simp only [codeLength_eq]
  rfl

theorem codeLength_word_le {w : Word} (h : ∀ l ∈ w, l.1 ≤ n) (len : w.length ≤ m) :
    codeLength w ≤ m * (2 * n + 6) + 1 := by
  rw [codeLength_eq]
  refine (size_enc_list_le (k := 2 * n + 5) fun l hl => ?_).trans (Nat.succ_le_succ (Nat.mul_le_mul_right _ len))
  have sign : codeLength l.2 ≤ 3 := by cases l.2 <;> decide
  have := h l hl
  rw [← codeLength_eq, codeLength_pair, codeLength_eq, size_enc_nat]
  omega

theorem iterate_relaxStep_short (lo hi t : ℕ) (read : Word → Word) :
    (∀ l ∈ (relaxStep lo hi read)^[t] [], l.1 ≤ hi) ∧ ((relaxStep lo hi read)^[t] []).length ≤ t * hi := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', Nat.succ_mul]
    generalize (relaxStep lo hi read)^[t] [] = γ at ih
    simp only [relaxStep]
    generalize (read γ).headD (0, true) = a
    split
    next h =>
      refine ⟨fun l hl => (List.mem_append.1 hl).elim (ih.1 l) fun hl => ?_,
        List.length_append ▸ Nat.add_le_add ih.2 (length_move_le h.1)⟩
      have := h.1
      obtain ⟨j, _ | _⟩ := a
      · obtain ⟨l, mem, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hl)
        have := mem_aroundWord.1 mem
        omega
      · have := mem_aroundWord.1 hl
        omega
    next => exact ⟨ih.1, by omega⟩

/-- Relaxation takes polynomial time if reading does. -/
theorem polyTime_relax {α : Type} [Coded α] {lo hi t : α → ℕ} {read : α → Word → Word} (hlo : PolyTime lo)
    (hhi : PolyTime hi) (ht : PolyTime t) (hread : PolyTime fun p : α × Word => read p.1 p.2) :
    PolyTime fun a => relax (lo a) (hi a) (t a) (read a) := by
  obtain ⟨moves, fast, eq⟩ := polyTimeOn_iterate (P := fun _ => True)
    (step := fun a => relaxStep (lo a) (hi a) (read a)) (start := fun _ => [])
    (bound := fun a => t a * hi a * (2 * hi a + 6) + 1) (by polytime) ht (by polytime) (by polytime)
    fun a _ i le => let ⟨h, len⟩ := iterate_relaxStep_short (lo a) (hi a) i (read a)
      codeLength_word_le h (len.trans (Nat.mul_le_mul_right _ le))
  simp only [relax, ← eq _ trivial]
  polytime

end BraidConjugacy
