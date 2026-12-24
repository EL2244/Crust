import BraidConjugacy.Algorithms.RelaxTime
import BraidConjugacy.Counting.Compare

/-!
# A short code for every simple loop

Relaxing a whole loop gives a code whose length depends only on the loop. Algorithms that build loops in many rounds use
it to keep their codes short. It also lets us compare two long loops, by making one of them round.
-/

noncomputable section

namespace BraidConjugacy

open FreeGroup Complexity

variable {n H : ℕ} {c d : LoopCode} {x : F}

/-- A bound on the size of the loop that can be read off its code. -/
def LoopCode.size (c : LoopCode) : ℕ := c.2.length + 3 * c.1.length

/-- The image of a coded loop under a braid word. -/
def LoopCode.moved (w : Word) (c : LoopCode) : LoopCode := (w ++ c.1, c.2)

@[simp] theorem loop_moved (w : Word) (c : LoopCode) : loop (c.moved w) = braid w • loop c := by
  simp [loop, LoopCode.moved, mul_smul]

/-- Another code for the same simple loop: a braid on `n` strands, applied to a standard loop. -/
def normalise (n : ℕ) (c : LoopCode) : LoopCode :=
  relax 0 n (moveBound n c.size) fun γ => initial (c.moved (invRev γ)) (n + 1)

@[polytime] theorem polyTime_normalise : PolyTime fun p : ℕ × LoopCode => normalise p.1 p.2 :=
  polyTime_relax (by polytime) (by polytime) (by polytime) (by polytime)

/-- **Every simple loop has a short code, and we can find it** from any other code. -/
theorem straightens_normalise (h : IsLoop n (loop c)) : Straightens n 0 n (normalise n c) (loop c) :=
  straightens_relax (fun γ _ => by rw [initial_eq (by simpa using h.simple), loop_moved, braid_invRev])
    n.lt_succ_self le_rfl h.simple h.mem h.ne_one (small_loop c)

theorem loop_normalise (h : IsLoop n (loop c)) : loop (normalise n c) = loop c := (straightens_normalise h).loop_eq

theorem onStrands_normalise (h : IsLoop n (loop c)) : OnStrands 0 n (normalise n c).1 :=
  (straightens_normalise h).onStrands

theorem isStandard_normalise (h : IsLoop n (loop c)) : IsStandard 0 n (normalise n c).2 :=
  (straightens_normalise h).isStandard

theorem IsLoop.exists_straightens (h : IsLoop n x) : ∃ c, Straightens n 0 n c x := by
  have eq : loop ([], x.toWord) = x := by simp [loop, mk_toWord]
  exact ⟨normalise n ([], x.toWord), by simpa only [eq] using straightens_normalise (c := ([], x.toWord)) (eq.symm ▸ h)⟩

/-- A bound on the length in bits of a normalised code. -/
def codeBound (n H : ℕ) : ℕ := (relaxBound n H + n) * (2 * n + 6) + 3

theorem codeLength_normalise_le (h : IsLoop n (loop c)) (small : Small H (loop c)) :
    codeLength (normalise n c) ≤ codeBound n H := by
  obtain ⟨-, on, ⟨k, -, hk, standard⟩, len⟩ := straightens_normalise h
  have h₁ := codeLength_word_le (n := n) (fun l hl => by have := on l hl; omega) (len H small)
  have h₂ : codeLength (normalise n c).2 ≤ n * (2 * n + 6) + 1 := by
    have letters : ∀ l ∈ aroundWord 0 k, l.1 ≤ n := fun l hl => by have := mem_aroundWord.1 hl; omega
    rcases standard with eq | eq <;> rw [eq]
    · exact codeLength_word_le letters (by simpa)
    · refine codeLength_word_le (fun l hl => ?_) (by simpa)
      obtain ⟨l, mem, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hl)
      exact letters l mem
  rw [codeLength_pair, codeBound, Nat.add_mul]
  omega

theorem codeLength_normalise : ∃ e, ∀ (n H : ℕ) (c : LoopCode), IsLoop n (loop c) → Small H (loop c) →
    codeLength (normalise n c) ≤ poly e (n + H) := by
  have : PolyTime fun k : ℕ => codeBound k k := by polytime
  obtain ⟨e, -, le⟩ := this.ptime.pbound.exists_le_poly (t := id) 0
  refine ⟨e, fun n H c h small => ((codeLength_normalise_le h small).trans ?_).trans (le (n + H))⟩
  exact Nat.add_le_add_right
    (Nat.mul_le_mul (Nat.add_le_add (relaxBound_mono (by omega) (by omega)) (by omega)) (by omega)) _

/-! ## Comparing two long loops -/

/-- Whether the simple loop `c` leaves the base point before the simple loop `d`. -/
def loopLT (n : ℕ) (c d : LoopCode) : Bool := loopBefore (c.moved (invRev (normalise n d).1)) (normalise n d).2

@[polytime] theorem polyTime_loopLT : PolyTime fun p : ℕ × LoopCode × LoopCode => loopLT p.1 p.2.1 p.2.2 := by polytime

theorem loopLT_iff (hc : IsLoop n (loop c)) (hd : IsLoop n (loop d)) : loopLT n c d ↔ loop c < loop d := by
  rw [loopLT, loopBefore_iff (by simpa using hc.simple), ← (braid (normalise n d).1).smul_lt_smul, loop_moved,
    braid_invRev, smul_inv_smul, ← loop, loop_normalise hd]

/-- Whether two codes stand for the same simple loop. -/
def loopEq (n : ℕ) (c d : LoopCode) : Bool := !loopLT n c d && !loopLT n d c

@[polytime] theorem polyTime_loopEq : PolyTime fun p : ℕ × LoopCode × LoopCode => loopEq p.1 p.2.1 p.2.2 := by polytime

theorem loopEq_iff (hc : IsLoop n (loop c)) (hd : IsLoop n (loop d)) : loopEq n c d ↔ loop c = loop d := by
  simp only [loopEq, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, loopLT_iff hc hd,
    loopLT_iff hd hc, not_lt]
  exact ge_antisymm_iff.symm

end BraidConjugacy
