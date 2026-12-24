import TwoWayAutomata.Automata

/-!
# Savitch's recursion on short words (Section 6)

A stretch joins `u` to `v` if, for some lane `x`, its first half joins `u` to `x` and its second half joins `x` to `v`.
Unrolled, this is a Boolean formula with `h ^ O(log n)` leaves, each of which looks at one cell. A two-way automaton can
go and look at any cell, and when automata that always halt are combined by Boolean operations, their numbers of states
only add.
-/

namespace TwoWayAutomata

open BoolMatrix

variable {α K K' H : Type}

namespace TwoDFA

/-- From the state `p` on the cell `i` the automaton halts, and it says correctly whether `b` holds. -/
inductive Answers (M : TwoDFA α K) (w : List α) (b : Prop) : K → ℕ → Prop
  | accept {p i} : M.δ p (tape w i) = .accept → b → Answers M w b p i
  | reject {p i} : M.δ p (tape w i) = .reject → ¬ b → Answers M w b p i
  | go {p i r d} : M.δ p (tape w i) = .go r d → Answers M w b r (d.apply i) → Answers M w b p i

variable {M : TwoDFA α K} {w : List α} {b b' : Prop} {p : K} {i : ℕ}

theorem Answers.acceptsFrom_iff (h : M.Answers w b p i) : M.AcceptsFrom w p i ↔ b := by
  induction h with
  | accept step hb | reject step hb | go step _ hb => rw [TwoDFA.acceptsFrom_iff, step]; simpa using hb

/-- Running `M` as a subroutine of `M'`. -/
theorem Answers.subroutine (h : M.Answers w b p i) {M' : TwoDFA α K'} (f : K → K') (yes no : Transition K')
    (copy : ∀ p σ, M'.δ (f p) σ = (M.δ p σ).subst f yes no)
    (hyes : ∀ p i, M'.δ p (tape w i) = yes → b → M'.Answers w b' p i)
    (hno : ∀ p i, M'.δ p (tape w i) = no → ¬ b → M'.Answers w b' p i) : M'.Answers w b' (f p) i := by
  induction h with
  | accept step hb => exact hyes _ _ (by rw [copy, step]; rfl) hb
  | reject step hb => exact hno _ _ (by rw [copy, step]; rfl) hb
  | go step _ ih => exact .go (by rw [copy, step]; rfl) ih

end TwoDFA

/-- Some automaton with at most `s` states decides `P` and halts, on whichever cell it is started. -/
def Decided (s : ℕ) (P : List α → Prop) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (M : TwoDFA α K), Fintype.card K ≤ s ∧ ∀ w i, M.Answers w (P w) M.start i

namespace Decided

variable {s t : ℕ} {P Q : List α → Prop}

theorem mono (h : Decided s P) (le : s ≤ t) : Decided t P :=
  have ⟨K, _, M, card, answers⟩ := h; ⟨K, _, M, card.trans le, answers⟩

theorem congr (h : Decided s P) (iff : ∀ w, P w ↔ Q w) : Decided s Q := funext (fun w => propext (iff w)) ▸ h

protected theorem not (h : Decided s P) : Decided s fun w => ¬ P w := by
  obtain ⟨K, _, M, card, answers⟩ := h
  let M' : TwoDFA α K :=
    { start := M.start
      δ := fun p σ => (M.δ p σ).subst id .reject .accept
      not_left := fun p _ => Transition.subst_ne_go (M.not_left p) nofun nofun
      not_right := fun p _ => Transition.subst_ne_go (M.not_right p) nofun nofun }
  exact ⟨K, _, M', card, fun w i => (answers w i).subroutine (M' := M') id .reject .accept (fun _ _ => rfl)
    (fun _ _ step hP => .reject step (not_not_intro hP)) fun _ _ step hP => .accept step hP⟩

/-- Run the first automaton, and if it rejects, run the second. -/
protected theorem or (hP : Decided s P) (hQ : Decided t Q) : Decided (s + t) fun w => P w ∨ Q w := by
  obtain ⟨K, _, M, cardM, answersM⟩ := hP
  obtain ⟨L, _, N, cardN, answersN⟩ := hQ
  let M' : TwoDFA α (K ⊕ L) :=
    { start := .inl M.start
      δ := fun
        | .inl p, σ => (M.δ p σ).subst .inl .accept (.go (.inr N.start) .stay)
        | .inr p, σ => (N.δ p σ).subst .inr .accept .reject
      not_left := fun
        | .inl p, _ => Transition.subst_ne_go (M.not_left p) nofun nofun
        | .inr p, _ => Transition.subst_ne_go (N.not_left p) nofun nofun
      not_right := fun
        | .inl p, _ => Transition.subst_ne_go (M.not_right p) nofun nofun
        | .inr p, _ => Transition.subst_ne_go (N.not_right p) nofun nofun }
  refine ⟨K ⊕ L, inferInstance, M', by rw [Fintype.card_sum]; omega, fun w i => ?_⟩
  refine (answersM w i).subroutine (M' := M') .inl .accept _ (fun _ _ => rfl)
    (fun _ _ step hP => .accept step (.inl hP)) fun _ j step hP => .go step ?_
  exact (answersN w j).subroutine (M' := M') .inr .accept .reject (fun _ _ => rfl)
    (fun _ _ step hQ => .accept step (.inr hQ)) fun _ _ step hQ => .reject step (not_or.2 ⟨hP, hQ⟩)

protected theorem and (hP : Decided s P) (hQ : Decided t Q) : Decided (s + t) fun w => P w ∧ Q w :=
  (hP.not.or hQ.not).not.congr (by simp)

protected theorem any [Fintype H] [Nonempty H] {P : H → List α → Prop} (h : ∀ x, Decided s (P x)) :
    Decided (Fintype.card H * s) fun w => ∃ x, P x w := by
  have (T : Finset H) (hT : T.Nonempty) : Decided (T.card * s) fun w => ∃ x ∈ T, P x w := by
    induction hT using Finset.Nonempty.cons_induction with
    | singleton x => simpa using h x
    | cons x T _ _ ih =>
      rw [Finset.card_cons, Nat.succ_mul, add_comm]
      exact ((h x).or ih).congr (by simp)
  exact (this _ Finset.univ_nonempty).congr (by simp)

/-- To look at the cell `j`, go left to the end marker in the state `none`, and then count `j` steps to the right. -/
theorem cell (test : TapeSymbol α → Prop) (j : ℕ) : Decided (j + 2) fun w => test (tape w j) := by
  classical
  let M : TwoDFA α (Option (Fin (j + 1))) :=
    { start := none
      δ := fun
        | none, σ => if σ = .leftEnd then .go (some (.last j)) .stay else .go none .left
        | some k, σ =>
          if k.1 = 0 ∨ σ = .rightEnd then (if test σ then .accept else .reject) else .go (some ⟨k - 1, by omega⟩) .right
      not_left := by rintro (_ | k) r <;> dsimp only <;> split_ifs <;> simp_all
      not_right := by rintro (_ | k) r <;> dsimp only <;> split_ifs <;> simp_all }
  refine ⟨_, inferInstance, M, by simp, fun w i => ?_⟩
  have walk (k : ℕ) (hk : k < j + 1) (i : ℕ) (hi : i + k = j) : M.Answers w (test (tape w j)) (some ⟨k, hk⟩) i := by
    induction k using Nat.strong_induction_on generalizing i with | _ k ih
    by_cases arrived : k = 0 ∨ tape w i = .rightEnd
    · have same : tape w j = tape w i := by
        obtain rfl | last := arrived
        · exact hi ▸ rfl
        · rw [last, tape_eq_rightEnd]; rw [tape_eq_rightEnd] at last; omega
      rw [same]
      by_cases h : test (tape w i)
      exacts [.accept ((ite_eq_left arrived).trans (ite_eq_left h)) h, .reject ((ite_eq_left arrived).trans (ite_eq_right h)) h]
    · have : k ≠ 0 := fun h => arrived (.inl h)
      exact .go (ite_eq_right arrived) (ih (k - 1) (by omega) (by omega) (i + 1) (by omega))
  induction i with
  | zero => exact .go (ite_eq_left rfl) (walk j _ 0 (zero_add j))
  | succ i ih => exact .go (ite_eq_right (mt tape_eq_leftEnd.1 i.succ_ne_zero)) ih

end Decided

variable (layer : α → BoolMatrix H)

/-- The product of the `m` letters that follow the first `i`, or of as many of them as there are. -/
def stretch (w : List α) (i m : ℕ) : BoolMatrix H := (((w.drop i).take m).map layer).prod

theorem stretch_add (w : List α) (i m m' : ℕ) :
    stretch layer w i (m + m') = stretch layer w i m * stretch layer w (i + m) m' := by
  simp only [stretch, List.take_add, List.map_append, List.prod_append, List.drop_drop]

variable [Fintype H] [Nonempty H]

/-- **Savitch's recursion.** Doubling the length of the stretch multiplies the number of states by `2 h`. -/
theorem decided_stretch {n : ℕ} (k i : ℕ) (hi : i + 2 ^ k ≤ n) (u v : H) :
    Decided ((2 * Fintype.card H) ^ k * (n + 2)) fun w => (u, v) ∈ stretch layer w i (2 ^ k) := by
  induction k generalizing i u v with
  | zero =>
    refine ((Decided.cell (fun | .letter a => (u, v) ∈ layer a | _ => u = v) (i + 1)).mono
      (by simp at hi ⊢; omega)).congr fun w => ?_
    obtain h | h := lt_or_ge i w.length
    · rw [tape_of_lt h, stretch, List.drop_eq_getElem_cons h]
      exact show _ ↔ (u, v) ∈ layer w[i] * 1 by rw [mul_one]
    · rw [tape_of_ge h, stretch, List.drop_eq_nil_of_le h]; rfl
  | succ k ih =>
    rw [pow_succ 2, mul_two] at hi ⊢
    have halves (x : H) := (ih i (le_trans (by simp) hi) u x).and (ih (i + 2 ^ k) (by omega) x v)
    exact ((Decided.any halves).mono (le_of_eq (by ring))).congr fun w => by rw [stretch_add, mem_mul]

/-- On words of length at most `2 ^ k`, liveness is decided with `h ^ (3 k + 3)` states. -/
theorem exists_automaton_for_short_words (hH : 2 ≤ Fintype.card H) {k : ℕ} (hk : 1 ≤ k) :
    ∃ s ≤ Fintype.card H ^ (3 * k + 3), ∃ M : TwoDFA α (Fin s),
      ∀ w, w.length ≤ 2 ^ k → (w ∈ M.accepts ↔ (w.map layer).prod ≠ ∅) := by
  obtain ⟨K, _, M, card, answers⟩ :=
    Decided.any fun u => Decided.any fun v => decided_stretch layer k 0 (zero_add _).le u v
  obtain ⟨M', same⟩ := M.exists_numbered rfl
  refine ⟨_, card.trans ?_, M', fun w short => ?_⟩
  · generalize Fintype.card H = h at hH ⊢
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right two_pos hk
    have cells : 2 ^ k + 2 ≤ h ^ (k + 1) := le_trans (by omega) (Nat.pow_le_pow_left hH (k + 1))
    calc h * (h * ((2 * h) ^ k * (2 ^ k + 2))) ≤ h * (h * ((h * h) ^ k * h ^ (k + 1))) := by gcongr
      _ = h ^ (3 * k + 3) := by ring
  · rw [same, ne_empty_iff]
    exact (answers w 0).acceptsFrom_iff.trans (by simp only [stretch, List.drop_zero, List.take_of_length_le short])

end TwoWayAutomata
