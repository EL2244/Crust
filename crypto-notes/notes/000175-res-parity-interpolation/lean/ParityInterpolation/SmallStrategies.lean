import ParityInterpolation.Statements
import ParityInterpolation.Time.Levels
import ParityInterpolation.Time.Oracles

/-!
# Theorem 1.2

`Games/Exploring.lean` defines the algorithm and proves it correct, and `Time/Levels.lean` bounds the time of a phase. Here they
are put together.
-/

noncomputable section

namespace ParityInterpolation

open Complexity

/-- The number `d` of levels, for strategies of size `s`. -/
def levels (s : ℕ) : ℕ := s.log2 + 2

theorem le_two_pow_levels (s : ℕ) : s ≤ 2 ^ levels s := Nat.lt_log2_self.le.trans (Nat.pow_le_pow_right two_pos (Nat.le_succ _))

theorem pbound_levels {α : Type} {e : α → Tree} {s : α → ℕ} (h : PBound e fun a => 2 ^ (s a).log2 ^ 8) :
    PBound e fun a => 2 ^ levels (s a) ^ 8 := by
  refine PBound.two_pow_of_le_mul (n := fun a => (s a).log2 ^ 8 + 1) (h.mul (.const 2)) (3 ^ 8) fun a => ?_
  unfold levels
  obtain zero | pos := Nat.eq_zero_or_pos (s a).log2
  · rw [zero]; decide
  · exact (Nat.pow_le_pow_left (show _ ≤ 3 * (s a).log2 by omega) 8).trans
      ((mul_pow ..).trans_le (Nat.mul_le_mul_left _ (Nat.le_succ _)))

variable {V : Type} [Coded V] [DecidableEq V]

section

variable {α : Type} {e : α → Tree} {d : α → ℕ} {root : α → V} {known : α → List (V × Node V)}

omit [DecidableEq V] in
@[ptime] theorem ptime_player {x : α → Node V} (h : PTime e x) : PTime e fun a => (x a).player := PTree.fst h

omit [DecidableEq V] in
@[ptime] theorem ptime_children {x : α → Node V} (h : PTime e x) : PTime e fun a => (x a).children := PTree.snd h

/-- A phase takes time polynomial in `2 ^ d⁸` and in the length of what is known. -/
theorem ptime_phase (hd : PTime e d) (two : ∀ a, 2 ≤ d a) (time : PBound e fun a => 2 ^ d a ^ 8) (hroot : PTime e root)
    (hknown : PTime e known) : PTime e fun a => phase (d a) (root a) (known a) := by
  have := (affordable_of_bound hd two time).questions
  exact ptime_level hd two time (by polytime) (by polytime) (by polytime) (fun a => numbers_le (two a)) fun a _ =>
    ⟨1, Nat.mul_pos (Nat.two_pow_pos _) (by unfold batch; positivity), by simp [exploredInstance]⟩

end

/-- What the machine prints: its next question or, when all have been asked, the player whom it names. -/
def reply (input : (Binary ℕ × V) × List (V × Node V)) : V ⊕ Bool :=
  if input.2.length < questions (levels input.1.1.val) then .inl (nextQuestion (levels input.1.1.val) input.1.2 input.2)
  else .inr (named (levels input.1.1.val) input.1.2 input.2)

theorem reply_polyTimeIn : PolyTimeIn (fun input => 2 ^ input.1.1.val.log2 ^ 8) (reply (V := V)) := by
  refine (polyTimeIn_pow_iff (.const 2) (by polytime)).2 ?_
  let T (input : (Binary ℕ × V) × List (V × Node V)) := 2 ^ input.1.1.val.log2 ^ 8
  have time := pbound_levels (PTime.paddedBy_bound T).pbound
  have self := PTime.paddedBy_self (T := T)
  change PTime (paddedBy T) reply
  generalize paddedBy T = e at time self ⊢
  have hd : PTime e fun input => levels input.1.1.val := by polytime
  have h := affordable_of_bound hd (fun _ => Nat.le_add_left ..) time
  have phase : PTime (ext e fun _ => List (V × Node V)) fun p => phase (levels p.1.1.1.val) p.1.1.2 p.2 :=
    ptime_phase hd.weaken (fun _ => Nat.le_add_left ..) (time.pull Sigma.fst ptree_ext) self.fst.snd.weaken .var
  have := h.questions
  have := h.batch
  have := h.size
  polytime

/-- The input of each run is short if the names are. -/
theorem codeLength_run_le {G : Game V} {ℓ : ℕ} (names : ∀ p ∈ G.positions, codeLength p ≤ ℓ) (s : Binary ℕ) (d n : ℕ) :
    codeLength ((s, G.root), G.dialogue d n) ≤ codeLength s + ℓ + n * (3 * ℓ + 9) + 3 := by
  simp only [codeLength_eq] at names ⊢
  have known := size_enc_list_le (l := G.dialogue d n) (k := 3 * ℓ + 8) fun (p, a) hx => by
    obtain ⟨position, rfl⟩ : p ∈ G.positions ∧ G.node p = a := G.truthful_dialogue _ hx
    have children := size_enc_list_le fun q hq => names q (G.children_mem p position q hq)
    have : (G.node p).children.length * (ℓ + 1) ≤ 2 * (ℓ + 1) := Nat.mul_le_mul_right _ (G.node p).length_children_le
    have : (enc (G.node p).player).size ≤ 3 := by cases (G.node p).player <;> decide
    have := names p position
    change (enc p).size + ((enc (G.node p).player).size + (enc (G.node p).children).size + 1) + 1 ≤ _
    omega
  have := names _ G.root_mem
  rw [G.length_dialogue] at known
  change (enc s).size + (enc G.root).size + 1 + (enc (G.dialogue d n)).size + 1 ≤ _
  linarith

/-- **Theorem 1.2.** -/
theorem small_strategies : SmallStrategies := by
  intro V _
  classical
  obtain ⟨M, k, computes⟩ := reply_polyTimeIn (V := V)
  -- The time of one run, and of all the runs.
  let run (s ℓ : ℕ) := (codeLength (Binary.mk s) + ℓ + questions (levels s) * (3 * ℓ + 9) + 3 + 2 ^ s.log2 ^ 8 + 1) ^ k
  obtain ⟨c, total⟩ : ∃ c, ∀ a : ℕ × ℕ, (questions (levels a.1) + 1) * run a.1 a.2 ≤ quasipoly c a.1 a.2 := by
    let e (a : ℕ × ℕ) := enc (a.1, a.2, 2 ^ a.1.log2 ^ 8)
    have hs : PTime e fun a => a.1 := PTree.self.fst
    have hℓ : PTime e fun a => a.2 := PTree.self.snd.fst
    have bound : PTime e fun a => 2 ^ a.1.log2 ^ 8 := PTree.self.snd.snd
    have := (affordable_of_bound (d := fun a : ℕ × ℕ => levels a.1) (hs.log2.addNat (.const 2)) (fun _ => Nat.le_add_left ..)
      (pbound_levels bound.pbound)).questions
    exact exists_quasipoly (PTime.pbound (e := e) (by polytime))
  refine ⟨M, c, fun s ℓ G names => ⟨named (levels s) G.root (G.dialogue (levels s) (questions (levels s))), ?_,
    fun ⟨S, wins, small⟩ => G.named_ne (Nat.le_add_left ..) wins (small.trans (le_two_pow_levels s)) rfl⟩⟩
  have runs (n : ℕ) (hn : n ≤ questions (levels s)) :=
    (computes ((.mk s, G.root), G.dialogue (levels s) n)).mono (t' := run s ℓ) <|
    Nat.pow_le_pow_left (by
      have := codeLength_run_le names (.mk s) (levels s) n
      have := Nat.mul_le_mul_right (3 * ℓ + 9) hn
      dsimp only
      omega) k
  suffices ∀ left n, n + left = questions (levels s) → OutputsWith M G.oracle (Binary.mk s, G.root)
      (named (levels s) G.root (G.dialogue (levels s) (questions (levels s))))
        (G.dialogue (levels s) n) ((left + 1) * run s ℓ) from
    (this _ 0 (zero_add _)).mono (total (s, ℓ))
  intro left
  induction left with
  | zero =>
    intro n hn
    rw [(add_zero n).symm.trans hn]
    exact .stop (by simpa [reply] using runs _ le_rfl)
  | succ left ih =>
    intro n hn
    rw [Nat.succ_mul, add_comm]
    exact .ask (by simpa [reply, show n < questions (levels s) by omega] using runs n (by omega))
      (ite_eq_left G.truthful_dialogue.nextQuestion_mem) (ih (n + 1) (by omega))

end ParityInterpolation
