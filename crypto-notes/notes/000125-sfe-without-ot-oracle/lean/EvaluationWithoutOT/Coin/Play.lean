import EvaluationWithoutOT.Definitions.Tasks
import EvaluationWithoutOT.Background.Algorithms

/-! # An execution against a cheater, round by round -/

namespace EvaluationWithoutOT.Coin

variable (len : ℕ) (p : Party) (H : List BitString → BitString) (C : Strategy)

/-- The next message, if there is one, when the honest party `p` plays `H` and the cheater plays `C`. -/
def nextMessage (t : List BitString) : Option BitString :=
  (if decide (t.length % 2 = 1) = p then some (H t) else C t).map (List.take len)

/-- The messages of the first `n` rounds. -/
def play : ℕ → List BitString
  | 0 => []
  | n + 1 => play n ++ (nextMessage len p H C (play n)).toList

theorem outputAgainst_eq (P : Protocol Bool) (r : BitString) :
    P.outputAgainst p C r = P.output p ⟨[], r, play P.length p (fun t => P.say p ⟨[], r, t⟩) C P.rounds⟩ := by
  have rounds (n : ℕ) : (if p = alice then P.extend (P.honest p [] r) C else P.extend C (P.honest p [] r))^[n] [] =
      play P.length p (fun t => P.say p ⟨[], r, t⟩) C n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, play]
      generalize play _ _ _ _ n = t
      cases p <;> rcases Nat.mod_two_eq_zero_or_one t.length with h | h <;> cases e : C t <;>
        simp [Protocol.extend, Protocol.honest, nextMessage, h, e]
  rw [← rounds]
  cases p <;> rfl

theorem length_play (n : ℕ) : (play len p H C n).length ≤ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [play, List.length_append]; exact Nat.add_le_add ih Option.length_toList_le

theorem play_short (n : ℕ) : ∀ m ∈ play len p H C n, m.length ≤ len := by
  induction n with
  | zero => simp [play]
  | succ n ih =>
    refine List.forall_mem_append.2 ⟨ih, fun m hm => ?_⟩
    obtain ⟨m, -, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 hm)
    exact List.length_take_le ..

/-- The first `n` messages are those of the first `n` rounds, since a cheater who has quit does not come back. -/
theorem take_play {n n' : ℕ} (le : n ≤ n') : (play len p H C n').take n = play len p H C n := by
  have quit (n : ℕ) (lt : (play len p H C n).length < n) : nextMessage len p H C (play len p H C n) = none := by
    induction n with
    | zero => omega
    | succ n ih =>
      rw [play] at lt ⊢
      cases e : nextMessage len p H C (play len p H C n) with
      | none => simpa using e
      | some m => simp [ih (by simpa [e] using lt)] at e
  induction n', le using Nat.le_induction with
  | base => exact List.take_of_length_le (length_play ..)
  | succ n' le ih =>
    by_cases lt : (play len p H C n').length < n'
    · simpa [play, quit n' lt] using ih
    · rw [play, List.take_append_of_le_length (by omega), ih]

variable {len p H C}

/-- The strategies matter only on the transcripts that can arise. -/
theorem play_congr {H' : List BitString → BitString} {C' : Strategy} {n : ℕ}
    (h : ∀ t : List BitString, t.length < n → (∀ m ∈ t, m.length ≤ len) → H t = H' t ∧ C t = C' t) :
    play len p H C n = play len p H' C' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [play, nextMessage, ← ih fun t lt => h t (by omega),
      h _ (Nat.lt_succ_of_le (length_play len p H C n)) (play_short len p H C n)]

/-- If each message takes `q` queries, then `n` rounds take `n q`. -/
theorem queryable_play {Q R : Type} {ok : Set Q} {q : ℕ} {H : (Q → R) → List BitString → BitString}
    {C : (Q → R) → Strategy} (hH : ∀ t, Queryable ok q (H · t)) (hC : ∀ t, Queryable ok q (C · t)) (n : ℕ) :
    Queryable ok (n * q) fun o => play len p (H o) (C o) n := by
  induction n with
  | zero => exact .const _
  | succ n ih =>
    refine (ih.bind (n := q) (g := fun t o => t ++ (nextMessage len p (H o) (C o) t).toList) fun t => ?_).of_le
      (Nat.succ_mul ..).ge
    unfold nextMessage
    split_ifs
    · exact (hH t).map fun m => t ++ [m.take len]
    · exact (hC t).map fun m => t ++ (m.map (List.take len)).toList

end EvaluationWithoutOT.Coin
