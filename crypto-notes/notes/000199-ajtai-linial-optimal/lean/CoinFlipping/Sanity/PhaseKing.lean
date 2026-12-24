import CoinFlipping.Rounds.Game

/-!
# Byzantine agreement is possible with more rounds

The lower bound of Theorem 11.1 is about the number of rounds, and is not an accident of the model. In the same model,
the phase king protocol of Berman and Garay always reaches agreement against fewer than `n / 4` corrupted players.

A phase has two rounds, in each of which every player sends its opinion to all. In the first it adopts the majority
opinion. In the second it adopts the opinion of that phase's king, unless the majority was overwhelming.
-/

noncomputable section

namespace CoinFlipping.PhaseKing

open Finset

variable {n : ℕ} {Q : Finset (Fin n)} {input : Fin n → Bool} {σ : Strategy Q (Fin n → Bool)}

/-- The number of votes for `b`. -/
def votes (m : Fin n → Bool) (b : Bool) : ℕ := #{j | m j = b}

def majority (m : Fin n → Bool) : Bool := n < 2 * votes m true

/-- A player's opinion, and whether it was backed by more than three quarters of the votes. -/
structure State where
  opinion : Bool
  sure : Bool

/-- The state after the messages `m` are received in round `k`. -/
def step (k : ℕ) (s : State) (m : Fin n → Bool) : State :=
  if k % 2 = 0 then ⟨majority m, 3 * n < 4 * votes m (majority m)⟩
  else if h : k / 2 < n then (if s.sure then s else ⟨m ⟨k / 2, h⟩, false⟩) else s

def state (h : History n Bool) : State := h.received.zipIdx.foldl (fun s m => step m.2 s m.1) ⟨h.input, false⟩

def protocol (n : ℕ) : AgreementProtocol n Bool where
  send _ h := PMF.pure fun _ => (state h).opinion
  decide _ h := PMF.pure (some (state h).opinion)

theorem majority_eq {m : Fin n → Bool} {b : Bool} (h : n < 2 * votes m b) : majority m = b := by
  have : votes m true + votes m false = n := by
    simpa [votes] using card_filter_add_card_filter_not (s := univ) (m · = true)
  cases b <;> simp [majority] <;> omega

theorem votes_le {m m' : Fin n → Bool} (h : ∀ j ∉ Q, m j = m' j) (b : Bool) : votes m b ≤ votes m' b + #Q :=
  (card_le_card fun j => by by_cases hj : j ∈ Q <;> simp [hj, h j]).trans (card_union_le _ _)

variable (input σ) in
/-- The players can be in the states `s` after `k` rounds. -/
def Reachable (k : ℕ) (s : Fin n → State) : Prop :=
  ∃ t ∈ (run (fun t i => (protocol n).send i (history input t i)) σ k).support, s = fun i => state (history input t i)

theorem Reachable.previous {k : ℕ} {s' : Fin n → State} (h : Reachable input σ (k + 1) s') :
    ∃ (s : Fin n → State) (m : Fin n → Fin n → Bool), Reachable input σ k s ∧ (∀ i, ∀ j ∉ Q, m i j = (s j).opinion) ∧
      ∀ i, s' i = step k (s i) (m i) := by
  obtain ⟨t', h, rfl⟩ := h
  obtain ⟨t, ht, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  refine ⟨_, fun i j => σ.round t x j i, ⟨t, ht, rfl⟩, fun i j hj => ?_, fun i => ?_⟩
  · simp only [Strategy.round, dite_eq_right hj, (PMF.mem_support_pure_iff ..).1 (mem_support_independent.1 hx j)]
  · simp [state, history, List.zipIdx_append, length_of_mem_support_run ht]

/-- A phase preserves the unanimity of the honest players, and brings it about if the king is honest. -/
theorem Reachable.phase (few : 4 * #Q < n) {p : Fin n} {s'' : Fin n → State} (h : Reachable input σ (2 * p + 2) s'') :
    ∃ s, Reachable input σ (2 * p) s ∧ (∀ b, (∀ i ∉ Q, (s i).opinion = b) → ∀ i, (s'' i).opinion = b) ∧
      (p ∉ Q → ∃ b, ∀ i, (s'' i).opinion = b) := by
  obtain ⟨s', m', h, heard', second⟩ := h.previous
  obtain ⟨s, m, h, heard, first⟩ := h.previous
  simp only [step, Nat.mul_mod_right, ite_true] at first
  have second (i : Fin n) : (s'' i).opinion =
      if 3 * n < 4 * votes (m i) (majority (m i)) then majority (m i) else m' i p := by
    simp [second, first, step, show (2 * p.1 + 1) / 2 = p by omega, apply_ite State.opinion]
  refine ⟨s, h, fun b unanimous i => ?_, fun honest => ⟨majority (m p), fun i => ?_⟩⟩
  · have : n ≤ votes (m i) b + #Q := le_trans (by simp [votes])
      (votes_le (m := fun _ => b) (fun j hj => ((heard i j hj).trans (unanimous j hj)).symm) b)
    rw [second, majority_eq (b := b) (by omega), ite_eq_left (by omega)]
  · have := votes_le (fun j hj => (heard i j hj).trans (heard p j hj).symm) (majority (m i))
    rw [second, heard' i p honest, first]
    exact ite_eq_right_iff.2 fun _ => (majority_eq (by omega)).symm

theorem Reachable.unanimous (few : 4 * #Q < n) {p : ℕ} (hp : p ≤ n) {s : Fin n → State} (h : Reachable input σ (2 * p) s) :
    (∀ b, (∀ i ∉ Q, input i = b) → ∀ i ∉ Q, (s i).opinion = b) ∧
      ∀ king ∉ Q, king.1 < p → ∃ b, ∀ i, (s i).opinion = b := by
  induction p generalizing s with
  | zero =>
    obtain ⟨t, ht, rfl⟩ := h
    obtain rfl := (PMF.mem_support_pure_iff ..).1 ht
    exact ⟨fun b h => h, by simp⟩
  | succ p ih =>
    obtain ⟨s₀, h₀, preserves, creates⟩ := h.phase (p := ⟨p, hp⟩) few
    obtain ⟨valid, agreed⟩ := ih (by omega) h₀
    refine ⟨fun b hb i _ => preserves b (valid b hb) i, fun king honest lt => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 lt with lt | rfl
    · exact (agreed king honest lt).imp fun b hb => preserves b fun i _ => hb i
    · exact creates honest

/-- After `2 n` rounds the honest players are in agreement, whatever a coalition of fewer than `n / 4` players does. -/
theorem agrees (few : 4 * #Q < n) (input : Fin n → Bool) (σ : Strategy Q (Fin n → Bool)) :
    prob ((protocol n).outputs input σ (2 * n)) (Agreed Q input) = 1 := by
  refine prob_eq_one fun output h => ?_
  obtain ⟨t, ht, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  obtain rfl : output = _ := funext fun i => (PMF.mem_support_pure_iff ..).1 (mem_support_independent.1 h i)
  obtain ⟨valid, agreed⟩ := Reachable.unanimous few le_rfl ⟨t, ht, rfl⟩
  obtain ⟨king, -, honest⟩ := exists_mem_notMem_of_card_lt_card (s := Q) (t := univ) (by simp; omega)
  obtain ⟨b, hb⟩ := agreed king honest king.2
  exact ⟨by simp, fun i _ j _ => congrArg some ((hb i).trans (hb j).symm), fun b h i hi => congrArg some (valid b h i hi)⟩

end CoinFlipping.PhaseKing
