import SemiHonest.Short.Reading

/-!
# Little weight is lost

The potential starts at 1. Each message and each learning phase lowers it by a small multiple of the total weight, which stays
below 2, so the errors of the rounds add up without compounding. At the end the potential is a lower bound on the weight of the
pairs of views that could have come from a single oracle (Proposition 9.10).
-/

noncomputable section
namespace SemiHonest.Short
open Classical Finset

variable {Z I S M : Type} [Fintype I] {P : Setting Z I S M} {R k : ℕ} {γ : ℝ}

/-- Eve's thresholds suit `R` messages, `k` queries, and an error `γ` in each round. -/
structure Setting.Suit (P : Setting Z I S M) (R k : ℕ) (γ : ℝ) : Prop where
  few : P.QueriesAtMost k
  phase : P.params.Suit k (Fintype.card I) γ
  rounds : 2 * R * γ ≤ 1
  q_small : 16 * R * k ^ 3 * P.params.q ≤ γ * P.params.p
  long : 2 * (R * P.params.quota) < P.params.steps

theorem Setting.Suit.γ_nonneg (suit : P.Suit R k γ) : 0 ≤ γ := by
  have := (suit.phase.q_pos.trans_le suit.phase.q_le).trans_le suit.phase.p_le
  exact le_trans (by positivity) suit.phase.β_small

variable [Fintype Z] [Nonempty I] [Fintype S]

namespace State
variable (st : State P)

/-- The weight of the pairs of candidates that, after the sender's next queries, have none in common outside the table. -/
def good : ℝ := st.pairs false fun w w' => if st.extended false w ∩ st.extended true w' ⊆ st.notes.table.dom then 1 else 0

variable [Fintype M]

theorem sum_total_phase :
    ∑ m, (st.phase m).sender.total (st.phase m).start.table * (st.phase m).receiver.total (st.phase m).start.table =
      st.total := by
  have := st.sum_pairs_read st.sender fun _ _ => 1
  simp only [pairs_const, one_mul] at this
  rw [← this]
  exact sum_congr rfl fun m _ => by rw [total_eq _ st.sender, side_read_receiver]; rfl

theorem potential_read_le_good (suit : P.Suit R k γ) : ∑ m, (st.read m).potential ≤ st.good := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast suit.phase.one_le
  simp only [potential_eq_pairs _ false, queries_read, notes_read, sum_pairs_read, suit.phase.r_eq, one_div_one_div]
  refine st.pairs_mono _ fun w w' => ?_
  split_ifs with interfere _ apart <;> try linarith
  refine (apart fun z hz => Table.mem_dom.2 fun e => interfere ?_).elim
  exact ⟨z, ⟨e, z, mem_insert_self _ _, (mem_inter.1 hz).1⟩, e, z, mem_insert_self _ _, (mem_inter.1 hz).2⟩

variable {st}

theorem Sound.total_advance (sound : st.Sound) (suit : P.Suit R k γ) :
    (∑ m, (st.phase m).lazily.ex fun τ => (st.advance m τ).total) ≤ (1 + γ) * st.total := by
  rw [← sum_total_phase, mul_sum]
  refine sum_le_sum fun m _ => le_trans (Law.ex_mono _ fun τ => ?_) (sound.ready suit.few suit.phase m).total_le
  by_cases ok : (st.phase m).Succeeds τ
  · rw [total_eq _ st.sender, side_advance_sender ok, side_advance_receiver ok]; rfl
  · refine le_trans ?_ (mul_nonneg (Side.total_nonneg _ _) (Side.total_nonneg _ _))
    simp [total, Side.total, weight_advance_failed ok]

theorem Sound.potential_advance (sound : st.Sound) (suit : P.Suit R k γ) (lt : st.history.length < R) :
    ∑ m, (st.read m).potential ≤ (∑ m, (st.phase m).lazily.ex fun τ => (st.advance m τ).potential) + γ * st.total := by
  by_cases alive : ∃ w, st.Kept false w
  · obtain ⟨w, kept⟩ := alive
    have long : 2 * (st.notes.spent + P.params.quota) < P.params.steps := by
      grw [sound.quota _ w kept, ← add_one_mul, Nat.add_one_le_of_lt lt]
      exact suit.long
    rw [← sum_total_phase, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun m _ => ?_
    rw [potential_eq _ st.sender, side_read_receiver, ← sub_le_iff_le_add]
    refine ((sound.ready suit.few suit.phase m).potential_ge long).trans (Law.ex_mono _ fun τ => ?_)
    split_ifs with ok
    · rw [potential_eq _ st.sender, side_advance_sender ok, side_advance_receiver ok]; rfl
    · simp [State.potential, potential, weight_advance_failed ok]
  · have read (m) := weight_eq_zero (st := st.read m) (i := false) fun w h => alive ⟨w, h.1⟩
    have advance (m τ) := weight_eq_zero (st := st.advance m τ) (i := false) fun w h => alive ⟨w, h.1.1⟩
    simpa [State.potential, potential, read, advance] using mul_nonneg suit.γ_nonneg st.total_nonneg

end State

namespace Setting

theorem total_initial : P.initial.total = 1 := by
  simp only [State.total, State.total_side, State.chance, initial, ite_true, Law.sum_mass, mul_one]

theorem potential_initial : P.initial.potential = 1 := by
  have (w : _) (w' : _) : ¬P.initial.notes.Interfere (P.initial.queries false w) (P.initial.queries (!false) w') := by
    simp [Notes.Interfere, Notes.Covers, State.queries, initial]
  simp only [State.potential_eq_pairs _ false, this, ite_false, State.pairs_const, total_initial]
  norm_num

variable [Fintype M]

/-- **Lemma 9.9(b).** The total weight stays below 2. -/
theorem Suit.total_le (suit : P.Suit R k γ) {n : ℕ} (le : n ≤ R) : (P.ν n fun t => (P.state t).total) ≤ 2 := by
  have nonneg := suit.γ_nonneg
  have small {n : ℕ} (le : n ≤ R) : 2 * n * γ ≤ 1 := le_trans (by gcongr) suit.rounds
  suffices (P.ν n fun t => (P.state t).total) ≤ 1 + 2 * n * γ by linarith [small le]
  induction n with
  | zero => simp [ν, state, total_initial]
  | succ n ih =>
    rw [P.ν_succ_state (·.total)]
    refine (P.ν_mono fun t _ => (P.sound_state t suit.phase.q_pos.le).total_advance suit).trans ?_
    rw [ν_const_mul]
    push_cast
    nlinarith [ih (by omega), small (n := n) (by omega)]

/-- Reading one message costs at most `3γ`. -/
theorem Suit.potential_read (suit : P.Suit R k γ) {n : ℕ} (le : n ≤ R) :
    (P.ν n fun t => (P.state t).potential) ≤ (P.ν n fun t => ∑ m, ((P.state t).read m).potential) + 3 * γ := by
  have k_pos : (1 : ℝ) ≤ k := by exact_mod_cast suit.phase.one_le
  have q_pos := suit.phase.q_pos
  have p_pos := q_pos.trans_le suit.phase.q_le
  refine (P.ν_mono fun t len => (P.sound_state t q_pos.le).potential_read suit.few suit.phase (N := R + 1)
    (by simp; omega)).trans ?_
  simp only [ν_add, ν_const_mul]
  have free : (k : ℝ) ^ 2 * P.params.q ≤ k ^ 4 * P.params.β := by
    gcongr <;> first | omega | linarith [suit.phase.q_le, suit.phase.p_le]
  have deferred : 8 * k * P.ν n (fun t => (P.state t).risk (R + 1)) ≤ γ := calc
    _ ≤ 8 * k * (R * (2 * k * (k * P.params.q / P.params.p))) := by grw [risk_le suit.few suit.phase, le]
    _ = 16 * R * k ^ 3 * P.params.q / P.params.p := by ring
    _ ≤ γ := (div_le_iff₀ p_pos).2 suit.q_small
  linarith [mul_le_mul_of_nonneg_left (suit.total_le le) (by positivity : 0 ≤ (k : ℝ) ^ 2 * P.params.q),
    suit.phase.β_small, suit.γ_nonneg]

/-- **Proposition 9.10.** Almost all of the weight ends on pairs of views that do not interfere. -/
theorem Suit.good_ge (suit : P.Suit R k γ) : 1 - (5 * R + 3) * γ ≤ P.ν R fun t => (P.state t).good := by
  have nonneg := suit.γ_nonneg
  have potential (n : ℕ) (le : n ≤ R) : 1 - 5 * n * γ ≤ P.ν n fun t => (P.state t).potential := by
    induction n with
    | zero => simp [ν, state, potential_initial]
    | succ n ih =>
      have le' : n ≤ R := by omega
      have phase := P.ν_mono (n := n) fun t len =>
        (P.sound_state t suit.phase.q_pos.le).potential_advance suit (by simp; omega)
      rw [ν_add, ν_const_mul, ← P.ν_succ_state (·.potential)] at phase
      push_cast
      linear_combination ih le' + suit.potential_read le' + phase + γ * suit.total_le le'
  linarith [potential R le_rfl, suit.potential_read le_rfl,
    P.ν_mono (n := R) fun t _ => (P.state t).potential_read_le_good suit]

end Setting
end SemiHonest.Short
