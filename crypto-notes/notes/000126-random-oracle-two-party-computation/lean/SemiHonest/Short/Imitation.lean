import SemiHonest.Short.Good

/-!
# The imitation

Before each message its sender makes up a world that agrees with its input and with everything said so far. It computes the
message in that world, runs Eve against the made-up oracle, and sends her notes along with the message. Eve learns next to
nothing about the receiver's input, so the imitation gives every pair of candidates almost all of its weight (Lemma 9.9). The
real execution does the same for the good pairs, and these have almost all the weight. Hence the two are close.
-/

noncomputable section
namespace SemiHonest.Short
open Classical Finset

variable {Z I S M : Type} [Fintype Z] [Fintype I] [Nonempty I] {P : Setting Z I S M} {R k : ℕ} {γ : ℝ}

omit [Fintype Z] in
theorem Setting.ex_secret_input (P : Setting Z I S M) (y : I) (f : I × S → ℝ) :
    (P.secret.ex fun a => if a.1 = y then f a else 0) = (P.tape.ex fun r => f (y, r)) / Fintype.card I := by
  rw [secret, Law.ex_prod', ← Law.ex_div_const]
  simp [ex_unif]

namespace State
variable (st : State P) (i : Bool) (x : I)

/-- The party's view at the end of the next round. -/
def finalView (w : World Z I S) : View Z I S := (w.1, .of w.2 (st.extended i w))

omit [Fintype Z] [Fintype I] [Nonempty I] in
theorem local_finalView (a : I × S) : Local (fun H => st.extended i (a, H)) fun H => st.finalView i (a, H) := fun H H' => by
  simp only [finalView, ← st.queries_read i _ (st.message (a, H))]
  exact P.local_view i a _ H H'

/-- The party `i`, whose input is `x`, makes up a world. -/
def makeUp : Law (World Z I S) := (P.secret.prod st.notes.table.law).cond fun w => st.Kept i w ∧ w.1.1 = x

variable [Fintype S]

/-- The sender's message in the imitation. -/
def imitate : Law (M × Notes Z) :=
  (st.makeUp st.sender x).bind fun w => ((st.phase (st.message w)).against w.2).map fun τ => (st.message w, τ)

/-- The weight of the party's candidates that have the input `x`. -/
def inputMass : ℝ := (st.side i).mass st.notes.table (·.1.1 = x)

theorem mass_input (σ : Table Z Bool) :
    (st.side i).mass σ (·.1.1 = x) = ∑ w, st.chance i σ w * if w.1.1 = x then 1 else 0 :=
  (sum_congr rfl fun u _ => by split_ifs <;> simp).trans (st.sum_weight i σ fun u => if u.1.1 = x then 1 else 0)

theorem inputMass_mul_ex (φ : World Z I S → ℝ) :
    st.inputMass i x * (st.makeUp i x).ex φ = ∑ w, st.chance i st.notes.table w * if w.1.1 = x then φ w else 0 := by
  have sum (φ : World Z I S → ℝ) : (∑ w, st.chance i st.notes.table w * if w.1.1 = x then φ w else 0) =
      (P.secret.prod st.notes.table.law).ex fun w => if st.Kept i w ∧ w.1.1 = x then φ w else 0 := by
    simp only [sum_chance, Law.ex_prod, ite_and]
  rw [inputMass, mass_input, sum, sum, ← Law.pr_eq, makeUp, Law.pr_mul_ex_cond]

variable [Fintype M]

/-- **Lemma 9.8.** The sender produces each outcome of the phase in proportion to the weight that is left for its input. -/
theorem inputMass_mul_ex_imitate (φ : M × Notes Z → ℝ) : st.inputMass st.sender x * (st.imitate x).ex φ =
    ∑ m, (st.phase m).lazily.ex fun τ => (st.phase m).sender.mass τ.table (·.1.1 = x) * φ (m, τ) := by
  have phase (m) : ((st.phase m).lazily.ex fun τ => (st.phase m).sender.mass τ.table (·.1.1 = x) * φ (m, τ)) =
      ∑ w, (st.read m).chance st.sender st.notes.table w *
        if w.1.1 = x then ((st.phase m).against w.2).ex fun τ => φ (m, τ) else 0 := by
    simp only [show (st.phase m).sender = (st.read m).side st.sender from rfl, mass_input, sum_mul, mul_assoc]
    simp only [sum_chance]
    rw [Law.ex_comm]
    refine Law.ex_congr _ fun a => ((st.phase m).ex_against _).symm.trans (Law.ex_congr _ fun H => ?_)
    split_ifs <;> simp
  simp only [phase, inputMass_mul_ex, imitate, Law.ex_bind, Law.ex_map, chance_read_sender]
  rw [sum_comm]
  exact sum_congr rfl fun w _ => by simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]

/-- The weight of the pairs of candidates in which the party `i` has the input `x i`. -/
def inputsMass (x : Bool → I) : ℝ := st.inputMass false (x false) * st.inputMass true (x true)

omit [Fintype M] in
theorem inputsMass_eq (x : Bool → I) : st.inputsMass x = st.inputMass i (x i) * st.inputMass (!i) (x !i) := by
  cases i; exacts [rfl, mul_comm _ _]

/-- One round of the imitation keeps up with the weights, because a phase hardly raises the weight of the receiver's
input. -/
theorem inputsMass_advance (β : 0 ≤ P.params.β) (x : Bool → I) {φ : M × Notes Z → ℝ} (h0 : ∀ e, 0 ≤ φ e) (h1 : ∀ e, φ e ≤ 1) :
    (∑ m, (st.phase m).lazily.ex fun τ => (st.advance m τ).inputsMass x * φ (m, τ)) ≤
      st.inputsMass x * (st.imitate (x st.sender)).ex φ + P.params.β * st.total := by
  have mass : 0 ≤ st.inputMass (!st.sender) (x !st.sender) := Side.mass_nonneg ..
  trans (st.inputMass (!st.sender) (x !st.sender) + P.params.β * (st.side (!st.sender)).total st.notes.table) *
    (st.inputMass st.sender (x st.sender) * (st.imitate (x st.sender)).ex φ)
  · rw [inputMass_mul_ex_imitate, mul_sum]
    refine sum_le_sum fun m _ => le_trans (Law.ex_mono _ fun τ => ?_) (Law.ex_const_mul ..).le
    have rest := mul_nonneg ((st.phase m).sender.mass_nonneg τ.table (·.1.1 = x st.sender)) (h0 (m, τ))
    by_cases ok : (st.phase m).Succeeds τ
    · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (ok.input (x !st.sender)) rest)
      rw [inputsMass_eq _ st.sender, inputMass, inputMass, side_advance_sender ok, side_advance_receiver ok, mul_left_comm]
      exact mul_assoc ..
    · refine le_trans ?_ (mul_nonneg (by positivity) rest)
      simp [inputsMass, inputMass, Side.mass, weight_advance_failed ok]
  · have le : st.inputMass st.sender (x st.sender) * (st.imitate (x st.sender)).ex φ ≤ (st.side st.sender).total st.notes.table :=
      (mul_le_of_le_one_right (Side.mass_nonneg ..) (Law.ex_le_const _ h1)).trans (Side.mass_le_total ..)
    rw [inputsMass_eq _ st.sender, st.total_eq st.sender]
    linear_combination P.params.β * (st.side (!st.sender)).total st.notes.table * le

end State

namespace Setting
variable [Fintype S] (P) (x : Bool → I)

/-- The first `n` messages of the imitation, when the party `i` has the input `x i`. -/
def imitation : ℕ → Law (Augmented Z M)
  | 0 => .pure []
  | n + 1 => (imitation n).bind fun t => ((P.state t).imitate (x (speaker n))).map fun e => t ++ [e]

/-- The transcript of the imitation, and the two views that its parties make up at the end. -/
def imitated (R : ℕ) : Law (Augmented Z M × View Z I S × View Z I S) :=
  (P.imitation x R).bind fun t => ((P.state t).makeUp false (x false)).bind fun w => ((P.state t).makeUp true (x true)).map
    fun w' => (t, (P.state t).finalView false w, (P.state t).finalView true w')

/-- Eve's output, and the two views, in a real execution. -/
def overheard (R : ℕ) : Law (Augmented Z M × View Z I S × View Z I S) :=
  P.tape.bind fun r => P.tape.bind fun s => (unif (Z → Bool)).bind fun H =>
    (P.eve H (P.history false (x false, r) (x true, s) H R)).map fun t =>
      (t, (P.state t).finalView false ((x false, r), H), (P.state t).finalView true ((x true, s), H))

variable [Fintype M] {P}

/-- **Lemma 9.9(a).** The imitation gives the augmented transcripts almost all of their weight. -/
theorem Suit.weight_le_imitation (suit : P.Suit R k γ) {n : ℕ} (le : n ≤ R) {φ : Augmented Z M → ℝ}
    (h0 : ∀ t, 0 ≤ φ t) (h1 : ∀ t, φ t ≤ 1) :
    (P.ν n fun t => (P.state t).inputsMass x * φ t) ≤ (P.imitation x n).ex φ / Fintype.card I ^ 2 + 2 * n * P.params.β := by
  have β := ((suit.phase.q_pos.trans_le suit.phase.q_le).trans_le suit.phase.p_le).le
  induction n generalizing φ with
  | zero =>
    have (i : _) (y : _) : P.initial.inputMass i y = 1 / Fintype.card I := by
      rw [State.inputMass, State.mass_input, State.sum_chance]
      refine Eq.trans (Law.ex_congr _ fun a => ?_) ((P.ex_secret_input y fun _ => 1).trans (by simp))
      by_cases h : a.1 = y <;> simp [initial, h]
    simp only [ν, imitation, state, List.foldl_nil, State.inputsMass, this, Law.ex_pure]
    exact le_of_eq (by push_cast; ring)
  | succ n ih =>
    let ψ (t) := ((P.state t).imitate (x (speaker n))).ex fun e => φ (t ++ [e])
    have step : (P.ν (n + 1) fun t => (P.state t).inputsMass x * φ t) ≤
        P.ν n fun t => (P.state t).inputsMass x * ψ t + P.params.β * (P.state t).total := P.ν_mono (n := n) fun t len => by
      simpa only [state_snoc, State.sender, length_history_state, len] using
        (P.state t).inputsMass_advance β x (φ := fun e => φ (t ++ [e])) (fun _ => h0 _) fun _ => h1 _
    have before := ih (φ := ψ) (by omega) (fun t => Law.ex_nonneg _ _ fun _ => h0 _) fun t => Law.ex_le_const _ fun _ => h1 _
    rw [ν_add, ν_const_mul] at step
    rw [show (P.imitation x (n + 1)).ex φ = (P.imitation x n).ex ψ from rfl]
    push_cast
    linear_combination step + before + P.params.β * suit.total_le (n := n) (by omega)

/-- An event has hardly more real probability than weight: its complement has at least the weight of its good pairs. -/
theorem Suit.overheard_le_weight (suit : P.Suit R k γ) (E : Augmented Z M × View Z I S × View Z I S → Prop) :
    (P.overheard x R).pr E / Fintype.card I ^ 2 ≤ (5 * R + 3) * γ + P.ν R fun t => (P.state t).pairs false fun w w' =>
      if w.1.1 = x false then if w'.1.1 = x true then
        if E (t, (P.state t).finalView false w, (P.state t).finalView true w') then 1 else 0 else 0 else 0 := by
  let φ (t) (u v : View Z I S) : ℝ := if u.1.1 = x false then if v.1.1 = x true then if E (t, u, v) then 1 else 0 else 0 else 0
  have unit (t u v) : 0 ≤ φ t u v ∧ φ t u v ≤ 1 := by simp only [φ]; split_ifs <;> norm_num
  have each (t) : (P.state t).good ≤
      ((P.state t).real false fun a b H => 1 - φ t ((P.state t).finalView false (a, H)) ((P.state t).finalView true (b, H))) +
      (P.state t).pairs false fun w w' => φ t ((P.state t).finalView false w) ((P.state t).finalView true w') := by
    refine le_trans ?_ (add_le_add ((P.state t).extended_apart_le_real false ((P.state t).local_finalView false)
      ((P.state t).local_finalView true) (φ := fun u v => 1 - φ t u v) fun u v => sub_nonneg.2 (unit t u v).2) le_rfl)
    rw [← State.pairs_add]
    refine State.pairs_mono _ _ fun w w' => ?_
    simp only [Bool.not_false]
    split_ifs <;> linarith [(unit t ((P.state t).finalView false w) ((P.state t).finalView true w')).1]
  have all := suit.good_ge.trans (P.ν_mono fun t _ => each t)
  rw [ν_add, P.ex_real] at all
  have pull {α : Type} (μ : Law α) (c : Prop) [Decidable c] (f : α → ℝ) :
      (μ.ex fun a => if c then f a else 0) = if c then μ.ex f else 0 := by split_ifs <;> simp
  have real : (P.secret.ex fun a => P.secret.ex fun b => (unif (Z → Bool)).ex fun H => (P.eve H (P.history false a b H R)).ex
      fun t => φ t ((P.state t).finalView false (a, H)) ((P.state t).finalView true (b, H))) =
      (P.overheard x R).pr E / Fintype.card I ^ 2 := by
    simp only [φ, show ∀ (st : State P) i w, (st.finalView i w).1 = w.1 from fun _ _ _ => rfl, pull, ex_secret_input,
      Law.ex_div_const]
    rw [div_div, sq]; rfl
  simp only [Law.ex_sub, Law.ex_const, real] at all
  change _ ≤ _ + P.ν R fun t => (P.state t).pairs false fun w w' =>
    φ t ((P.state t).finalView false w) ((P.state t).finalView true w')
  linarith

/-- **Theorem 9.2**, for a protocol in normal form. -/
theorem Suit.close (suit : P.Suit R k γ) :
    Close (Fintype.card I ^ 2 * ((7 * R + 3) * γ)) (P.overheard x R) (P.imitated x R) := by
  have card : (1 : ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos
  have β : P.params.β ≤ γ := by nlinarith [suit.phase.inputs_small, suit.γ_nonneg]
  refine close_of_pr_le fun E => ?_
  have real := suit.overheard_le_weight x E
  let φ (t) := (((P.state t).makeUp false (x false)).bind fun w => ((P.state t).makeUp true (x true)).map
    fun w' => (t, (P.state t).finalView false w, (P.state t).finalView true w')).pr E
  have imitation := suit.weight_le_imitation x le_rfl (φ := φ) (fun _ => Law.pr_nonneg _ _) fun _ => Law.pr_le_one _ _
  rw [P.ν_congr (ψ := fun t => (P.state t).inputsMass x * φ t) fun t _ => ?_] at real
  · rw [show (P.imitation x R).ex φ = (P.imitated x R).pr E from rfl] at imitation
    rw [← sub_le_iff_le_add', ← div_le_iff₀' (by positivity), sub_div]
    linear_combination real + imitation + 2 * R * β
  · simp only [φ, State.inputsMass, Law.pr_bind, Law.pr_map, mul_assoc]
    rw [← Law.ex_const_mul, State.inputMass_mul_ex]
    refine sum_congr rfl fun w _ => congrArg _ ?_
    by_cases e : w.1.1 = x false
    · simp only [ite_eq_left e, Law.pr_eq, State.inputMass_mul_ex, Bool.not_false]
    · simp only [ite_eq_right e, mul_zero, sum_const_zero]

end Setting
end SemiHonest.Short
