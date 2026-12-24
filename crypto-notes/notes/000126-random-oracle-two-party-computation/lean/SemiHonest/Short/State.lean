import SemiHonest.Background.Conversation
import SemiHonest.Short.Mass

/-!
# Eve's state between the rounds

Eve keeps the messages, her notes, and the candidates of both parties. A candidate is described here by a *world*: a secret
together with an oracle of its own, of which only the answers that the party has seen matter. A random candidate is then the
view in a random world (`sum_weight`), and the same world says how the party goes on in the next round.
-/

noncomputable section
namespace SemiHonest.Short
open Classical Finset

/-- A protocol whose oracle has one bit at each point and whose parties have inputs in `I`, together with Eve's
thresholds. -/
structure Setting (Z I S M : Type) extends Conversation Z Bool (I × S) M where
  tape : Law S
  params : Params

/-- An input, a tape and an oracle. -/
abbrev World (Z I S : Type) := (I × S) × (Z → Bool)

variable {Z I S M : Type} {P : Setting Z I S M}

/-- What the augmented transcript determines. -/
structure State (P : Setting Z I S M) where
  history : List M
  notes : Notes Z
  /-- The party's view in this world is a candidate. -/
  Kept : Bool → World Z I S → Prop
  kept_follows : ∀ {i w}, Kept i w → P.Follows i w.1 history w.2
  kept_local : ∀ i a, Local (P.queries i a history) fun H => Kept i (a, H)

namespace State
variable (st : State P) (i : Bool) (w : World Z I S) (m : M)

/-- The party that sends the next message. -/
def sender : Bool := speaker st.history.length

def queries : Finset Z := P.queries i w.1 st.history w.2

def view : View Z I S := P.view i w.1 st.history w.2

/-- The next message, if the sender lives in the world `w`. -/
def message : M := (P.next w.1 st.history).run w.2

/-- Reading a message keeps the worlds in which it would have been sent. -/
def read : State P where
  history := st.history ++ [m]
  notes := st.notes
  Kept i w := st.Kept i w ∧ P.Follows i w.1 (st.history ++ [m]) w.2
  kept_follows := And.right
  kept_local i a := ((st.kept_local i a).mono fun H => P.queries_subset_append i a _ H _).map₂ (P.local_follows i a _) And

theorem kept_read : (st.read m).Kept i w ↔ st.Kept i w ∧ (st.sender = i → st.message w = m) :=
  and_congr_right fun h => (P.follows_snoc ..).trans (and_iff_right (st.kept_follows h))

theorem queries_read_receiver : (st.read m).queries (!st.sender) w = st.queries (!st.sender) w :=
  P.queries_snoc_of_ne _ _ _ _ _ (by simp [sender])

@[simp] theorem notes_read : (st.read m).notes = st.notes := rfl

/-- The queries of the party `i` by the end of the next round, in which only the sender adds any. -/
def extended : Finset Z := (st.read (st.message w)).queries i w

theorem queries_read : (st.read m).queries i w = st.extended i w := by
  ext; simp [extended, queries, read, Conversation.mem_queries_snoc]

theorem extended_receiver : st.extended (!st.sender) w = st.queries (!st.sender) w :=
  st.queries_read_receiver ..

theorem local_extended (a : I × S) : Local (fun H => st.extended i (a, H)) fun H => st.extended i (a, H) := fun H H' => by
  simp only [← st.queries_read i _ (st.message (a, H))]
  exact P.local_queries i a _ H H'

theorem view_eq : st.view i w = (w.1, .of w.2 (st.queries i w)) := rfl

end State

variable [Fintype I] [Nonempty I]

/-- Until the very end, the inputs are uniformly random. -/
def Setting.secret (P : Setting Z I S M) : Law (I × S) := (unif I).prod P.tape

namespace State
variable (st : State P) (i : Bool) (σ : Table Z Bool) (w : World Z I S) (m : M)

/-- The candidates of the party `i`. -/
def side : Side Z I S where
  prior u := if ∃ w, st.Kept i w ∧ st.view i w = u then P.secret.mass u.1 else 0
  prior_nonneg u := by split_ifs; exacts [Law.mass_nonneg _ _, le_rfl]

/-- The learning phase that follows the message `m`. -/
def phase : Phase Z I S := ⟨P.params, st.notes, (st.read m).side st.sender, st.side (!st.sender)⟩

theorem side_read_receiver : (st.read m).side (!st.sender) = st.side (!st.sender) := by
  simp [side, kept_read, view_eq, queries_read_receiver]

variable [Fintype Z]

@[simp] theorem dom_view : (st.view i w).2.dom = st.queries i w := by simp [view_eq]

theorem side_queriesAtMost {k : ℕ} (few : P.QueriesAtMost k) : (st.side i).QueriesAtMost k := fun u hu => by
  obtain ⟨w, -, rfl⟩ : ∃ w, st.Kept i w ∧ st.view i w = u := by by_contra h; exact hu (ite_eq_right h)
  rw [dom_view]
  exact few ..

/-- The probability of a world given the table `σ`, or 0 if the world has not been kept. -/
def chance : ℝ := if st.Kept i w then (P.secret.prod σ.law).mass w else 0

theorem chance_nonneg : 0 ≤ st.chance i σ w := by unfold chance; split_ifs; exacts [Law.mass_nonneg _ _, le_rfl]

positivity_lemma chance_nonneg

theorem chance_read_sender :
    (st.read m).chance st.sender σ w = if st.message w = m then st.chance st.sender σ w else 0 := by
  by_cases h : st.message w = m <;> simp [chance, kept_read, h]

theorem chance_read_receiver : (st.read m).chance (!st.sender) σ w = st.chance (!st.sender) σ w := by
  simp [chance, kept_read]

variable [Fintype S]

theorem sum_chance (φ : World Z I S → ℝ) :
    ∑ w, st.chance i σ w * φ w = P.secret.ex fun a => σ.law.ex fun H => if st.Kept i (a, H) then φ (a, H) else 0 := by
  rw [← Law.ex_prod _ _ fun w => if st.Kept i w then φ w else 0, Law.ex_eq_sum_mass]
  exact sum_congr rfl fun w _ => by unfold chance; split_ifs <;> simp

/-- A random candidate is the view in a random world. -/
theorem sum_weight (φ : View Z I S → ℝ) :
    ∑ u, (st.side i).weight σ u * φ u = ∑ w, st.chance i σ w * φ (st.view i w) := by
  have fibre (u) : (st.side i).weight σ u = ∑ w, if st.view i w = u then st.chance i σ w else 0 := by
    trans (P.secret.prod σ.law).pr fun w => st.Kept i w ∧ st.view i w = u
    · by_cases h : ∃ w, st.Kept i w ∧ st.view i w = u
      · rw [Side.weight, show (st.side i).prior u = _ from ite_eq_left h, Law.mass_def, ← Law.pr_prod_and]
        obtain ⟨⟨a, H⟩, kept, rfl⟩ := h
        refine Law.pr_congr _ fun ⟨a', H'⟩ => ⟨?_, fun ⟨_, e⟩ => e ▸ ⟨rfl, Table.agrees_of.2 fun _ _ => rfl⟩⟩
        rintro ⟨rfl : a' = a, agrees⟩
        have same := Table.agrees_of.1 agrees
        exact ⟨(st.kept_local i a' H H' same).mpr kept, P.local_view _ _ _ H H' same⟩
      · rw [Side.weight, show (st.side i).prior u = _ from ite_eq_right h, zero_mul, Law.pr_eq_zero _ (not_exists.1 h)]
    · rw [Law.pr_eq, Law.ex_eq_sum_mass]
      exact sum_congr rfl fun w _ => by by_cases st.Kept i w <;> by_cases st.view i w = u <;> simp [chance, *]
  simp only [fibre, sum_mul]
  rw [sum_comm]
  simp

theorem total_side : (st.side i).total σ = ∑ w, st.chance i σ w := by
  simpa [Side.total] using st.sum_weight i σ fun _ => 1

/-! ## One round -/

/-- The state after the message `m` and a learning phase that ends with the notes `τ`. If the phase has failed, Eve discards
all candidates. -/
def advance (τ : Notes Z) : State P where
  history := st.history ++ [m]
  notes := τ
  Kept i w := (st.read m).Kept i w ∧ (st.phase m).Succeeds τ ∧ (st.sender = i ∨ ∀ z ∈ τ.banned, z ∉ (st.read m).queries i w)
  kept_follows h := h.1.2
  kept_local i a := ((st.read m).kept_local i a).map₂ (P.local_queries i a _)
    fun kept d => kept ∧ (st.phase m).Succeeds τ ∧ (st.sender = i ∨ ∀ z ∈ τ.banned, z ∉ d)

variable {τ : Notes Z}

@[simp] theorem sender_advance : (st.advance m τ).sender = !st.sender := by simp [sender, advance]

variable {st m}

theorem side_advance_sender (ok : (st.phase m).Succeeds τ) : (st.advance m τ).side st.sender = (st.phase m).sender := by
  ext u
  dsimp only [side, phase]
  congr! 4
  exact and_iff_left ⟨ok, .inl rfl⟩

theorem side_advance_receiver (ok : (st.phase m).Succeeds τ) :
    (st.advance m τ).side (!st.sender) = (st.phase m).receiver.without τ.banned := by
  ext u
  rw [phase, ← st.side_read_receiver m]
  have : (∃ w, (st.advance m τ).Kept (!st.sender) w ∧ (st.advance m τ).view (!st.sender) w = u) ↔
      (∃ w, (st.read m).Kept (!st.sender) w ∧ (st.read m).view (!st.sender) w = u) ∧ ¬∃ z ∈ τ.banned, z ∈ u.2.dom := by
    constructor
    · rintro ⟨w, ⟨kept, -, clear⟩, rfl : (st.read m).view _ w = u⟩
      exact ⟨⟨w, kept, rfl⟩, by simpa using clear⟩
    · rintro ⟨⟨w, kept, rfl⟩, clear⟩
      exact ⟨w, ⟨kept, ok, by simpa using clear⟩, rfl⟩
  dsimp only [side, Side.without]
  split_ifs <;> first | rfl | itauto

omit [Fintype S] in
theorem weight_eq_zero {i : Bool} (none : ∀ w, ¬st.Kept i w) (σ : Table Z Bool) (u : View Z I S) :
    (st.side i).weight σ u = 0 := by
  rw [Side.weight, show (st.side i).prior u = 0 from ite_eq_right fun ⟨w, h, _⟩ => none w h, zero_mul]

theorem weight_advance_failed (bad : ¬(st.phase m).Succeeds τ) (i : Bool) (σ : Table Z Bool) (u : View Z I S) :
    ((st.advance m τ).side i).weight σ u = 0 := weight_eq_zero (st := st.advance m τ) (fun _ h => bad h.2.1) σ u

/-- **Lemma 9.5(c).** Between rounds no point is heavy for the receiver. Unless Eve has given up, she has kept to her
quota. -/
structure Sound (st : State P) : Prop where
  light : (st.side (!st.sender)).Light P.params st.notes
  quota : ∀ i w, st.Kept i w → st.notes.spent ≤ st.history.length * P.params.quota

theorem Sound.advance (h : st.Sound) (m : M) (τ : Notes Z) : (st.advance m τ).Sound where
  light := by
    rw [sender_advance, Bool.not_not]
    by_cases ok : (st.phase m).Succeeds τ
    · rw [side_advance_sender ok]; exact ok.light
    · simp [Side.Light, Side.mass, Side.total, weight_advance_failed ok]
  quota i w kept := by
    have before := h.quota i w kept.1.1
    have during : τ.spent ≤ st.notes.spent + P.params.quota := kept.2.1.quota
    show τ.spent ≤ (st.history ++ [m]).length * _
    simp only [List.length_append, List.length_singleton, Nat.succ_mul]
    omega

theorem Sound.ready {k : ℕ} {γ : ℝ} (h : st.Sound) (few : P.QueriesAtMost k) (suit : P.params.Suit k (Fintype.card I) γ)
    (m : M) : (st.phase m).Ready k γ :=
  ⟨suit, side_queriesAtMost _ _ few, side_queriesAtMost _ _ few, h.light⟩

end State
end SemiHonest.Short
