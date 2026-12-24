import LargeCoefficients.Game.Instances
import LargeCoefficients.Circuit
/-!
# Backward induction as a circuit (Section 5.1)

The value of a position is a minimum over Min's choices of a maximum over Max's replies of a sum. The circuit takes each
minimum and maximum two arguments at a time. Its inputs are the numbers `c + 2M`.
-/
namespace LargeCoefficients.Game
variable (G : Game)

/-- Max is about to choose a copy: of the root (`none`), or of the vertex with number `s` that Min has chosen at copy `j`
of `u`. -/
abbrev Turn := Option (G.Inner × Fin G.L × Fin G.n)

def target : G.Turn → G.Vertex
  | none => G.root
  | some (u, _, s) => G.next u s

/-- The weight that Max collects by choosing the copy `j'`. -/
def collected (turn : G.Turn) (j' : Fin G.L) : G.Weight :=
  match turn with
  | none => .start j'
  | some (u, j, s) => .move u j s j'

abbrev Gate := G.Turn × Fin G.L ⊕ G.Turn × Fin G.L ⊕ G.Inner × Fin G.L × Fin G.n

/-- The number of moves that remain. -/
def height (u : G.Vertex) : ℕ := G.w + 1 - G.layer u

variable {G}

/-- What Max's reply `j` is worth. -/
@[match_pattern] abbrev Gate.reply (turn : G.Turn) (j : Fin G.L) : G.Gate := .inl (turn, j)
/-- The maximum over the replies `j, j + 1, …`. -/
@[match_pattern] abbrev Gate.best (turn : G.Turn) (j : Fin G.L) : G.Gate := .inr (.inl (turn, j))
/-- The minimum over Min's choices `s, s + 1, …` at copy `j` of `u`. -/
@[match_pattern] abbrev Gate.worst (u : G.Inner) (j : Fin G.L) (s : Fin G.n) : G.Gate := .inr (.inr (u, j, s))

theorem height_next (u : G.Inner) (s) : G.height u = G.height (G.next u s) + 1 := by
  have := u.2
  simp only [height, layer_next]; omega

variable (G) [NeZero G.n]

/-- Where the circuit has the value of copy `j` of `u`. -/
def position (u : G.Vertex) (j : Fin G.L) : G.Weight ⊕ G.Gate :=
  if h : G.layer u < G.w + 1 then .inr (.worst ⟨u, h⟩ j 0) else .inl (.finish (u.elim 0 (·.2)) j)

def rank : G.Weight ⊕ G.Gate → ℕ
  | .inl _ => 0
  | .inr (.reply turn _) => G.height (G.target turn) * (1 + G.L + G.n) + 1
  | .inr (.best turn j) => G.height (G.target turn) * (1 + G.L + G.n) + 1 + (G.L - j)
  | .inr (.worst u _ s) => G.height (G.next u 0) * (1 + G.L + G.n) + 1 + G.L + (G.n - s)

theorem rank_position (u j) : G.rank (G.position u j) ≤ G.height u * (1 + G.L + G.n) := by
  rw [position]
  split_ifs with h
  · simp only [rank, height_next ⟨u, h⟩ 0, add_one_mul]; omega
  · exact Nat.zero_le _

variable [NeZero G.L]

def op : G.Gate → Op
  | .reply .. => .add
  | .best .. => .max
  | .worst .. => .min

def arg : G.Gate → Bool → G.Weight ⊕ G.Gate
  | .reply turn j, side => if side then G.position (G.target turn) j else .inl (G.collected turn j)
  | .best turn j, side => .inr (if h : side ∧ j + 1 < G.L then .best turn ⟨j + 1, h.2⟩ else .reply turn j)
  | .worst u j s, side => .inr (if h : side ∧ s + 1 < G.n then .worst u j ⟨s + 1, h.2⟩ else .best (some (u, j, s)) 0)

def circuit : NumberCircuit G.Weight G.Gate where
  op := G.op
  arg := G.arg
  out := .inr (.best none 0)
  rank := G.rank
  acyclic
    | .reply turn j, side => by
      cases side
      · simp [arg, rank]
      · exact Nat.lt_succ_of_le (G.rank_position ..)
    | .best turn j, side => by simp only [arg]; split <;> simp only [rank] <;> omega
    | .worst u j s, side => by simp only [arg]; split <;> simp only [rank, target, height, layer_next] <;> omega

/-- The inputs of the circuit. -/
def numbers (x : G.InputBit → Bool) (e : G.Weight) : ℕ := Nat.ofBits fun i => x (e, i)

/-- A play collects `w + 3` weights, so a total of 0 corresponds to this output. -/
def T : ℕ := 2 * G.M * (G.w + 3)

/-- The length of a word. -/
def K : ℕ := G.k + 2 + Nat.clog 2 (G.w + 3)

/-! ## The circuit computes the winner -/

variable {G}

/-- Unrolling a disjunction that is taken two terms at a time. -/
theorem exists_of_unrolled {L : ℕ} [NeZero L] {P p : Fin L → Prop} (h : ∀ j, P j ↔ p j ∨ ∃ h : j.val + 1 < L, P ⟨j + 1, h⟩) :
    P 0 ↔ ∃ j, p j := by
  suffices ∀ j, P j ↔ ∃ j' : Fin L, j.val ≤ j' ∧ p j' by simpa using this 0
  intro j
  induction hd : L - j generalizing j with
  | zero => omega
  | succ d ih =>
    rw [h]
    simp only [fun lt => ih ⟨j + 1, lt⟩ (by simp only; omega)]
    clear h ih
    grind [Fin.ext_iff]

theorem le_best (c : G.Weight → ℕ) (turn) (t : ℤ) : t ≤ G.circuit.value c (.inr (.best turn 0)) ↔
    ∃ j, t ≤ c (G.collected turn j) + G.circuit.value c (G.position (G.target turn) j) := by
  refine exists_of_unrolled (P := fun j => t ≤ G.circuit.value c (.inr (.best turn j))) fun j => ?_
  have reply : G.circuit.value c (.inr (.reply turn j)) = G.circuit.value c (.inl (G.collected turn j)) +
    G.circuit.value c (G.position (G.target turn) j) := G.circuit.value_gate ..
  have best : G.circuit.value c (.inr (.best turn j)) =
    max (G.circuit.value c (.inr (.reply turn j))) (G.circuit.value c (G.arg (.best turn j) true)) := G.circuit.value_gate ..
  by_cases h : j + 1 < G.L <;> simp [best, reply, arg, h]

theorem le_worst (c : G.Weight → ℕ) (u : G.Inner) (j) (t : ℤ) : t ≤ G.circuit.value c (G.position u j) ↔
    ∀ s, t ≤ G.circuit.value c (.inr (.best (some (u, j, s)) 0)) := by
  rw [position, dite_eq_left u.2, ← not_iff_not, not_forall]
  refine exists_of_unrolled (P := fun s => ¬t ≤ G.circuit.value c (.inr (.worst u j s))) fun s => ?_
  have worst : G.circuit.value c (.inr (.worst u j s)) = min (G.circuit.value c (.inr (.best (some (u, j, s)) 0)))
    (G.circuit.value c (G.arg (.worst u j s) true)) := G.circuit.value_gate ..
  by_cases h : s + 1 < G.n <;> simp only [worst, arg, h] <;> grind

theorem position_last (s j) : G.position (G.last s) j = .inl (.finish s j) := dite_eq_right (lt_irrefl _)

theorem winsFrom_iff (c : G.Weight → ℕ) (u j gain) : G.WinsFrom (fun e => c e - 2 * G.M) u j gain ↔
    2 * G.M * (G.height u + 1) - gain ≤ G.circuit.value c (G.position u j) := by
  generalize (2 * G.M : ℤ) = offset
  constructor
  · intro wins
    induction wins with
    | finish h => simp [position_last, height]; omega
    | @move u j gain reply _ ih =>
      refine (le_worst ..).2 fun s => (le_best ..).2 ⟨reply s, ?_⟩
      rw [height_next u s, Nat.cast_succ]
      simp only [collected, target]
      linarith [ih s]
  · induction u using backward_induction generalizing j gain with
    | last s => exact fun h => .finish (by simp [position_last, height] at h; omega)
    | inner u ih =>
      simp only [le_worst, le_best, collected, target]
      intro h
      choose reply h using h
      refine .move reply fun s => ih s _ _ ?_
      have := h s
      rw [height_next u s, Nat.cast_succ] at this
      linarith

theorem win_iff_le_value (x : G.InputBit → Bool) : G.win x = true ↔ G.T ≤ G.circuit.value (G.numbers x) G.circuit.out := by
  rw [win_iff, ← Nat.cast_le (α := ℤ)]
  refine (exists_congr fun j => (winsFrom_iff (G.numbers x) ..).trans ?_).trans (le_best ..).symm
  simp only [T, height, layer_root, collected, target, weights, numbers, Nat.sub_zero]
  push_cast
  constructor <;> intro <;> linarith

/-! ## All values fit in a word -/

/-- The number of weights that are added up in a value. -/
def summands : G.Weight ⊕ G.Gate → ℕ
  | .inl _ => 1
  | .inr (.reply turn _) | .inr (.best turn _) => G.height (G.target turn) + 2
  | .inr (.worst u _ _) => G.height u + 1

theorem value_le {c : G.Weight → ℕ} {B : ℕ} (hc : ∀ e, c e ≤ B) (g) : G.circuit.value c g ≤ summands g * B := by
  fun_induction G.circuit.value c g with
  | case1 e => simpa [summands] using hc e
  | case2 g left right =>
    match g with
    | .reply turn j =>
      refine (add_le_add left right).trans ?_
      rw [← add_mul]
      refine Nat.mul_le_mul_right _ ?_
      change 1 + summands (G.position _ _) ≤ _
      rw [position]; split <;> simp only [summands] <;> omega
    | .best turn j => exact max_le left (right.trans (by simp only [circuit, arg]; split <;> rfl))
    | .worst u j s => exact (min_le_left ..).trans (left.trans (by simp only [summands, height_next u s]; rfl))

omit [NeZero G.n] [NeZero G.L] in
theorem le_two_pow_K : (G.w + 3) * 2 ^ (G.k + 2) ≤ 2 ^ G.K := by
  rw [K, pow_add 2 (G.k + 2), mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.le_pow_clog one_lt_two _)

omit [NeZero G.n] [NeZero G.L] in
theorem T_mem : 0 < G.T ∧ G.T < 2 ^ G.K := by
  have pos : 0 < G.T := by rw [T, M]; positivity
  have : (G.w + 3) * 2 ^ (G.k + 2) = 2 * G.T := by rw [T, M]; ring
  have := G.le_two_pow_K
  omega

theorem value_lt (x : G.InputBit → Bool) (g) : G.circuit.value (G.numbers x) g < 2 ^ G.K := by
  have few : summands g ≤ G.w + 3 := by unfold summands; split <;> grind [height]
  calc _ ≤ summands g * (2 ^ (G.k + 2) - 1) := value_le (fun e => Nat.le_sub_one_of_lt (Nat.ofBits_lt_two_pow _)) g
    _ < (G.w + 3) * 2 ^ (G.k + 2) := Nat.mul_lt_mul_of_le_of_lt few (Nat.sub_one_lt (by positivity)) (by omega)
    _ ≤ _ := le_two_pow_K

end LargeCoefficients.Game
