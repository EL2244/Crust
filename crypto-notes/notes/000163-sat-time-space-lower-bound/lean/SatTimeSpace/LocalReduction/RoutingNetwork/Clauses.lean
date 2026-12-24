import SatTimeSpace.Background.PolynomialTime.Decoding
import SatTimeSpace.LocalReduction.Constraints
import SatTimeSpace.LocalReduction.RoutingNetwork.Routing
/-!
# The routing network as a formula

The inputs are the records that are written, and the outputs are those that are read.
-/
namespace SatTimeSpace.Network

/-! ## The clauses -/

/-- There are `m` rounds, and a last layer for the outputs. -/
def depth (m : ℕ) : ℕ := m * (m + 1 + 1) + 1

/-- Bit `b` of the wire at `x` in layer `l`. A wire has `W` bits, and number `W` is its switch. -/
def position (m W l x b : ℕ) : ℕ := (l * (2 * 2 ^ m) + x) * (W + 1) + b

/-- The variable of that bit. Those of the inputs are 0 modulo 4, those of the outputs 1, and the
others 2. -/
def wire (m W l x b : ℕ) : ℕ :=
  if l = 0 then 4 * (x % 2 ^ m * W + b)
  else if l = depth m ∧ x < 2 ^ m then 4 * (x * W + b) + 1 else 4 * position m W l x b + 2

/-- Four clauses say that a bit is copied from the wire that the switch names. -/
def gate (m W l x b c : ℕ) : Clause :=
  if b < W then ((decide (c / 2 = 0), 4 * position m W l x W + 2),
    (decide (c % 2 = 0), wire m W (l + 1) x b),
    (decide (c % 2 = 1), wire m W l (if c / 2 = 0 then x else partner m l x) b))
  else ((true, 0), (false, 0), (true, 0))

/-- Clause number `t` of the network. -/
def net (m W t : ℕ) : Clause :=
  gate m W (t / 4 / (W + 1) / (2 * 2 ^ m) % depth m) (t / 4 / (W + 1) % (2 * 2 ^ m))
    (t / 4 % (W + 1)) (t % 4)

/-- The number of positions. -/
def bound (m W : ℕ) : ℕ := (depth m + 1) * (2 * 2 ^ m) * (W + 1)

/-! ## Their numbering -/

theorem position_parts {m W l x b : ℕ} (hx : x < 2 * 2 ^ m) (hb : b ≤ W) :
    position m W l x b % (W + 1) = b ∧ position m W l x b / (W + 1) % (2 * 2 ^ m) = x ∧
      position m W l x b / (W + 1) / (2 * 2 ^ m) = l := by
  simp only [position, Nat.mul_add_mod_of_lt, mul_add_div_of_lt, hx, Nat.lt_add_one_of_le hb, and_self]

theorem position_lt {m W l x b : ℕ} (hl : l ≤ depth m) (hx : x < 2 * 2 ^ m) (hb : b ≤ W) :
    position m W l x b < bound m W := by
  rw [position, mul_comm l, mul_comm _ (W + 1)]
  exact Nat.mul_add_lt_mul_of_lt_of_lt (Nat.mul_add_lt_mul_of_lt_of_lt (by omega) hx) (by omega)

theorem record_lt {m W x b : ℕ} (hx : x < 2 * 2 ^ m) (hb : b ≤ W) : x * W + b < bound m W := by
  have first := position_lt (l := 0) (Nat.zero_le _) hx hb
  rw [position] at first
  linarith [x.zero_le]

theorem wire_lt {m W l x b : ℕ} (hl : l ≤ depth m) (hx : x < 2 * 2 ^ m) (hb : b ≤ W) :
    wire m W l x b < 4 * bound m W := by
  have := position_lt hl hx hb
  have := record_lt hx hb
  have := record_lt (x := x % 2 ^ m) (Nat.mod_lt_of_lt hx) hb
  unfold wire
  split_ifs <;> omega

theorem size_pos (m : ℕ) : 0 < 2 * 2 ^ m := by positivity

theorem partner_lt {m x : ℕ} (l : ℕ) (hx : x < 2 * 2 ^ m) : partner m l x < 2 * 2 ^ m := by
  unfold partner
  split
  · omega
  · exact Nat.mod_lt _ (size_pos m)

theorem source_lt {m x : ℕ} (l c : ℕ) (hx : x < 2 * 2 ^ m) :
    (if c / 2 = 0 then x else partner m l x) < 2 * 2 ^ m := by
  split
  · exact hx
  · exact partner_lt l hx

theorem depth_pos (m : ℕ) : 0 < depth m := Nat.succ_pos _

theorem gate_below {m W l x k : ℕ} (b c : ℕ) (hl : l < depth m) (hx : x < 2 * 2 ^ m)
    (hk : 4 * bound m W ≤ 2 ^ k) : (gate m W l x b c).Below k := by
  unfold gate
  split
  · next hb =>
    have := position_lt hl.le hx (le_refl W)
    exact ⟨show 4 * position m W l x W + 2 < _ by omega, (wire_lt hl hx hb.le).trans_le hk,
      (wire_lt hl.le (source_lt l c hx) hb.le).trans_le hk⟩
  · exact ⟨Nat.two_pow_pos k, Nat.two_pow_pos k, Nat.two_pow_pos k⟩

theorem net_below {m W k : ℕ} (hk : 4 * bound m W ≤ 2 ^ k) (t : ℕ) : (net m W t).Below k :=
  gate_below _ _ (Nat.mod_lt _ (depth_pos m)) (Nat.mod_lt _ (size_pos m)) hk

theorem net_position {m W l x b c : ℕ} (hl : l < depth m) (hx : x < 2 * 2 ^ m) (hb : b ≤ W)
    (hc : c < 4) : net m W (4 * position m W l x b + c) = gate m W l x b c := by
  simp only [net, mul_comm 4, mul_add_div_of_lt hc, Nat.mul_add_mod_of_lt hc, position_parts hx hb,
    Nat.mod_eq_of_lt hl]

/-! ## What they say -/

theorem gate_iff {m W l x b : ℕ} {v : ℕ → Bool} (hb : b < W) :
    (∀ c < 4, (gate m W l x b c).Holds v) ↔ v (wire m W (l + 1) x b) =
      v (wire m W l (if v (4 * position m W l x W + 2) = true then partner m l x else x) b) := by
  simp only [Nat.forall_lt_succ_right, Nat.not_lt_zero, gate, ite_eq_left hb, Clause.Holds]
  cases v (4 * position m W l x W + 2) <;> cases v (wire m W (l + 1) x b) <;> simp

/-- **Whatever the switches, every output is a copy of an input.** -/
theorem net_sound {m W : ℕ} {v : ℕ → Bool}
    (holds : ∀ t < 4 * bound m W, (net m W t).Holds v) : Lookup m W v := by
  have copy (l) (hl : l ≤ depth m) (x) (hx : x < 2 * 2 ^ m) :
      ∃ j < 2 ^ m, ∀ b < W, v (wire m W l x b) = v (4 * (j * W + b)) := by
    induction l generalizing x with
    | zero => exact ⟨x % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m), fun _ _ => rfl⟩
    | succ l ih =>
      obtain ⟨j, hj, source⟩ := ih (by omega)
        (if v (4 * position m W l x W + 2) = true then partner m l x else x)
        (by split; exact partner_lt l hx; exact hx)
      refine ⟨j, hj, fun b hb => ((gate_iff hb).1 fun c hc => ?_).trans (source b hb)⟩
      have := position_lt (l := l) (by omega) hx hb.le
      exact net_position hl hx hb.le hc ▸ holds _ (by omega)
  intro i hi
  simpa [wire, Nat.ne_of_gt (depth_pos m), hi] using copy (depth m) le_rfl i (by omega)

/-- The variables of the network may be given any values, without changing the others. -/
theorem exists_extension (m W : ℕ) (v : ℕ → Bool) (value : ℕ → ℕ → ℕ → Bool) :
    ∃ v' : ℕ → Bool, (∀ i, i % 4 ≠ 2 → v' i = v i) ∧
      ∀ l x b, x < 2 * 2 ^ m → b ≤ W → v' (4 * position m W l x b + 2) = value l x b := by
  refine ⟨fun i => if i % 4 = 2 then
      value (i / 4 / (W + 1) / (2 * 2 ^ m)) (i / 4 / (W + 1) % (2 * 2 ^ m)) (i / 4 % (W + 1))
    else v i, fun i outer => ite_eq_right outer, fun l x b hx hb => (ite_eq_left (by omega)).trans ?_⟩
  simp only [show (4 * position m W l x b + 2) / 4 = position m W l x b by omega,
    position_parts (l := l) hx hb]

/-- **If every output equals some input, the switches and the inner wires can be set.** -/
theorem net_complete {m W : ℕ} {v : ℕ → Bool} (lookup : Lookup m W v) :
    ∃ v' : ℕ → Bool, (∀ i, i % 4 ≠ 2 → v' i = v i) ∧ ∀ t, (net m W t).Holds v' := by
  choose! f small equal using lookup
  -- The wire at `x` in layer `l` carries the input `G l x`, and a switch is on if that changes.
  obtain ⟨g, ⟨G, first, last, layers⟩, routes⟩ := reach_all m f small
  obtain ⟨v', outer, inner⟩ := exists_extension m W v fun l x b =>
    if b < W then v (4 * (G l x % 2 ^ m * W + b)) else decide (G (l + 1) x ≠ G l x)
  have carries (l x b) (hx : x < 2 * 2 ^ m) (hb : b < W) :
      v' (wire m W l x b) = v (4 * (G l x % 2 ^ m * W + b)) := by
    by_cases input : l = 0
    · rw [wire, ite_eq_left input, outer _ (by omega), input, first]
    by_cases output : l = depth m ∧ x < 2 ^ m
    · rw [wire, ite_eq_right input, ite_eq_left output, outer _ (by omega), output.1,
        last (depth m) (Nat.le_succ _), routes x output.2, Nat.mod_eq_of_lt (small x output.2),
        equal x output.2 b hb]
    · rw [wire, ite_eq_right input, ite_eq_right output, inner l x b hx hb.le, ite_eq_left hb]
  have gates (l x b) (hx : x < 2 * 2 ^ m) : ∀ c < 4, (gate m W l x b c).Holds v' := by
    by_cases hb : b < W
    · rw [gate_iff hb, inner l x W hx le_rfl, ite_eq_right (Nat.lt_irrefl _), carries _ _ _ hx hb]
      by_cases stays : G (l + 1) x = G l x
      · rw [ite_eq_right (by simp [stays]), carries _ _ _ hx hb, stays]
      · rw [ite_eq_left (decide_eq_true stays), carries _ _ _ (partner_lt l hx) hb,
          (layers l x).resolve_left stays]
    · simp only [gate, ite_eq_right hb, Clause.Holds]
      cases v' 0 <;> simp
  exact ⟨v', outer, fun t => gates _ _ _ (Nat.mod_lt _ (size_pos m)) _ (Nat.mod_lt _ (by decide))⟩

/-! ## A clause is computed from its number -/

section
variable {α : Type} [Enc α] {m W l x b c t : α → ℕ}

@[pt] theorem depth_pt (hm : Small m) : Small fun z => depth (m z) := by unfold depth; pt

@[pt] theorem partner_pt (hm : Small m) (hl : PolyTime l) (hx : PolyTime x) :
    PolyTime fun z => partner (m z) (l z) (x z) := by
  unfold partner; pt

@[pt] theorem position_pt (hm : Small m) (hW : PolyTime W) (hl : PolyTime l) (hx : PolyTime x)
    (hb : PolyTime b) :
    PolyTime fun z => position (m z) (W z) (l z) (x z) (b z) := by unfold position; pt

@[pt] theorem wire_pt (hm : Small m) (hW : PolyTime W) (hl : PolyTime l) (hx : PolyTime x)
    (hb : PolyTime b) :
    PolyTime fun z => wire (m z) (W z) (l z) (x z) (b z) := by unfold wire; pt

@[pt] theorem gate_pt (hm : Small m) (hW : PolyTime W) (hl : PolyTime l) (hx : PolyTime x)
    (hb : PolyTime b) (hc : PolyTime c) :
    PolyTime fun z => gate (m z) (W z) (l z) (x z) (b z) (c z) := by unfold gate; pt

theorem net_pt (hm : Small m) (hW : PolyTime W) (ht : PolyTime t) :
    PolyTime fun z => net (m z) (W z) (t z) := by unfold net; pt

end

end SatTimeSpace.Network
