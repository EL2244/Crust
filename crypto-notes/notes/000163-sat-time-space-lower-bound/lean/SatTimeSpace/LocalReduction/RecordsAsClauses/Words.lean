import SatTimeSpace.LocalReduction.Constraints
/-!
# Words as variables

The variables that are 1 modulo 4 hold the bits of the words. Those that are 2 modulo 4 belong to the
routing network, and the others say which rules hold.
-/
namespace SatTimeSpace.Formula

/-- The variable of bit `k` of word `j` of unit `u`. A unit has room for eight records. -/
def bitVar (w u j k : ℕ) : ℕ := 4 * ((u * 40 + j) * w + k) + 1

/-- The renaming that attaches the network to the words. Its inputs 4 u, …, 4 u + 3 become the record
that unit `u` writes, and its outputs of these numbers become the four records that the unit holds. -/
def attach (W z : ℕ) : ℕ :=
  if z % 4 = 2 then z else
    4 * ((z / 4 / W / 4 * 8 + (if z % 4 = 0 then 0 else z / 4 / W % 4)) * W + z / 4 % W) + 1

/-- An equation holds exactly if, for both `b` and every bit `k`, one of these two literals does. -/
def literals (w u : ℕ) (q : Equation) (b : Bool) (k : ℕ) : Literal × Literal :=
  if q.1 = 0 then ((q.2.2.testBit k, bitVar w u q.2.1 k), (q.2.2.testBit k, bitVar w u q.2.1 k))
  else if q.1 = 1 then ((b, bitVar w u q.2.1 k), (!b, bitVar w u q.2.2 k))
  else if q.1 = 2 then ((b, bitVar w (u + 1) q.2.1 k), (!b, bitVar w u q.2.2 k))
  else ((q.2.2.testBit k, bitVar w (u + 1) q.2.1 k), (q.2.2.testBit k, bitVar w (u + 1) q.2.1 k))

/-! ## The renaming -/

theorem attach_output {W k : ℕ} (i : ℕ) (h : k < W) :
    attach W (4 * (i * W + k) + 1) = 4 * ((i / 4 * 8 + i % 4) * W + k) + 1 := by
  simp [attach, Nat.mul_add_div, mul_add_div_of_lt h, Nat.mod_eq_of_lt h]

theorem attach_input {W k : ℕ} (i : ℕ) (h : k < W) :
    attach W (4 * (i * W + k)) = 4 * ((i / 4 * 8 + 0) * W + k) + 1 := by
  simp [attach, mul_add_div_of_lt h, Nat.mod_eq_of_lt h]

theorem attach_le (W z : ℕ) : attach W z ≤ 2 * z + 1 := by
  unfold attach
  split
  · omega
  have row : z / 4 / W / 4 * 8 + (if z % 4 = 0 then 0 else z / 4 / W % 4) ≤ 2 * (z / 4 / W) := by
    split <;> omega
  grw [row]
  linarith [Nat.div_add_mod' (z / 4) W, Nat.div_mul_le_self z 4, (z / 4 % W).zero_le]

theorem attach_inner {W z : ℕ} (h : z % 4 = 2) : attach W z = z := ite_eq_left h

theorem attach_outer {W z : ℕ} (h : z % 4 ≠ 2) : attach W z % 4 ≠ 2 := by simp [attach, h]

/-! ## Equations and records, bit by bit -/

theorem eq_iff_bits {w x y : ℕ} (hx : x < 2 ^ w) (hy : y < 2 ^ w) :
    x = y ↔ ∀ k < w, x.testBit k = y.testBit k :=
  (BitVec.toNat_inj (x := .ofNatLT x hx) (y := .ofNatLT y hy)).trans BitVec.eq_of_getLsbD_eq_iff

/-- The assignment holds the bits of the words. -/
def HoldsWords (w : ℕ) (val : ℕ → ℕ → ℕ) (v : ℕ → Bool) : Prop :=
  (∀ u j, val u j < 2 ^ w) ∧ ∀ u j k, j < 40 → k < w → v (bitVar w u j k) = (val u j).testBit k

variable {w : ℕ} {val : ℕ → ℕ → ℕ} {v : ℕ → Bool}

theorem words_eq_iff (h : HoldsWords w val v) (u u' : ℕ) {j c : ℕ} (hj : j < 40) (hc : c < 40) :
    val u j = val u' c ↔
      ∀ b : Bool, ∀ k < w, v (bitVar w u j k) = b ∨ v (bitVar w u' c k) = !b := by
  have same : ∀ p q : Bool, p = q ↔ ∀ b, p = b ∨ q = !b := by decide
  simp +contextual only [eq_iff_bits (h.1 u j) (h.1 u' c), h.2 u j _ hj, h.2 u' c _ hc]
  exact ⟨fun H b k hk => (same _ _).1 (H k hk) b, fun H k hk => (same _ _).2 (H · k hk)⟩

theorem word_eq_iff (h : HoldsWords w val v) (u : ℕ) {j c : ℕ} (hj : j < 40) (hc : c < 2 ^ w) :
    val u j = c ↔
      ∀ (_ : Bool), ∀ k < w, v (bitVar w u j k) = c.testBit k ∨ v (bitVar w u j k) = c.testBit k := by
  simp +contextual [eq_iff_bits (h.1 u j) hc, h.2 u j _ hj]

theorem equation_iff (h : HoldsWords w val v) (u : ℕ) {q : Equation} (hq : q.Ok w) :
    q.Holds val u ↔ ∀ b : Bool, ∀ k < w,
      v (literals w u q b k).1.2 = (literals w u q b k).1.1 ∨
        v (literals w u q b k).2.2 = (literals w u q b k).2.1 := by
  obtain ⟨_, number, _⟩ := hq
  unfold Equation.Holds literals
  split_ifs
  · exact word_eq_iff h u (by omega) number
  · exact words_eq_iff h u u (by omega) (by omega)
  · exact words_eq_iff h (u + 1) u (by omega) (by omega)
  · exact word_eq_iff h (u + 1) (by omega) number

theorem bitVar_eq (w u s j k : ℕ) :
    4 * ((u * 8 + s) * (5 * w) + (j * w + k)) + 1 = bitVar w u (5 * s + j) k := by
  unfold bitVar; ring

theorem record_iff (h : HoldsWords w val v) (u u' : ℕ) {s : ℕ} (hs : s < 4) :
    (∀ k < 5 * w,
      v (4 * ((u * 8 + s) * (5 * w) + k) + 1) = v (4 * ((u' * 8 + 0) * (5 * w) + k) + 1)) ↔
    ∀ j < 5, val u (5 * s + j) = val u' j := by
  have bit (u) {s j k} (hs : s < 4) (hj : j < 5) (hk : k < w) :
      v (4 * ((u * 8 + s) * (5 * w) + (j * w + k)) + 1) = (val u (5 * s + j)).testBit k := by
    rw [bitVar_eq, h.2 _ _ _ (by omega) hk]
  refine ⟨fun bits j hj => (eq_iff_bits (h.1 _ _) (h.1 _ _)).2 fun k hk => ?_, fun words k hk => ?_⟩
  · rw [← bit u hs hj hk, bits _ (by nlinarith), bit u' four_pos hj hk, mul_zero, zero_add]
  · have word : k / w < 5 := Nat.div_lt_of_lt_mul (by omega)
    have place : k % w < w := Nat.mod_lt _ (by omega)
    rw [← Nat.div_add_mod' k w, bit u hs word place, bit u' four_pos word place, words _ word,
      mul_zero, zero_add]

/-- The network's condition says that every record that is read has been written. -/
theorem lookup_iff (h : HoldsWords w val v) (m : ℕ) :
    Lookup (m + 2) (5 * w) (fun z => v (attach (5 * w) z)) ↔
    ∀ u < 2 ^ m, ∀ s < 3, ∃ u' < 2 ^ m, ∀ j < 5, val u (5 * (s + 1) + j) = val u' j := by
  have : 2 ^ (m + 2) = 2 ^ m * 4 := pow_add 2 m 2
  constructor
  · intro H u hu s hs
    obtain ⟨j, hj, H⟩ := H (4 * u + (s + 1)) (by omega)
    refine ⟨j / 4, by omega, (record_iff h u (j / 4) (by omega)).1 fun k hk => ?_⟩
    have same : v (attach _ _) = v (attach _ _) := H k hk
    rwa [attach_output _ hk, attach_input _ hk, show (4 * u + (s + 1)) / 4 = u by omega,
      show (4 * u + (s + 1)) % 4 = s + 1 by omega] at same
  · intro H i hi
    have : ∃ u' < 2 ^ m, ∀ j < 5, val (i / 4) (5 * (i % 4) + j) = val u' j := by
      by_cases h0 : i % 4 = 0
      · exact ⟨i / 4, by omega, fun j _ => by rw [h0, Nat.mul_zero, Nat.zero_add]⟩
      · have := H (i / 4) (by omega) (i % 4 - 1) (by omega)
        rwa [show i % 4 - 1 + 1 = i % 4 by omega] at this
    obtain ⟨u', hu, H'⟩ := this
    refine ⟨4 * u', by omega, fun k hk => ?_⟩
    show v (attach _ _) = v (attach _ _)
    rw [attach_output _ hk, attach_input _ hk, show 4 * u' / 4 = u' by omega]
    exact (record_iff h (i / 4) u' (by omega)).2 H' k hk

end SatTimeSpace.Formula
