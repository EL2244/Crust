import OneWayToHiding.Statements
import OneWayToHiding.Line.Programs
import OneWayToHiding.Walk.Extractors

/-! # The walk without quantum random-access memory (Corollary 11.4)

We take r about √(lg n) in the recursion, and k about lg h. No effort is made to keep the constant in the exponent small. -/

noncomputable section
namespace OneWayToHiding
open Matrix Shared.Quantum Function
variable {a b h n k r : ℕ} {A : Attacker a b}

namespace Line

theorem flagMirror_unitary_involution : IsUnitary flagMirror ∧ flagMirror * flagMirror = 1 := by
  constructor
  · exact isIsometry_controlled
      (by rintro (_ | _); exacts [isIsometry_basisMap fun _ _ => Bool.not_inj, IsIsometry.neg isUnitary_one])
  · rw [flagMirror, controlled_mul, ← controlled_one]
    congr 1; funext inactive
    cases inactive <;> simp [basisMap_mul_basisMap, show not ∘ not = id from funext Bool.not_not]

theorem gates_of_no_memory (B : Blocks A h n) (fits : A.Fits 0 h n) (plain : A.circuit.memory = 0) :
    ∃ u, ∀ i, ∀ o ∈ B.block i, ∃ g, o = .gate g ∧ g.gate ∈ reflectionGates u :=
  fits.gates.imp fun u ⟨others, empty, gates⟩ i o ho => by
    obtain ⟨hers, ⟨g, rfl⟩ | ⟨m, rfl⟩⟩ := B.mem_block i o ho
    · exact ⟨g, rfl, (gates g hers).resolve_right fun mem => (List.length_pos_of_mem mem).not_ge empty⟩
    · exact (Circuit.no_access_of_memory plain m hers).elim

/-- Both extractors, at the cost of a buffer of 2^(k + r² + O(r)) qubits for every 2^(r²) steps. -/
theorem exists_programs (B : Blocks A h n) (fits : A.Fits 0 h n) (plain : A.circuit.memory = 0) (hk : h < 2 ^ k)
    (hr : n ≤ 2 ^ (r * r)) (t : ℕ) :
    ∃ K : B.Programs t, K.Uses ⟨h, h, h⟩ (6 * (t / 2 ^ (r * r) + 1) * overhead (k + r * r + 8 * r + 35) : ℕ) 0 := by
  obtain ⟨u, gates⟩ := gates_of_no_memory B fits plain
  obtain ⟨code, apart, flag, zero⟩ := exists_code (7 + r * (r + 1))
  have width := fits.width
  have pos : 0 < h := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt fits.cost)
  have := B.pos
  have short : Short (32 * 2 ^ (r * r)) (span n) := fun x ⟨_, _⟩ y ⟨_, _⟩ => by generalize 2 ^ (r * r) = L at *; omega
  replace apart := apart _ ((pow_add 2 5 _).ge.trans (Nat.pow_le_pow_right two_pos (by rw [mul_add]; omega))) _ short
  -- The walk with any mirror, and the step that fetches the input.
  have steps {M : Op (Bool × Bool)} (unitary : IsUnitary M) (square : M * M = 1) :=
    have edges := one_edge (mirrors := [M, release n]) (m := k + r + 15)
      (by simpa using ⟨unitary, IsIsometry.kronecker (isUnitary_reflection _) isUnitary_one⟩)
      ((optional_repertoire A u (by omega) hk.le).mono subset_rfl (by omega)) (by omega)
      (hk.le.trans (Nat.pow_le_pow_right two_pos (by omega))) (by simp)
    exists_prepares B (walk_on_line (r := r) edges (by omega) t) (suits_edge B gates square) (by simp) short apart zero
  have fetches := walk_on_line (r := r) (one_edge (mirrors := []) (m := k + r + 15) (by simp)
    ((optional_copies (a := a) (b := b) (G := A.Qubit ⊕ Option (Fin a)) (by omega) (by omega) hk.le).mono subset_rfl (by omega))
    (by omega) (hk.le.trans (Nat.pow_le_pow_right two_pos (by omega))) (by simp)) (by omega) 1
  rw [show k + r * r + 8 * r + 35 = k + r + 15 + 10 + 9 + r * (r + 7) + 1 by ring]
  generalize k + r + 15 + 10 + 9 + r * (r + 7) = m at steps fetches ⊢
  -- The two programs.
  let R := a + 1 + (7 + r * (r + 1) + 2) + room (m + 1)
  have rooms := room_mono m.le_succ
  obtain ⟨U, cheap, prepares⟩ := steps flagMirror_unitary_involution.1 flagMirror_unitary_involution.2
  obtain ⟨detect, cost, memory, detects⟩ := exists_detect B (R := R) cheap prepares apart flag (add_le_add (by simp) rooms)
  choose V cheap' prepares' using fun u =>
    steps (M := lingeringMirror u) (IsIsometry.kronecker (isUnitary_reflection u) isUnitary_one) (lingeringMirror_mul_self u)
  choose find cost' memory' finds using fun u =>
    exists_find B (R := R) (cheap' u) (prepares' u) fetches (by simp) short apart le_rfl
  -- Their costs.
  have := overhead_succ m
  have : 0 < room (m + 1) := by unfold room; positivity
  have := Nat.mul_le_mul_right (overhead m) (Nat.div_le_self 1 (2 ^ (r * r)))
  have := Nat.mul_le_mul_left (t / 2 ^ (r * r)) (overhead_mono (Nat.le_add_right m 1))
  refine ⟨⟨Fin R, detect, find, detects, finds⟩, ⟨Nat.cast_le.2 (cost.trans ?_), memory⟩,
    fun u => ⟨Nat.cast_le.2 ((cost' u).trans ?_), memory' u⟩⟩ <;>
    simp only [mul_assoc, add_mul, Nat.succ_eq_add_one] at rooms ⊢ <;> omega

/-- That cost is (t + n) h² 2^O(r). -/
theorem cost_le (hk : 2 ^ k ≤ 2 * h) (hr : 2 ^ (r * r) ≤ n * 2 ^ (2 * r)) (t : ℕ) :
    6 * (t / 2 ^ (r * r) + 1) * overhead (k + r * r + 8 * r + 35) ≤ (t + n) * h ^ 2 * 2 ^ (16 * r + 68) := by
  have time : (t / 2 ^ (r * r) + 1) * 2 ^ (r * r) ≤ (t + n) * 2 ^ (2 * r) := by
    rw [Nat.succ_mul, add_mul]
    exact add_le_add ((Nat.div_mul_le_self ..).trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))) hr
  have cube : (k + 1) ^ 3 ≤ 27 * 2 ^ k :=
    calc (k + 1) ^ 3 ≤ (3 * 2 ^ (k / 3)) ^ 3 := Nat.pow_le_pow_left (by have := @Nat.lt_two_pow_self (k / 3); omega) 3
      _ = 27 * 2 ^ (k / 3 * 3) := by rw [mul_pow, ← pow_mul]; rfl
      _ ≤ 27 * 2 ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (Nat.div_mul_le_self ..))
  have bits : k + r * r + 8 * r + 35 ≤ (k + 1) * (35 * (2 ^ r) ^ 2) :=
    calc k + r * r + 8 * r + 35 ≤ (k + 1) * (35 * (r + 1) ^ 2) := by ring_nf; omega
      _ ≤ _ := by gcongr; exact Nat.lt_two_pow_self
  have logs : (k + r * r + 8 * r + 35) ^ 3 ≤ 27 * (2 * h) * (35 * (2 ^ r) ^ 2) ^ 3 :=
    (Nat.pow_le_pow_left bits 3).trans ((mul_pow ..).trans_le (Nat.mul_le_mul_right _ (by omega)))
  calc 6 * (t / 2 ^ (r * r) + 1) * overhead (k + r * r + 8 * r + 35)
      = (t / 2 ^ (r * r) + 1) * 2 ^ (r * r) * (k + r * r + 8 * r + 35) ^ 3 * 2 ^ k * (192 * 2 ^ (8 * r + 35)) := by
        generalize t / 2 ^ (r * r) + 1 = runs; unfold overhead room; ring
    _ ≤ (t + n) * 2 ^ (2 * r) * (27 * (2 * h) * (35 * (2 ^ r) ^ 2) ^ 3) * (2 * h) * (192 * 2 ^ (8 * r + 35)) := by
        gcongr ?_ * ?_ * ?_ * _
    _ = (t + n) * h ^ 2 * 2 ^ (16 * r) * (27 * 4 * 35 ^ 3 * 192 * 2 ^ 35) := by ring
    _ ≤ (t + n) * h ^ 2 * 2 ^ (16 * r) * 2 ^ 68 := Nat.mul_le_mul_left _ (by norm_num)
    _ = (t + n) * h ^ 2 * 2 ^ (16 * r + 68) := by ring

theorem exists_levels (large : 2 ≤ n) :
    ∃ r : ℕ, n ≤ 2 ^ (r * r) ∧ 2 ^ (r * r) ≤ n * 2 ^ (2 * r) ∧ ((16 * r + 68 : ℕ) : ℝ) ≤ 100 * √(Real.logb 2 n) := by
  have above := Nat.lt_pow_succ_log_self one_lt_two n
  have below := Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
  have real : Nat.log 2 n ≤ Real.logb 2 n := mod_cast Real.natLog_le_logb n 2
  have one : 1 ≤ Nat.log 2 n := Nat.log_pos one_lt_two large
  generalize Nat.log 2 n = l at *
  have root (x : ℕ) (le : x * x ≤ l) : (x : ℝ) ≤ √(Real.logb 2 n) :=
    Real.le_sqrt_of_sq_le (le_trans (by rw [sq]; exact_mod_cast le) real)
  refine ⟨l.sqrt + 1, above.le.trans (Nat.pow_le_pow_right two_pos l.lt_succ_sqrt), ?_, ?_⟩
  · refine le_trans ?_ (Nat.mul_le_mul_right _ below)
    rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by linarith [l.sqrt_le])
  · have first := root 1 one
    push_cast at first ⊢
    linarith [root _ l.sqrt_le]

end Line

theorem without_memory : WithoutMemory := by
  refine ⟨100, fun a b A h n l fits plain large le => ?_⟩
  intro cost
  have real (t : ℕ) {e : ℕ} (small : e ≤ 100 * √(Real.logb 2 n)) : (((t + n) * h ^ 2 * 2 ^ e : ℕ) : ℝ) ≤ cost t := by
    push_cast
    exact mul_le_mul_of_nonneg_left
      ((Real.rpow_natCast 2 e).ge.trans (Real.rpow_le_rpow_of_exponent_le one_le_two small)) (by positivity)
  obtain ⟨B⟩ := fits.nonempty_blocks
  obtain ⟨r, above, below, exponent⟩ := Line.exists_levels (n := n) (by omega)
  have pos : 0 < h := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt fits.cost)
  have programs (t : ℕ) : ∃ K : B.Programs t, K.Uses ⟨h, h, h⟩ (cost t) 0 := by
    obtain ⟨K, detect, find⟩ := Line.exists_programs B fits plain (Nat.lt_pow_succ_log_self one_lt_two h) above t
    have bound := Line.cost_le (h := h) (k := (Nat.log 2 h).succ)
      (by have := Nat.pow_log_le_self 2 pos.ne'; rw [Nat.pow_succ]; omega) below t
    replace bound := (Nat.cast_le.2 bound).trans (real t exponent)
    exact ⟨K, ⟨detect.1.trans bound, detect.2⟩, fun u => ⟨(find u).1.trans bound, (find u).2⟩⟩
  choose K uses using programs
  exact ⟨⟨fun t => (K t).detector, fun t => ⟨(uses t).detector, (K t).falseAlarms⟩, Blocks.detector_loss K large⟩,
    fun t => (K t).finder l, fun t => (uses t).finder l, Blocks.finder_loss K le⟩

end OneWayToHiding
