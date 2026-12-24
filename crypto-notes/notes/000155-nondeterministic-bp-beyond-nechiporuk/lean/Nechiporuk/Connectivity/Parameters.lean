import Nechiporuk.Connectivity.Routing

/-!
# The choice of parameters in Theorem 8.2
-/

noncomputable section

namespace Nechiporuk.Connectivity

open Real

/-! ## Part (a) -/

variable {K L V : Type} [Field K] [Field L] [Fintype V] [DecidableEq V] {s t : V} {g : BooleanFunction (V × V)}

/-- Behrend's set in the cube of dimension `n` and side 2ⁿ has 2^(n² - 3n - 1) points. The graph then has about 2^(n²)
vertices. -/
theorem DetectsPaths.two_pow_le_AP (h : DetectsPaths L s t g) (ne : s ≠ t) {n : ℕ} (hn : 4 ≤ n)
    (room : 2 ^ (n + 2) ^ 2 ≤ Fintype.card V) : (2 : ℝ) ^ (5 / 2 * n ^ 2 - 3 / 2 * n - 4 : ℝ) ≤ AP K g := by
  obtain ⟨m, hm⟩ : ∃ m, n * n = 3 * n + 4 + m := Nat.exists_eq_add_of_le (by nlinarith)
  have small : n + 1 ≤ 2 ^ n := n.lt_two_pow_self
  obtain ⟨α, free⟩ := exists_progressionFree (n := n) (D := 2 ^ n) (q := 2 ^ (m + 3)) (by positivity) <|
    calc _ < 2 ^ (n + 1) * (2 ^ n) ^ 2 * 2 ^ (m + 3) := by gcongr; omega
      _ = (2 ^ n) ^ n := by rw [← pow_mul 2 n n, hm]; ring
  have fits : Fintype.card (Routing.Vertex n (ZMod (2 * 2 ^ n))) ≤ 2 ^ (n + 2) ^ 2 :=
    calc _ ≤ 2 ^ (2 * n + 2) * ((2 * 2 ^ n) ^ n * (2 * 2 ^ n * 2)) := by
          rw [Routing.card_vertex, ZMod.card]; gcongr; exact Nat.lt_two_pow_self.le
      _ = _ := by simp only [← pow_succ', ← pow_succ, ← pow_mul, ← pow_add]; congr 1; ring
  obtain ⟨e, rfl, rfl⟩ := exists_embedding (s' := Routing.start α 0) (t' := Routing.start α (2 ^ (m + 3)))
    (fun same => (Nat.two_pow_pos _).ne (free.injOn (Nat.zero_le _) Set.self_mem_Iic (congrArg (·.position) same))) ne
    (fits.trans room)
  refine le_trans ?_ <| (Routing.le_AP (K := K) free (h.pad e)).trans <| Nat.cast_le.2 <|
    IsSubfunction.AP_le ⟨_, isSubstitution_pad e, fun _ => Iff.rfl⟩ K
  -- It remains to compute. The number of blocks is R².
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = 2 ^ ((n + 1) * n / 2 : ℝ) := ⟨_, rfl⟩
  have R1 : 1 ≤ R := hR ▸ one_le_rpow one_le_two (by positivity)
  have blocks : (Fintype.card (ZMod (2 * 2 ^ n)) : ℝ) ^ n = R ^ 2 := by
    rw [ZMod.card, ← pow_succ', hR, ← rpow_natCast _ 2, ← rpow_mul zero_le_two, Nat.cast_pow, ← pow_mul, ← rpow_natCast]
    norm_num
  have large : 1 ≤ 2 ^ m * R := one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) R1
  calc _ = R ^ 2 * (2 ^ m * R) := by
        have : (n : ℝ) * n = 3 * n + 4 + m := by exact_mod_cast hm
        simp only [hR, sq, ← rpow_natCast 2 m, ← rpow_add two_pos]
        congr 1
        linarith
    _ ≤ R ^ 2 * (0.27 * (2 ^ m * 2 ^ 3 * R) - 1) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg R)
    _ = _ := by
      rw [blocks, edgesNeeded, sqrt_sq (by linarith), ← pow_add, Nat.cast_pow, Nat.cast_ofNat]
      congr 2
      field_simp

/-- **Theorem 8.2(a)**, for every function that detects paths. -/
theorem DetectsPaths.le_AP (h : DetectsPaths L s t g) (ne : s ≠ t) (large : 6 ≤ √(logb 2 (Fintype.card V))) :
    (Fintype.card V : ℝ) ^ (5 / 2 : ℝ) / 2 ^ (17 * √(logb 2 (Fintype.card V))) ≤ AP K g := by
  have one : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos_iff.2 ⟨s⟩
  have card : (Fintype.card V : ℝ) = 2 ^ (√(logb 2 (Fintype.card V)) ^ 2) := by
    rw [sq_sqrt (logb_nonneg one_lt_two one), two_rpow_logb (by linarith)]
  generalize √(logb 2 (Fintype.card V)) = z at large card ⊢
  obtain ⟨n, hn, below, above⟩ : ∃ n : ℕ, 4 ≤ n ∧ n ≤ z - 2 ∧ z - 2 < n + 1 :=
    ⟨⌊z - 2⌋₊, Nat.le_floor (by push_cast; linarith), Nat.floor_le (by linarith), Nat.lt_floor_add_one _⟩
  refine le_trans ?_ (h.two_pow_le_AP ne hn ((Nat.cast_le (α := ℝ)).1 ?_))
  · rw [card, ← rpow_mul zero_le_two, ← rpow_sub two_pos]
    have : (z - 3) ^ 2 ≤ (n : ℝ) ^ 2 := by gcongr <;> linarith
    exact rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  · rw [card, Nat.cast_pow, ← rpow_natCast]
    push_cast
    exact rpow_le_rpow_of_exponent_le one_le_two (by gcongr; linarith)

/-! ## Parts (b) and (c) -/

/-- If each of Ω(k) blocks learns Ω(k²) bits from O(k) inputs, then the bound is Ω(k^(5/2)). -/
theorem five_halves_le {k w : ℕ} (large : 100 ≤ w) (hk : k ≤ 9 * w) {β r : ℝ} (bits : w ^ 2 / 2 ≤ β) (r0 : 0 < r)
    (inputs : r ≤ 4 * w) : 1 / 5000 * (k : ℝ) ^ (5 / 2 : ℝ) ≤ w * edgesNeeded β r := by
  obtain ⟨z, z10, hw⟩ : ∃ z : ℝ, 10 ≤ z ∧ w = z ^ 2 :=
    ⟨√w, le_sqrt_of_sq_le (by exact_mod_cast large), (sq_sqrt w.cast_nonneg).symm⟩
  have z0 : 0 < z := by linarith
  have root_k : √k ≤ 3 * z := sqrt_le_iff.2 ⟨by linarith, by linarith [show (k : ℝ) ≤ 9 * w by exact_mod_cast hk]⟩
  have root_r : √r ≤ 2 * z := sqrt_le_iff.2 ⟨by linarith, by linarith⟩
  have cube : (10 : ℝ) ^ 3 ≤ z ^ 3 := by gcongr
  have β0 : 0 ≤ β := le_trans (by positivity) bits
  rw [hw] at bits ⊢
  calc _ = 1 / 5000 * √k ^ 5 := by rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul k.cast_nonneg]; norm_num
    _ ≤ 1 / 5000 * (3 * z) ^ 5 := by gcongr
    _ = z ^ 2 * (243 / 5000 * z ^ 3) := by ring
    _ ≤ z ^ 2 * (0.27 * z ^ 3 / 4 - 1) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg z)
    _ = z ^ 2 * (0.27 * ((z ^ 2) ^ 2 / 2) / (2 * z) - 1) := by congr 2; field_simp; norm_num
    _ ≤ _ := by unfold edgesNeeded; gcongr

end Nechiporuk.Connectivity
