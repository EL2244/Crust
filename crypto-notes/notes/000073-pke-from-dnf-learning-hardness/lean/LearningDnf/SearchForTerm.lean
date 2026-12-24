import LearningDnf.Equations
import LearningDnf.SearchForTerm.Consistency
import LearningDnf.SearchForTerm.ShortKey

/-! # The hint problem is hard: arbitrary points, by searching for a term (Section 9.2)

A solver for the hint problem with 2^u secret bits could search through almost u²/Δ bits, given a generator of size 2^Δ
(`hint_of_counting`). Draws provide such a generator with Δ = O(m) (`short_key`). A term has O(m²) bits, and finding out
whether one fits the examples would tell true labels from coin tosses (`counting_terms_is_hard`). So u has to be a little
above m^(3/2). -/

noncomputable section
namespace LearningDnf
open Pke Filter SearchForTerm

/-- **Proposition 9.4.** -/
theorem hint_of_draws {γ γ' : ℝ} (h : Draws γ') (one_lt : 1 < γ) (γ_lt : γ < 2 / 3 * γ') : Hint γ := by
  obtain ⟨C, C_pos, hint⟩ := hint_of_counting
  have γ'_pos : 0 < γ' := by linarith
  -- The formulas have 2^m variables, where m = u^θ and θ is just below 2/3.
  obtain ⟨θ, above, θ_lt⟩ := exists_between (max_lt (by norm_num : (1 / 2 : ℝ) < 2 / 3) ((div_lt_iff₀ γ'_pos).2 γ_lt))
  obtain ⟨half_lt, above⟩ := max_lt_iff.1 above
  rw [div_lt_iff₀ γ'_pos] at above
  obtain ⟨m, m_up, m_low⟩ : ∃ m, UpExp m θ ∧ LowExp m θ := ⟨_, upExp_floor_rpow (by linarith), lowExp_floor_rpow (by linarith)⟩
  obtain ⟨L, hL⟩ : ∃ L : ℕ → ℕ, ∀ u : ℕ, ⌊(u : ℝ) ^ γ⌋₊ = L u := ⟨_, fun _ => rfl⟩
  have L_up : UpExp L γ := by simpa only [hL] using upExp_floor_rpow (β := γ) (by linarith)
  have L_low : LowExp L γ := by simpa only [hL] using lowExp_floor_rpow (β := γ) (by linarith)
  -- A pointer has u/C bits and holds g names, so a term takes k pointers.
  have ρ_low : LowExp (fun u => u / C) 1 := LowExp.id.div_const one_pos C_pos
  have g_low : LowExp (fun u => u / C / (m u + 2)) (1 - θ) := by growth
  obtain ⟨k, k_up, room⟩ : ∃ k, UpExp k (2 * θ - 1) ∧ ∀ᶠ u in atTop, 4 * m u < k u * (u / C / (m u + 2)) :=
    ⟨fun u => 4 * m u / (u / C / (m u + 2)) + 1, (((m_up.const_mul 4).div g_low).mono (by linarith)).add_const (by linarith) 1,
      g_low.eventually_pos.mono fun u pos => (Nat.lt_mul_div_succ _ pos).trans_eq (mul_comm ..)⟩
  -- The key, the system and k are polynomial in u, so l is logarithmic.
  obtain ⟨l, l_up, hl⟩ : ∃ l, UpExp l 0 ∧ ∀ u, 8 * (C * L u + (C * L u + 2)) * (4 * m u + 1) * (m u + 2) +
      4 * (u / C * k u + (k u + 3 + 2) + 1) + 2 * (C * L u) ≤ 2 ^ l u := by
    refine ⟨fun u => Nat.clog 2 _, ?_, fun u => Nat.le_pow_clog one_lt_two _⟩
    growth
  have needed : UpExp (fun u => 2 * (C * L u) + m u + u / C + k u + 6) γ := by growth
  have available := (lowExp_floor_rpow γ'_pos.le).comp m_low γ'_pos (by linarith)
  have short : ∀ᶠ u in atTop, 2 * l u + Nat.clog 2 u ≤ m u := by growth
  have long : ∀ᶠ u in atTop, 3 * m u + 5 ≤ u / C := by growth
  have fits : ∀ᶠ u in atTop, C * (k u * (l u ^ 2 * ((2 * m u + 4) * 20))) ≤ u := by growth
  filter_upwards [(m_low.tendsto (by linarith)).eventually h, needed.eventually_le available (by linarith),
    room, short, long, fits, UpExp.id.eventually_le L_low one_lt, eventually_gt_atTop 0]
    with u draw level room short long fits u_le u_pos
  obtain ⟨d⟩ := draw
  specialize hl u
  have key_le : 4 ^ l u * u ≤ 2 ^ m u :=
    (mul_le_pow_add (pow_mul 2 2 _).ge (Nat.le_pow_clog one_lt_two u)).trans (Nat.pow_le_pow_right two_pos short)
  have le_key : 2 ^ l u ≤ 4 ^ l u * u := (Nat.pow_le_pow_left (by decide) _).trans (Nat.le_mul_of_pos_right _ u_pos)
  have generator := short_key (ℓ := C * L u) d (by omega) (by omega) key_le
  have counting := counting_terms_is_hard (S := C * L u) d room.le (Nat.mul_div_le ..) rfl (by omega) long (by omega) (by omega)
  rw [hL]
  exact hint generator counting (Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt room)) (by omega) (by omega) u_pos u_le
    (le_trans (by omega) (Nat.le_mul_of_pos_right _ u_pos)) (key_le.trans (Nat.pow_le_pow_right two_pos (by omega))) fits

end LearningDnf
