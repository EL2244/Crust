import SignatureFloors.LevelInstances
import SignatureFloors.AdaptiveLengthStatement
/-! # Non-vacuity of `AdaptiveLengthFloor` (witness: the subset tree) -/
noncomputable section
namespace PlainSigFloors

/-- For every c > 0, all hypotheses of `AdaptiveLengthFloor`, with the lower bound on l at least B. -/
def InstAdaptiveLength : Prop := ∀ c B : ℕ, 0 < c →
  ∃ (X Y M R0 R SK PK S : Type) (_ : Fintype X) (_ : Fintype Y) (_ : Fintype M) (_ : Nonempty M)
    (_ : Fintype R0) (_ : Fintype R) (sc : Scheme X Y M R0 R SK PK S) (S0 : Finset S)
    (Q0 q v qs l : ℕ) (lam : ℝ),
    sc.Joint Q0 q v ∧ sc.Ans q ∧
    (∀ r0 f m r, (sc.Sign (sc.sk r0 f) m r).run f ∈ S0) ∧ S0.card ≤ 2 ^ (l + 1) ∧
    2 ≤ q ∧ 1 ≤ qs ∧ 1 / 2 ≤ sc.alpha ∧ lam ≤ q ∧ c * Real.logb 2 q ≤ lam ∧
    (2 : ℝ) ^ lam ≤ Fintype.card M ∧
    (∀ (A : PK → Early X Y M S) (N T : ℕ), N ≤ qs → 1 ≤ T → (∀ k, (A k).Plain ∧ (A k).Calls N T) →
      sc.adv A ≤ (N + T) / 2 ^ lam) ∧
    B + 6 * v * Real.logb 2 q ≤ 1 / c * lam ^ 2 * Real.logb 2 (min (qs : ℝ) (2 ^ (lam / 16)) / ((1 + Q0) * q ^ c))
      / Real.logb 2 q ^ 2 - c

theorem instAdaptiveLength : InstAdaptiveLength := by
  intro c B hc
  obtain ⟨e, he⟩ : ∃ e, e = 36 * c * (B + c + 72) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = 16 * (6 * c + 6 + e) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = 2 * (m + 3) := ⟨_, rfl⟩
  obtain ⟨l1, l2, l3, -, l5⟩ := lv_num m w hw
  obtain ⟨X, Y, R0, R, SK, PK, S, i1, i2, i3, i4, -, i6, sc, Q0, qS, a1, a2, a3, a4, a5, ⟨-, a6⟩, a7⟩ :=
    lv_fam (Fin (w ^ m + 1)) (m + 3) w (by omega) hw.ge
  have M1 : (m : ℝ) = 16 * (6 * c + 6 + e) := by rw [hm]; push_cast; ring
  have E1 : (e : ℝ) = 36 * c * (B + c + 72) := by rw [he]; push_cast; ring
  have e0 : (0 : ℝ) ≤ e := by positivity
  have W : (2 : ℝ) ≤ w := by exact_mod_cast (by omega : 2 ≤ w)
  have C : (0 : ℝ) < c := by exact_mod_cast hc
  have lq : Real.logb 2 ((w ^ 6 : ℕ) : ℝ) = 6 * Real.logb 2 w := by
    rw [Nat.cast_pow, Real.logb_pow]; norm_num
  refine ⟨X, Y, _, R0, R, SK, PK, S, i1, i2, inferInstance, inferInstance, i3, i4, sc, Finset.univ, Q0,
    w ^ 6, _, w ^ (m + 3), Fintype.card S, m * Real.logb 2 w, a1.joint le_rfl a2 le_rfl,
    fun _ _ _ _ _ _ _ => (Finset.card_le_univ _).trans a6,
    fun _ _ _ _ => Finset.mem_univ _,
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (Nat.le_succ _)),
    by omega, Nat.one_le_pow _ _ (by omega), by rw [a5]; norm_num, ?_, by rw [lq, M1]; nlinarith, ?_,
    fun A N T hN hT hA => ?_, ?_⟩
  · push_cast; exact l2.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  · rw [l3, Fintype.card_fin]; push_cast; linarith
  · rw [l3]
    exact (((a7 _ T hN).2 A fun k => (hA k).2).trans (l5 T hT)).trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity))
  · have e2 : (m : ℝ) * Real.logb 2 w / 16 = ((6 * c + 6 + e : ℕ) : ℝ) * Real.logb 2 w := by
      rw [M1]; push_cast; ring
    have := lv_log (c := c) (e := e) (m := m) (by omega : 2 ≤ w) a3 rfl (by omega)
    rw [e2, l3, lq]
    generalize Real.logb 2 (min _ _ / _) = x at *
    generalize Real.logb 2 w = L at *
    have m1 : (96 : ℝ) ≤ m := by linarith
    have m2 : 1 ≤ (m : ℝ) ^ 2 * L := by nlinarith
    have m3 : (((m + 3) * (m + 3 + 1) : ℕ) : ℝ) ≤ 2 * m ^ 2 := by push_cast; nlinarith
    rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
    calc _ ≤ ((B : ℝ) + c + 72) * (m ^ 2 * L) * (6 * L) ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          nlinarith [mul_le_mul_of_nonneg_left m2 (show (0 : ℝ) ≤ B + c by positivity),
            mul_le_mul_of_nonneg_right m3 (show 0 ≤ L by linarith)]
      _ = 1 / c * (m * L) ^ 2 * (e * L) := by rw [E1]; field_simp; ring
      _ ≤ _ := by gcongr

example (B : ℕ) : AdaptiveLengthFloor → ∃ l : ℕ, (B : ℝ) ≤ l := fun ⟨c, c0, H⟩ =>
  let ⟨X, Y, M, R0, R, SK, PK, S, _, _, _, _, _, _, sc, S0, Q0, q, v, qs, l, lam,
    a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := instAdaptiveLength c B c0
  ⟨l, by linarith [H X Y M R0 R SK PK S sc S0 Q0 q v qs l lam a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11]⟩

/-- (Ans) restricts the answers only: it holds for every scheme whose answers have at most a bits. -/
theorem ans_of_card {X Y M R0 R SK PK S : Type} [Fintype Y] [Fintype R0] [Fintype R]
    (sc : Scheme X Y M R0 R SK PK S) {a : ℕ} (h : Fintype.card Y ≤ 2 ^ a) : sc.Ans a :=
  fun _ _ _ _ _ _ _ => (Finset.card_le_univ _).trans h

/-- All hypotheses of `PolyAdaptive` at arbitrarily large lam, with v ≤ lam^2. -/
def InstPolyAdaptive : Prop := ∀ lam0 : ℝ,
  ∃ (X Y M R0 R SK PK S : Type) (_ : Fintype X) (_ : Fintype Y) (_ : Fintype M) (_ : Nonempty M)
    (_ : Fintype R0) (_ : Fintype R) (_ : Fintype S) (sc : Scheme X Y M R0 R SK PK S)
    (Q0 q v qs : ℕ) (lam : ℝ),
    lam0 ≤ lam ∧ PolyRange 6 1 lam Q0 q qs M ∧ sc.Joint Q0 q v ∧ sc.Ans q ∧ sc.alpha = 1 ∧
    HasLevel sc.euf lam qs ∧ v ≤ lam ^ 2

theorem instPolyAdaptive : InstPolyAdaptive := by
  intro lam0
  obtain ⟨m0, hm0⟩ := exists_nat_ge lam0
  obtain ⟨m, hm1, hm2⟩ : ∃ m : ℕ, m0 ≤ m ∧ 5 ≤ m := ⟨m0 + 5, by omega, by omega⟩
  obtain ⟨w, hw⟩ : ∃ w, w = 2 * (m + 3) := ⟨_, rfl⟩
  obtain ⟨l1, -, l3, l4, l5⟩ := lv_num m w hw
  obtain ⟨X, Y, R0, R, SK, PK, S, i1, i2, i3, i4, -, i6, sc, Q0, qS, a1, a2, a3, -, a5, ⟨-, a6⟩, a7⟩ :=
    lv_fam (Fin (w ^ m + 1)) (m + 3) w (by omega) hw.ge
  have M1 : (m0 : ℝ) ≤ m := by exact_mod_cast hm1
  have M2 : (5 : ℝ) ≤ m := by exact_mod_cast hm2
  have W : (w : ℝ) = 2 * (m + 3) := by rw [hw]; push_cast; ring
  have l6 : 4 ≤ Real.logb 2 w := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]; norm_num; linarith
  have wl : (w : ℝ) ≤ m * Real.logb 2 w := by nlinarith
  have w6 : (w : ℝ) ^ 6 ≤ (m * Real.logb 2 w) ^ 6 := by gcongr
  refine ⟨X, Y, _, R0, R, SK, PK, S, i1, i2, inferInstance, inferInstance, i3, i4, i6, sc, Q0, w ^ 6, _,
    w ^ (m + 3), m * Real.logb 2 w, by linarith, ⟨le_trans ?_ w6, by exact_mod_cast w6, ?_, ?_⟩,
    a1.joint le_rfl a2 le_rfl, ans_of_card sc a6, a5, fun B T hT hB => ?_, l4.trans (by gcongr)⟩
  · exact_mod_cast (by omega : Q0 ≤ w ^ 6)
  · rw [one_mul, l3]; push_cast; exact pow_le_pow_right₀ (by linarith) (by omega)
  · rw [l3, Fintype.card_fin]; push_cast; linarith
  · rw [← sc.adv_early, l3]
    exact ((a7 _ T le_rfl).2 _ fun k => ((B k).early_ok _ _ _ (hB k) le_rfl).2).trans (l5 T hT)

example (H : PolyAdaptive) : True := by
  obtain ⟨_, l0, _, H⟩ := H 6 1 one_pos
  obtain ⟨X, Y, M, R0, R, SK, PK, S, _, _, _, _, _, _, _, sc, Q0, q, v, qs, lam, a1, a2, a3, a4, a5, a6, -⟩ :=
    instPolyAdaptive l0
  have := H X Y M R0 R SK PK S sc Finset.univ Q0 q v qs (Fintype.card S) lam a1 a2 a3 a4
    (by rw [a5]; norm_num) a6 (fun _ _ _ _ => Finset.mem_univ _)
    (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (Nat.le_succ _)))
  trivial
end PlainSigFloors
#print axioms PlainSigFloors.instAdaptiveLength
#print axioms PlainSigFloors.instPolyAdaptive
