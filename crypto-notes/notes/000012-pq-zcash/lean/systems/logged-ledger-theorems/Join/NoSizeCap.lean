import Join.SealTop
/-! At T ≤ 2^111 the bound of the second stage holds with up to 2^114 needed items in place of 2^46. -/
open Classical
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 2000
namespace LoggedLedger
open TapeTheorems TapeTheorems.CompiledLine WitnessLedger
variable {C : Car} {B K4 K1 Cp : Type} [Field B] [Algebra NodeRounds.F2 B] [Algebra NodeRounds.F2 C.K] [Algebra B C.K] [IsScalarTower NodeRounds.F2 B C.K]
  [Fintype B] [Field K4] [Algebra B K4] [Algebra K4 C.K] [IsScalarTower B K4 C.K] [Fintype K4] [Field K1] [Algebra B K1]
  [Algebra K1 C.K] [IsScalarTower B K1 C.K] [Fintype K1] [Fintype Cp] {Z : Sponge B C.K Cp}
  {R R0 : Kit C} {F : Fmt R.sys} {is : F.Is} {P : Par R.sys.Hash} {Y : Bytes R0.sys Z}
theorem sealed_uncapped (Γ : Game is P) {A : Type} [Fintype A] (Λ : Seals Γ.toReads A (1 / 2 ^ 133)) (lab : 2 ^ 256 ≤ Fintype.card Λ.V.Lab)
    {π ap} (built : R.Built K4 K1 Y s35_60_1a π ap) {Ws N : ℝ} {Wd} (widths : R.Widths (F.heads is) s35_60_1a Ws Wd)
    {T : ℕ} (hT : T ≤ 2 ^ 111) (hN : N ≤ 2 ^ 114) (lazy : Λ.V.Lazy Λ.Done Γ.p (fun _ => none) T)
    (work : Γ.ledgerGame.use.Hyp Γ.Q T N Ws Wd) (names : Γ.M.law.P Γ.ledgerGame.ShortCol ≤ T / 2 ^ 127) :
    Γ.M.law.P Γ.ledgerGame.use.Win + (9 * (T + 1) ^ 2 / 2 ^ 256 + 1 / 2 ^ 69) ≤ 1 / 2 := by
  have row := srows_sealed _ (.head _ : s35_60_1a ∈ srows)
  have k := row.holds
  have ok := built.ok k
  have le : (T : ℝ) ≤ 2 ^ 111 := by exact_mod_cast hT
  have T0 : (0 : ℝ) ≤ T := T.cast_nonneg
  have h10 : (T : ℝ) ^ 10 ≤ 2 ^ s35_60_1a.bits := (pow_le_pow_left₀ T0 le 10).trans (by
    rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by decide : 111 * 10 ≤ 1111))
  have a : _ ≤ Γ.M.law.P Γ.ledgerGame.ShortCol + _ + _ + _ :=
    Γ.ledgerGame.use.bound ok.sys ok.weights work (k.max ok (built.sized k) widths T.cast_nonneg h10)
  have a2 := Law.P_mono Γ.M.law (A := fun H => ¬ Γ.M.Clash H ∧ ¬ Γ.M.Read H) fun _ h => Γ.misread h.2
  have a3 := Γ.kappa Λ (by positivity) k.T1.1 lazy
  rw [max_eq_left row.m] at a3
  have lk : (2 : ℝ) ^ 256 ≤ Fintype.card Λ.V.Lab := by exact_mod_cast lab
  have l2 : (2 : ℝ) ^ 256 ≤ Fintype.card C.Link := by exact_mod_cast built.lk
  have q : (Γ.Q : ℝ) ≤ 2 ^ 111 := (Nat.cast_le.mpr work.QT).trans le
  have w60 : ∀ n, 60 ≤ n → s35_60_1a.W n = 0.7071 * 2 ^ 240 := fun n h => by
    simp only [NRow.W, s35_60_1a, wf, min_eq_right h]; norm_num
  have wb : R.sys.wb = 202 := built.wb.1.trans (by norm_num [s35_60_1a])
  have N0 : 0 ≤ N * R.sys.wb := work.Z0.le
  have Nw : N * R.sys.wb ≤ 2 ^ 114 * 202 := by rw [wb]; linarith
  have s1 : ∑ k, (T : ℝ) / Wd k ≤ 2 ^ 111 * (2 / (0.7071 * 2 ^ 240)) := by
    have := widths.sum
    rw [w60 _ (by decide), w60 _ (by decide)] at this
    calc ∑ k, (T : ℝ) / Wd k = T * ∑ k, 1 / Wd k := by rw [Finset.mul_sum]; simp only [mul_one_div]
      _ ≤ _ := mul_le_mul le (by linarith) (Finset.sum_nonneg fun k _ => (one_div_pos.2 (widths.Wd0 k)).le) (by positivity)
  have s0 : 0 ≤ ∑ k, (T : ℝ) / Wd k := Finset.sum_nonneg fun k _ => div_nonneg T0 (widths.Wd0 k).le
  have s2 : (T : ℝ) / R.sys.W ≤ 2 ^ 111 / (0.7071 * 2 ^ 240) := div_le_div₀ (by positivity) le (by positivity) ((w60 64 (by decide)).ge.trans built.wb.2.1)
  have s3 : (T : ℝ) / Ws ≤ 2 ^ 111 / (0.7071 * 2 ^ 240) := div_le_div₀ (by positivity) le (by positivity) ((w60 _ (by decide)).ge.trans widths.hs)
  have f : flat (F.heads is) Γ.Q T N Ws Wd ≤ 1.5 * 2 ^ 111 * 2 ^ 111 / 2 ^ 256 + (1 + 2 ^ 114 * 202) * (2 ^ 111 * (2 / (0.7071 * 2 ^ 240))) +
      2 ^ 114 * 202 * (2 ^ 111 / (0.7071 * 2 ^ 240)) + 2 * (2 ^ 111 / (0.7071 * 2 ^ 240)) := by
    have := ok.sys.W0
    unfold flat; gcongr
  have b1 : 2 * (T + 1 : ℝ) ^ 2 / Fintype.card Λ.V.Lab ≤ 2 * (2 ^ 111 + 1) ^ 2 / 2 ^ 256 := by gcongr
  have b2 : 9 * (T + 1 : ℝ) ^ 2 / 2 ^ 256 ≤ 9 * (2 ^ 111 + 1) ^ 2 / 2 ^ 256 := by gcongr
  have b3 : (T : ℝ) / 2 ^ 127 ≤ 2 ^ 111 / 2 ^ 127 := by gcongr
  have b4 : (T : ℝ) * s35_60_1a.m ≤ 2 ^ 111 * (7451 / 2 ^ 125) := mul_le_mul_of_nonneg_right le k.T1.1
  norm_num at f b1 b2 b3 b4 ⊢
  linarith
end LoggedLedger
#print axioms LoggedLedger.sealed_uncapped
