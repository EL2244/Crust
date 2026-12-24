import Vrf.Lattice.Proof.Secrecy.Plan
import Vrf.Core.Proof.Work
/-! # The hops add up -/
noncomputable section
namespace Vrf.Lattice.Secrecy
open Classical Common Vrf.Core Claims Vrf.Core.Proof

/-- The numbers that the sum needs. The errors are 2^-a for a long key, 2^-b for an attempt, 2^-(c/2) for a tag and 2^-lucky for the noise, and
r is the rate. The shares t and t' of the root go to the seed and to the digits. -/
def Room (S : Step6) (root last a b c lucky : ℕ) (r t t' : ℚ) : Prop :=
  (0 < r ∧ 0 ≤ t ∧ 0 ≤ t' ∧ t + t' ≤ 7 / 8) ∧ (256 * S.P.n0 / 2 ^ 191 + 8 / 2 ^ 3000 + 1 / 2 ^ a : ℚ) ≤ 1 / 2 ^ last ∧
  (1 / r + 4096 / 2 ^ 60) / 2 ^ b + fragile S.P S.B ≤ 1 / 2 ^ last ∧ 1 / 2 ^ 256 ≤ t ^ 2 / 2 ^ root ∧
  1 / 2 ^ (S.P.m * S.P.β) ≤ t' ^ 2 / 2 ^ root ∧ (2 ^ 76 / 2 ^ 240 / 2 ^ b : ℚ) ≤ 1 / 64 / 2 ^ root ∧
  (4097 * 7 * 2 ^ 76 / 2 ^ (c / 2) : ℚ) ≤ (1 / 64) ^ 2 / 2 ^ root ∧ (1 / 2 ^ (4 * S.P.T + 1) + 1 / 2 ^ lucky : ℚ) ≤ (1 / 64) ^ 2 / 2 ^ root
instance (S root last a b c lucky r t t') : Decidable (Room S root last a b c lucky r t t') := by unfold Room; infer_instance

section
variable {q d h H : ℕ} {ρ ε t : ℝ}
/-- The first term of the bound. -/
def unit (q d H : ℕ) (ρ : ℝ) : ℝ := if q = 0 then work q d H * ρ else √(work q d H * ρ)
theorem le_work : (H : ℝ) ≤ work q d H := by
  rw [work_eq q.cast_nonneg d.cast_nonneg H.cast_nonneg]; have : 0 ≤ √(H : ℝ) * √(q * d) := by positivity
  have : (0 : ℝ) ≤ q * d := by positivity
  linarith
theorem work_mono (l : h ≤ H) : work q d h ≤ work q d H :=
  works.1 _ _ _ _ _ _ q.cast_nonneg d.cast_nonneg le_rfl le_rfl (Nat.cast_le.2 l)
theorem le_unit (h0 : 0 ≤ ρ) (h1 : work q d H * ρ ≤ 1) : work q d H * ρ ≤ unit q d H ρ := by
  unfold unit; split_ifs
  exacts [le_rfl, Real.le_sqrt_of_sq_le (by nlinarith [mul_nonneg (work_nonneg q d H) h0])]
theorem linear_le (h0 : 0 ≤ ρ) (h1 : work q d H * ρ ≤ 1) (t0 : 0 ≤ t) (e : ε ≤ t * ρ) : work q d H * ε ≤ t * unit q d H ρ := by
  have := mul_le_mul_of_nonneg_left (le_unit h0 h1) t0
  nlinarith [mul_le_mul_of_nonneg_left e (work_nonneg q d H)]
theorem root_le (hq : q ≠ 0) (t0 : 0 ≤ t) (e : ε ≤ t ^ 2 * ρ) : √(work q d H * ε) ≤ t * unit q d H ρ := by
  rw [unit, if_neg hq, ← Real.sqrt_sq t0, ← Real.sqrt_mul (sq_nonneg t)]
  exact Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_left e (work_nonneg q d H)])
theorem gain_le (h0 : 0 ≤ ρ) (h1 : work q d H * ρ < 1) (l : h ≤ H) (t0 : 0 ≤ t) (t1 : t ≤ 1) (e0 : 0 ≤ ε) (e : ε ≤ t ^ 2 * ρ) :
    gain q d h ε ≤ t * unit q d H ρ := by
  have e' : ε ≤ t * ρ := e.trans (mul_le_mul_of_nonneg_right (by nlinarith) h0)
  have w : h * ε ≤ work q d H * ε := mul_le_mul_of_nonneg_right ((Nat.cast_le.2 l).trans le_work) e0
  by_cases hq : q = 0
  · refine le_trans ?_ (linear_le h0 h1.le t0 e'); subst hq; simpa [gain] using w
  refine le_trans ?_ ((Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (work_mono l) e0)).trans (root_le hq t0 e))
  rw [sqrt_work q.cast_nonneg d.cast_nonneg h.cast_nonneg, gain]
  have : h * ε ≤ 1 := w.trans (((mul_le_mul_of_nonneg_left (e'.trans (mul_le_of_le_one_left h0 t1)) (work_nonneg ..))).trans h1.le)
  exact add_le_add_left (Real.le_sqrt_of_sq_le (by nlinarith [mul_nonneg h.cast_nonneg e0])) _
end
theorem pr_gap {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (E : Env Q R) (E' : Env Q' R') (p p') : |E.Pr p - E'.Pr p'| ≤ 1 := by
  have b {Q : Type} {R : Q → Type} (E : Env Q R) (p) : 0 ≤ E.Pr p ∧ E.Pr p ≤ 1 :=
    ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal one_pos.le (by simpa using PMF.coe_le_one ..)⟩
  rw [abs_le]; constructor <;> linarith [(b E p).1, (b E p).2, (b E' p').1, (b E' p').2]

/-- The hops of the plan. -/
structure Hops : Prop where
  (coins : Coins) (fresh : Fresh) (aborted : Aborted) (tries : Tries) (simulated : Simulated) (keys : Keys) (enter : Enter)
  (mixed : Mixed) (leave : Leave) (outputs : Outputs)
theorem reached (hops : Hops) (abort : Aborts.Claim) (S : Step6) [NeZero S.P.q] {ψ : PMF ℤ} {root last a b c lucky twice : ℕ} {r t t' : ℚ} {b' : ℝ}
    (ok : Ok S.P) (short : ShortKeys S.P a) (ready : Walk.Ready S.P b') (hb : b ≤ b') (tags : Tags S.P c) (rate : Succeeds S.P r)
    (holds : S.Bears ψ lucky twice) (room : Room S root last a b c lucky r t t') : ReachedWith S ψ root last := by
  intro rule precise D q d h N F hN bound
  set ρ : ℝ := 1 / 2 ^ root
  set U := unit q d (h + 2 * N + 8) ρ
  set W := work q d (h + 2 * N + 8 : ℕ)
  have ρ0 : 0 ≤ ρ := by positivity
  have lat : 0 ≤ keyTerms S.P D ∧ 0 ≤ max |S.termWith ψ True D| |S.termWith ψ False D| :=
    ⟨by unfold keyTerms; positivity, by positivity⟩
  have eb : bound = keyTerms S.P D + max |S.termWith ψ True D| |S.termWith ψ False D| + U + (N + 1) * (1 / 2 ^ last) := by
    simp only [bound, Step6.latticesWith, Step6.rest, U, unit, ρ, mul_one_div, add_assoc]
  have l0 : (0 : ℝ) ≤ (N + 1) * (1 / 2 ^ last) := by positivity
  rcases le_or_gt 1 (W * ρ) with big | small
  · have : 1 ≤ U := by
      simp only [U, unit]; split_ifs
      exacts [big, Real.one_le_sqrt.2 big]
    exact ⟨(pr_gap ..).trans (by linarith), (pr_gap ..).trans (by linarith)⟩
  obtain ⟨⟨r0, t0, t0', tt⟩, n1, n2, n3, n4, n5, n6, n7⟩ := room
  rw [← Rat.cast_le (K := ℝ)] at t0 t0' tt n1 n2 n3 n4 n5 n6 n7
  rw [← Rat.cast_lt (K := ℝ)] at r0
  push_cast at r0 t0 t0' tt n1 n2 n3 n4 n5 n6 n7
  have U0 : 0 ≤ U := (mul_nonneg (work_nonneg ..) ρ0).trans (le_unit ρ0 small.le)
  have inv (n : ℕ) : (2⁻¹ : ℝ) ^ n = 1 / 2 ^ n := by rw [inv_pow, one_div]
  have g1 := (hops.coins _ rule D q d h N ok F).trans
    (gain_le ρ0 small (by omega) t0 (by linarith) (by positivity) (by rw [inv, mul_one_div]; exact n3))
  have g7 := (hops.outputs _ rule D q d h N ok F).trans
    (gain_le ρ0 small (by omega) t0' (by linarith) (by positivity) (by rw [inv, mul_one_div]; exact n4))
  have g2 := hops.fresh _ rule D q d h N ok F
  have g4 := hops.simulated _ rule D q d h N ok F
  have g5 := hops.keys _ rule D q d h N ok F
  have g6 := hops.enter S D q d h N ok F
  have g8 := hops.leave S D q d h N ok F
  have g9 := hops.mixed S D q d h N ok F ψ lucky twice holds
  dsimp only at g2 g4 g5 g6 g8 g9
  have m1 := gain_le (h := h + 2 * N) (H := h + 2 * N + 8) (t := 1 / 64) ρ0 small (by omega) (by norm_num) (by norm_num) (by positivity) (n7.trans_eq (mul_one_div ..).symm)
  have m2 := gain_le (h := h + 2 * N) (H := h + 2 * N + 8) (t := 1 / 64) (ε := 1 / 2 ^ (4 * S.P.T + 1)) ρ0 small (by omega) (by norm_num) (by norm_num) (by positivity)
    (((le_add_of_nonneg_right (by positivity)).trans n7).trans_eq (mul_one_div ..).symm)
  have N0 : (0 : ℝ) ≤ N := N.cast_nonneg
  have n76 : (4096 * N : ℝ) ≤ 2 ^ 76 := by
    have : (N : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hN
    linarith
  have NW : (h : ℝ) ≤ W ∧ (N : ℝ) ≤ W := ⟨(Nat.cast_le.2 (by omega)).trans le_work, (Nat.cast_le.2 (by omega)).trans le_work⟩
  have g3 : |freshGame S.P rule D - simGame S.P D| ≤ 1 / 2 ^ a + 2⁻¹ ^ b' * tries S.P D + 3 / 64 * U := by
    obtain ⟨u, v⟩ := hops.aborted abort _ rule D q d h N ok F a b' c precise short ready tags
    rw [Real.rpow_natCast, inv, inv] at u v
    have k (x : ℝ) (x0 : 0 ≤ x) (l : x ≤ W) : (x + 4096 * N) * 7 * (4096 * N) * (1 / 2 ^ (c / 2)) ≤ W * (4097 * 7 * 2 ^ 76 / 2 ^ (c / 2)) :=
      calc _ ≤ (4097 * W) * 7 * 2 ^ 76 * (1 / 2 ^ (c / 2)) := by gcongr <;> linarith [NW.2]
        _ = _ := by ring
    by_cases hq : q = 0
    · have := linear_le (t := 3 / 64) ρ0 small.le (by norm_num) (n6.trans (by rw [← mul_one_div]; gcongr; norm_num))
      linarith [v hq, k h h.cast_nonneg NW.1]
    · have := (Real.sqrt_le_sqrt (k (work q d h) (work_nonneg ..) (work_mono (by omega)))).trans
        (root_le (t := 1 / 64) hq (by norm_num) (n6.trans_eq (mul_one_div ..).symm))
      linarith
  have tr : 2⁻¹ ^ b' * tries S.P D ≤ N * ((1 / r + 4096 / 2 ^ 60) / 2 ^ b) + 1 / 64 * U := by
    have x := hops.tries _ rule D q d h N ok F r r0 rate
    have y : (2⁻¹ : ℝ) ^ b' ≤ 1 / 2 ^ b := by
      rw [← inv, ← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hb
    have z := linear_le (t := 1 / 64) ρ0 small.le (by norm_num) (n5.trans_eq (mul_one_div ..).symm)
    have w : work q d (h + 2 * N) ≤ W := by
      have := work_mono (q := q) (d := d) (Nat.le_add_right (h + 2 * N) 8); rwa [Nat.cast_add, Nat.cast_mul] at this
    rw [inv, inv] at x
    calc _ ≤ 1 / 2 ^ b * (N / r + (4096 * N * (1 / 2 ^ 60) + 2 ^ 76 * (W * (1 / 2 ^ 240)))) := by
          refine mul_le_mul y (x.trans ?_) ENNReal.toReal_nonneg (by positivity)
          rw [mul_add]; gcongr; exact mul_nonneg (work_nonneg ..) (by positivity)
      _ = N * ((1 / r + 4096 / 2 ^ 60) / 2 ^ b) + W * (2 ^ 76 / 2 ^ 240 / 2 ^ b) := by ring
      _ ≤ _ := add_le_add_right z _
  have each := mul_le_mul_of_nonneg_left n2 N0
  rw [inv] at g2 g5 g6
  rw [g4] at g3
  rw [g8] at g9
  have tU := mul_le_mul_of_nonneg_right tt U0
  have t0U := mul_nonneg t0' U0
  have e8 : (8 : ℝ) / 2 ^ 3000 = 8 * (1 / 2 ^ 3000) := (mul_one_div ..).symm
  rw [e8] at n1
  generalize (1 : ℝ) / 2 ^ 3000 = z at *
  change _ ≤ _ * U at g1 g7 m1 m2
  simp only [abs_le] at g1 g2 g3 g5 g6 g7 g9 ⊢
  rw [eb]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [g1.1, g1.2, g2.1, g2.2, g3.1, g3.2, g5.1, g5.2, g6.1, g6.2, g7.1, g7.2, g9.1, g9.2]
end Vrf.Lattice.Secrecy
