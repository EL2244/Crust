import PlainMinRank.Cipher.FromMinRank
import PlainMinRank.Cipher.Hint
import PlainMinRank.Rules.Monotone
import PlainMinRank.Stages

/-!
# Hinting circuits from MinRank (Lemma 13.8)

The cipher from MinRank encrypts messages that are longer than its key by the factor `n / r`. One cipher, at a small size, is
chained to encrypt the labels. A second, at a size where that factor exceeds the length of the first key, is the main cipher.
-/

noncomputable section
namespace PlainMinRank
open Filter

namespace Tests
variable {𝒟 : Tests} {ε : ℝ} {a u : ℕ}

/-- There are hinting circuits with at most `q` inputs, for labels of any length, and their size is linear in that length. -/
def HintsBelow (𝒟 : Tests) (ε : ℝ) (q : ℕ) : Prop :=
  ∃ M ≤ q, q ≤ M ^ 2 ∧ ∀ k G ε', 0 < k → q ^ 3 * k ≤ G → (q ^ 2 * k : ℕ) * ε ≤ ε' → 𝒟.Hint ε' M G k

/-- MinRank is hard with `n = u ^ (a + 1)` matrices of side `n`, and rank `n / u`. -/
def HardWithGap (𝒟 : Tests) (ε : ℝ) (a u : ℕ) : Prop :=
  𝒟.Near ε (minRank (u ^ (a + 1)) (u ^ (a + 1)) (u ^ (a + 1)) (u ^ a)) (unif _)

theorem HardWithGap.hasKDMCipher (hard : 𝒟.HardWithGap ε a u) (ha : 0 < a) (hu : 2 ≤ u) (small : 1 / 2 ^ u ≤ ε) (ι : Type)
    [Fintype ι] (few : 2 * Fintype.card ι ≤ u * u ^ (2 * a + 1)) :
    𝒟.HasKDMCipher (4 * ε) (5 * u ^ (2 * a + 1)) ι (4 * (u ^ (a + 1)) ^ 4) := by
  have half : u ^ a + u ^ a ≤ u ^ (a + 1) := by rw [pow_succ]; linarith [Nat.mul_le_mul_left (u ^ a) hu]
  refine Near.hasKDMCipher hard (le_trans ?_ small) (Nat.pow_pos (by omega)) half (le_of_eq (by ring)) ?_
  · exact one_div_pow_le_one_div_pow_of_le one_le_two (Nat.le_self_pow ha.ne' u)
  · have : u * u ^ (2 * a + 1) = u ^ (a + 1) * u ^ (a + 1) := by ring
    have := Nat.le_mul_self (u ^ (a + 1))
    omega

/-- Two sizes of MinRank give hinting circuits. -/
theorem HardWithGap.hintsBelow {U : ℕ} (short : 𝒟.HardWithGap ε a u) (main : 𝒟.HardWithGap ε a U) (hU : (u ^ (a + 1)) ^ 4 = U)
    (ha : 0 < a) (hu : 24 ≤ u) (small : 1 / 2 ^ u ≤ ε) : 𝒟.HintsBelow ε (U * U ^ (2 * a + 1)) := by
  have one : 1 ≤ u ^ (2 * a + 1) := Nat.pow_pos (by omega)
  have large : 24 ^ 2 * u ^ (2 * a + 1) ≤ U := (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hu 2)).trans <| by
    rw [← hU, ← pow_add, ← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have one' : 1 ≤ U ^ (2 * a + 1) := Nat.pow_pos (by omega)
  have le : u ≤ U := (Nat.le_self_pow (n := 2 * a + 1) (by omega) u).trans (by omega)
  have short := (short.hasKDMCipher ha (by omega) small (Option (Fin (5 * u ^ (2 * a + 1))))
    (by simp; linarith [Nat.mul_le_mul_right (u ^ (2 * a + 1)) hu])).hasCipher
  have main := main.hasKDMCipher ha (by omega) ((one_div_pow_le_one_div_pow_of_le one_le_two le).trans small)
    (Option (Fin (5 * U ^ (2 * a + 1)) × Fin (5 * u ^ (2 * a + 1))))
    (by simp; linarith [Nat.mul_le_mul_right (U ^ (2 * a + 1)) large, Nat.mul_le_mul one one'])
  rw [hU] at short
  rw [show (U ^ (a + 1)) ^ 4 = (U * U ^ (2 * a + 1)) ^ 2 by ring] at main
  have inputs : 5 * U ^ (2 * a + 1) ≤ U * U ^ (2 * a + 1) := Nat.mul_le_mul_right _ (by omega)
  have root := Nat.le_self_pow (n := 2 * a + 1) (by omega) U
  refine ⟨_, inputs, (Nat.mul_le_mul (by omega) (by omega)).trans_eq (sq _).symm, fun k G ε' hk gates loss => ?_⟩
  have hq : U ≤ U * U ^ (2 * a + 1) := Nat.le_mul_of_pos_right _ one'
  generalize U * U ^ (2 * a + 1) = q at *
  generalize 5 * U ^ (2 * a + 1) = M at *
  have big : 24 ≤ q := by omega
  obtain ⟨P, hides, near⟩ := main.hint (short.chain k) (G := G) <|
    calc _ ≤ q * q * k + q * 2 * (4 * q * k) + 4 * (q ^ 2 * k) := by
          have := inputs.trans (Nat.le_mul_self q)
          have := Nat.le_mul_of_pos_right (q ^ 2) hk
          gcongr
      _ ≤ G := by linarith [Nat.mul_le_mul_right (q ^ 2 * k) big, Nat.zero_le (q ^ 2 * k)]
  refine ⟨P, hides, near.mono (le_trans ?_ loss)⟩
  have count : 16 * M * k + 8 ≤ q ^ 2 * k := by
    linarith [Nat.mul_le_mul_right (q * k) big, Nat.mul_le_mul_right k inputs, Nat.mul_le_mul big hk]
  exact le_trans (by push_cast; linarith) (mul_le_mul_of_nonneg_right (Nat.cast_le.2 count) (le_trans (by positivity) small))

end Tests

/-- **Lemma 13.8, the hinting circuits.** -/
theorem hintsBelow_of_hardAt {x y : ℝ} (hx : x ≤ 1) (hy : y < 1) :
    ∃ h, 0 < h ∧ ∀ l, Regime l → HardAt l x y → ∀ᶠ s in l, s.tests.HintsBelow s.ε (s.q ^ h) := by
  obtain ⟨a, ha⟩ := exists_nat_gt (max 0 (y / (1 - y)))
  rw [max_lt_iff, div_lt_iff₀ (by linarith), Nat.cast_pos] at ha
  refine ⟨(a + 1) * 4 * (2 * a + 2), by positivity, fun l _ hard => ?_⟩
  have gap (n : ℕ) (hn : 0 < n) : ∀ᶠ s in l, s.tests.HardWithGap s.ε a (s.q ^ n) := by
    refine (hard (n * (a + 1)) (n * (a + 1)) (n * a) (by positivity) (mul_le_of_le_one_left (Nat.cast_nonneg _) hx) ?_).mono
      fun s h => h.minRank_mono (pow_mul _ _ _).ge (pow_mul _ _ _).ge (pow_mul _ _ _).le (pow_mul _ _ _).le
    push_cast
    linarith [mul_le_mul_of_nonneg_right ha.2.le (Nat.cast_nonneg n)]
  filter_upwards [gap 1 one_pos, gap ((a + 1) * 4) (by omega), Regime.large (l := l) 24, Regime.small (l := l)]
    with s short main large small
  rw [pow_one] at short
  convert short.hintsBelow main (pow_mul _ _ _).symm ha.1 large small using 1
  ring

/-- The same regime, with `q ^ h` as its unit of size. -/
def coarser (h : ℕ) (l : Filter Scale) : Filter Scale := l.map fun s => ⟨s.tests, s.q ^ h, s.ε⟩

theorem eventually_coarser {h : ℕ} {l : Filter Scale} {P : Scale → Prop} :
    (∀ᶠ s in coarser h l, P s) ↔ ∀ᶠ s in l, P ⟨s.tests, s.q ^ h, s.ε⟩ := Iff.rfl

theorem coarser_one (l : Filter Scale) : coarser 1 l = l := by simp only [coarser, pow_one]; rfl

theorem Regime.coarser {l : Filter Scale} (regime : Regime l) {h : ℕ} (pos : 0 < h) : Regime (coarser h l) where
  large n := eventually_coarser.2 ((regime.large n).mono fun _ le => le.trans (Nat.le_self_pow pos.ne' _))
  power_of_two := eventually_coarser.2 (regime.power_of_two.mono fun _ ⟨N, eq⟩ => ⟨N * h, by rw [pow_mul, ← eq]⟩)
  small := eventually_coarser.2 ((Regime.small_of_le l).mono fun _ small => small _ (Nat.le_self_pow pos.ne' _))
  absorb_one {P} hP := Regime.absorb (l := l) (P := fun s => P ⟨s.tests, s.q ^ h, s.ε⟩) h hP

theorem HardAt.coarser {l : Filter Scale} {x y : ℝ} (hard : HardAt l x y) {h : ℕ} (pos : 0 < h) : HardAt (coarser h l) x y := by
  intro n k r hn hk hr
  have scale {a b : ℝ} (le : a ≤ b) := mul_le_mul_of_nonneg_left le (Nat.cast_nonneg h)
  refine eventually_coarser.2 ((hard (h * n) (h * k) (h * r) (by positivity) (by push_cast; linarith [scale hk])
    (by push_cast; linarith [scale hr])).mono fun s near => ?_)
  exact near.minRank_mono (pow_mul _ _ _).ge (pow_mul _ _ _).ge (pow_mul _ _ _).le (pow_mul _ _ _).le

/-- With a constant power of `q` as the unit, the hinting circuits have at most `q` inputs. -/
theorem hasHints_of_hardAt {x y : ℝ} (hx : x ≤ 1) (hy : y < 1) :
    ∃ h, 0 < h ∧ ∀ l, Regime l → HardAt l x y → ∀ k, HasHints (coarser h l) (k + 3) k := by
  obtain ⟨h, pos, hints⟩ := hintsBelow_of_hardAt hx hy
  refine ⟨h, pos, fun l regime hard k => ?_⟩
  have := regime.coarser pos
  have hints : ∀ᶠ s in coarser h l, s.tests.HintsBelow s.ε s.q := hints l regime hard
  exact Regime.absorb (2 + k) <| (hints.and (Regime.large 1)).mono fun s ⟨⟨M, hM, _, hint⟩, one⟩ =>
    ⟨M, hM, _, le_rfl, hint _ _ _ (Nat.pow_pos one) ((mul_comm _ _).trans (pow_add s.q k 3).symm).le (by rw [pow_add])⟩

end PlainMinRank
