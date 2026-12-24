import ThreeXors.Pads.TwoPartDecomposition.BilinearMapFromDerivatives
import ThreeXors.Pads.TwoPartDecomposition.HalvingTheDegree
import ThreeXors.Pads.TwoPartDecomposition.IsolatingOneProduct
import ThreeXors.Pads.TwoPartDecomposition.MapsForLongStrings
import ThreeXors.Pads.TwoPartDecomposition.RectangularBilinearMaps
import ThreeXors.Pads.TwoPartDecomposition.RefereeForLongStrings
import ThreeXors.Pads.TwoPartDecomposition.TilesMeetingDenseSets

/-! # How long the referee's strings must be

The project for Three XORs proves that a lookup matrix gives pads at every large scale, for a fixed number of lookups. Our
number of lookups grows with the scale, so we need to know how large is large. Fact 11.5 has the answer. The three files of
this folder obtain it by putting the lemmas of that project together once more and keeping track of the threshold. None
of the notions in them is used elsewhere in this project.

The threshold comes from two bilinear maps of a fixed size, called masks. They are extended to longer strings, and give the
two maps (`Ref`) from which a referee learns about one lookup. -/

namespace Mod2Mod3.Pads
open Pke Filter Finset Pke.Halving Pke.NormalForm Pke.LookupMatrices

theorem two_pow_le {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h

/-- There are masks with the overhead G, in both directions, between strings of m bits and strings of r m bits. -/
def HasMasks (m r G : ℕ) : Prop :=
  ∃ (P P' L L' : Type) (_ : Fintype P) (_ : Fintype P') (_ : Fintype L) (_ : Fintype L')
    (B : (P' → F2) →ₗ[F2] (P → F2) →ₗ[F2] (L → F2)) (B' : (P → F2) →ₗ[F2] (P' → F2) →ₗ[F2] (L' → F2)),
    Fintype.card P = m ∧ Fintype.card P' = r * m ∧ IsMask G B ∧ IsMask G B' ∧
      Fintype.card L ≤ G * (r * m) ∧ Fintype.card L' ≤ G * (r * m)

/-- The positions form two grids in 2^(22w) dimensions, whose sides have the lengths 2^n and 2^(n + 22w). The choice of n
lets us adjust the size in small steps. -/
theorem hasMasks {w n : ℕ} (large : 1000000 * (w + 1) ≤ 2 ^ w) (side : n + 22 * w + 1 ≤ 9 * 2 ^ w) :
    HasMasks (2 ^ (n * 2 ^ (22 * w))) (2 ^ (22 * w * 2 ^ (22 * w))) (2 ^ 2 ^ (3 * w)) := by
  have grid (s : ℕ) : Fintype.card (Fin (2 ^ (22 * w)) → Fin s) = s ^ 2 ^ (22 * w) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have larger : (2 ^ (n + 22 * w)) ^ 2 ^ (22 * w) = 2 ^ (22 * w * 2 ^ (22 * w)) * 2 ^ (n * 2 ^ (22 * w)) := by
    rw [← pow_mul, ← pow_add, add_mul, add_comm]
  have both : (2 ^ n + 2 ^ (n + 22 * w)) ^ 2 ^ (22 * w) ≤ 2 ^ 2 * (2 ^ (n + 22 * w)) ^ 2 ^ (22 * w) := by
    have euler := one_add_pow_le (P := 2 ^ (22 * w)) (n := 2 ^ (22 * w)) (θ := 1) (Nat.two_pow_pos _) (mul_one _).ge
    rw [one_mul] at euler
    rw [pow_add 2 n]
    generalize 2 ^ (22 * w) = q at euler ⊢
    calc (2 ^ n + 2 ^ n * q) ^ q = (2 ^ n) ^ q * (1 + q) ^ q := by rw [← mul_pow, mul_add, mul_one]
      _ ≤ (2 ^ n) ^ q * (q ^ q * 2 ^ 2) := Nat.mul_le_mul_left _ euler
      _ = _ := by rw [mul_pow, ← mul_assoc, mul_comm]
  rw [larger] at both
  obtain ⟨L, _, B, mask, short⟩ := rect_side (maskSt stepSt) large
    ((Nat.succ_le_succ (Nat.le_add_right ..)).trans side) both
  obtain ⟨L', _, B', mask', short'⟩ := rect_side (maskSt stepSt) (ν := 2 ^ n) large side (add_comm (2 ^ n) _ ▸ both)
  exact ⟨_, _, L, L', inferInstance, inferInstance, ‹_›, ‹_›, B, B', by rw [grid, ← pow_mul], (grid _).trans larger,
    mask, mask', short, short'⟩

/-- A string of at most N bits has few sets of about q N / 4^h positions. -/
private theorem few_small_sets {q h N W len s : ℕ} (q_pos : 0 < q) (le : s ≤ N) (near : N ≤ len * W)
    (small : 2 * (q * (2 * h + 2)) * W ≤ 2 ^ h) (long : 2 * (q * (2 * h + 2)) * 2 ^ h ≤ len) :
    #(univ.filter fun E : Finset (Fin s) => #E ≤ q * (N / 2 ^ (2 * h) + 1)) ≤ 2 ^ (len / 2 ^ h) := by
  have above := (Nat.lt_mul_div_succ N (Nat.two_pow_pos (2 * h))).le
  have below := Nat.mul_div_le N (2 ^ (2 * h))
  generalize N / 2 ^ (2 * h) = x at *
  refine (ballSt (Fin s) (2 * h) _ ?_).trans (two_pow_le ((Nat.le_div_iff_mul_le (Nat.two_pow_pos h)).2 ?_))
  · rw [Fintype.card_fin]
    exact (le.trans above).trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ q_pos))
  have main : 2 * (q * (2 * h + 2)) * 2 ^ h * x ≤ len := by
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.two_pow_pos (2 * h))
    calc _ = 2 * (q * (2 * h + 2)) * 2 ^ h * (2 ^ (2 * h) * x) := by ring
      _ ≤ 2 * (q * (2 * h + 2)) * 2 ^ h * (len * W) := Nat.mul_le_mul_left _ (below.trans near)
      _ = 2 * (q * (2 * h + 2)) * W * (2 ^ h * len) := by ring
      _ ≤ 2 ^ h * (2 ^ h * len) := Nat.mul_le_mul_right _ small
      _ = _ := by rw [two_mul, pow_add, mul_assoc]
  have split : 2 * (q * (x + 1) * (2 * h + 2) * 2 ^ h) =
      2 * (q * (2 * h + 2)) * 2 ^ h * x + 2 * (q * (2 * h + 2)) * 2 ^ h := by ring
  omega

/-- Masks give a referee for all strings that are at least h times as long as those of the masks. -/
theorem referee_of_masks : ∃ c, ∀ {m r G h : ℕ}, HasMasks m r G → 4 ^ (2 * h) ≤ m → 0 < r → 2 ≤ G → c ≤ h →
    (c * (2 * h + 2) * G) ^ 9 ≤ 2 ^ h → ∃ k U, 1 ≤ k ∧ 1 ≤ U ∧ k * U ≤ (c * (2 * h + 2) * G) ^ 9 ∧
      ∀ f len, h * (r * m) ≤ len → r * (k * f) ≤ len → Ref k len f U (2 ^ (len / 2 ^ h)) := by
  classical
  obtain ⟨c₀, c₀_pos, lengthen⟩ := longSt tileSt
  obtain ⟨c₁, referee⟩ := refereeSt
  refine ⟨c₀ + c₁ + 2, ?_⟩
  rintro m r G h ⟨P, P', L, L', _, _, _, _, B₀, B₁, hP, hP', mask₀, mask₁, hL, hL'⟩ wide r_pos two_le large small
  obtain ⟨A_le, overhead, degree_le⟩ := ref_nums (c₀ := c₀) (cR := c₁) (L := 2 * h) (G := G) (by omega) rfl
  replace degree_le := degree_le.trans small
  have m_le : m ≤ r * m := Nat.le_mul_of_pos_left _ r_pos
  have m_pos : 0 < r * m := (Nat.pow_pos (by omega)).trans_le (wide.trans m_le)
  have fit : c₀ * (2 * h) * G ≤ 2 ^ (2 * h) := (A_le.trans small).trans (two_pow_le (by omega))
  -- Each mask extends to strings that are W times as long, and its output is then at most A times the longer input.
  have long₀ := fun W M => lengthen (2 * h) G W M P' P L B₀ mask₀ (by omega) (by omega) fit
    ((wide.trans m_le).trans hP'.ge) (wide.trans hP.ge)
  have long₁ := fun W M => lengthen (2 * h) G W M P P' L' B₁ mask₁ (by omega) (by omega) fit
    (wide.trans hP.ge) ((wide.trans m_le).trans hP'.ge)
  rw [hP, hP'] at long₀ long₁
  have output (W : ℕ) {x : ℕ} (hx : x ≤ G * (r * m)) : c₀ * (2 * h) * W * x ≤ c₀ * (2 * h) * G * (r * m * W) :=
    (Nat.mul_le_mul_left _ hx).trans_eq (by ring)
  have A_pos : 0 < c₀ * (2 * h) * G := Nat.mul_pos (Nat.mul_pos c₀_pos (by omega)) (by omega)
  generalize c₀ * (2 * h) * G = A at A_pos output overhead degree_le
  obtain ⟨k, hk⟩ : ∃ k, k = c₁ * (c₀ * G) ^ 3 + c₁ * (c₀ * G * (2 * h)) ^ 2 + 1 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = c₀ * (2 * h) + c₁ * (c₀ * G) ^ 3 := ⟨_, rfl⟩
  rw [← hk] at overhead
  rw [← hq] at degree_le
  have q_ge : c₀ * (2 * h) ≤ q := hq ▸ Nat.le_add_right ..
  have k_pos : 0 < k := hk ▸ Nat.succ_pos _
  refine ⟨k, A * (2 * (A + 1)), k_pos, Nat.mul_pos A_pos (by omega), overhead, fun f len long ratio => ?_⟩
  -- The least W that makes the first mask long enough.
  have W_ge : c₀ ≤ len / (r * m) + 1 := le_trans (by omega) (Nat.le_succ_of_le ((Nat.le_div_iff_mul_le m_pos).2 long))
  have covers : len ≤ r * m * (len / (r * m) + 1) := (Nat.lt_mul_div_succ _ m_pos).le
  have tight : r * m * (len / (r * m) + 1) ≤ 2 * len := by
    rw [mul_add, mul_one, two_mul]
    exact Nat.add_le_add (Nat.mul_div_le ..) ((Nat.le_mul_of_pos_left _ (by omega)).trans long)
  generalize len / (r * m) + 1 = W at W_ge covers tight
  have blocks : k * f ≤ m * W := Nat.le_of_mul_le_mul_left ((ratio.trans covers).trans_eq (mul_assoc ..)) r_pos
  have block : f ≤ m * W := (Nat.le_mul_of_pos_left _ k_pos).trans blocks
  have shorter : m * W ≤ r * m * W := Nat.mul_le_mul_right _ m_le
  -- The second mask reads the output of the first as well, so it is A + 1 times as long.
  have W_le : W ≤ (A + 1) * W := Nat.le_mul_of_pos_left _ A.succ_pos
  have longer : r * m * W ≤ r * m * ((A + 1) * W) := Nat.mul_le_mul_left _ W_le
  have covers' : len + A * (r * m * W) ≤ r * m * ((A + 1) * W) := (Nat.add_le_add_right covers _).trans_eq (by ring)
  have tight' : r * m * ((A + 1) * W) ≤ len * (2 * (A + 1)) :=
    (le_of_eq (by ring)).trans ((Nat.mul_le_mul_left (A + 1) tight).trans_eq (by ring))
  have total : A * (r * m * ((A + 1) * W)) ≤ len * (A * (2 * (A + 1))) := (Nat.mul_le_mul_left A tight').trans_eq (by ring)
  obtain ⟨B, mask⟩ := long₀ W _ W_ge le_rfl shorter (Fin len) (Fin k × Fin f) (Fin (A * (r * m * W)))
    (by simpa only [Fintype.card_fin]) (by simpa only [Fintype.card_prod, Fintype.card_fin])
    (by simpa only [Fintype.card_fin] using output W hL)
  obtain ⟨B', mask'⟩ := long₁ ((A + 1) * W) _ (W_ge.trans W_le) (Nat.mul_le_mul_right _ m_le) le_rfl
    (Fin f) (Fin len ⊕ Fin (A * (r * m * W))) (Fin (len * (A * (2 * (A + 1)))))
    (by simpa only [Fintype.card_fin] using block.trans (Nat.mul_le_mul_left _ W_le))
    (by simpa only [Fintype.card_sum, Fintype.card_fin])
    (by simpa only [Fintype.card_fin] using (output _ hL').trans total)
  have few {s : ℕ} (le : s ≤ r * m * W) :=
    few_small_sets ((Nat.mul_pos c₀_pos (by omega)).trans_le q_ge) (le.trans longer) tight' degree_le <|
      calc _ ≤ 2 ^ h * 2 ^ h := Nat.mul_le_mul_right _ ((Nat.le_mul_of_pos_right _ (by omega)).trans degree_le)
        _ ≤ 4 ^ (2 * h) := by rw [← pow_add, two_mul]; exact Nat.pow_le_pow_left (by decide) _
        _ ≤ len := (wide.trans m_le).trans ((Nat.le_mul_of_pos_left _ (by omega)).trans long)
  refine ⟨_, (Nat.mul_le_mul_left A longer).trans total, B, B', _, ?_, few covers, few (block.trans shorter)⟩
  exact referee (Fin len) (Fin f) (Fin k) _ _ (c₀ * G) (2 * h) _ _ _ B B'
    (two_le.trans (Nat.le_mul_of_pos_left _ c₀_pos)) (by omega)
    (fMask_more mask (Nat.mul_le_mul q_ge (Nat.succ_le_succ (Nat.div_le_div_right longer))))
    (fMask_more mask' (Nat.mul_le_mul_right _ q_ge))
    (by simpa only [Fintype.card_fin] using blocks.trans shorter) longer (by simpa only [Fintype.card_fin])
    (by rw [Fintype.card_fin, hk]; exact Nat.le_succ _) (Nat.mul_le_mul_right _ (hq ▸ Nat.le_add_left ..))

end Mod2Mod3.Pads
