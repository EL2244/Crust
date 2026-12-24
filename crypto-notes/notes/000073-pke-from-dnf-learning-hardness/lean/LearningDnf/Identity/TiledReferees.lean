import LearningDnf.Identity.Tools
import ThreeXors.Pads.TwoPartDecomposition.BilinearMapFromDerivatives
import ThreeXors.Pads.TwoPartDecomposition.IsolatingOneProduct
import ThreeXors.Pads.TwoPartDecomposition.MapsForLongStrings
import ThreeXors.Pads.TwoPartDecomposition.RectangularBilinearMaps
import ThreeXors.Pads.TwoPartDecomposition.RefereeForLongStrings
import ThreeXors.Pads.TwoPartDecomposition.TilesMeetingDenseSets

/-! # Referees for long pointers

Here the exposing maps have a fixed size and are applied to tiles of the pointer. The overhead does not depend on the
length of the pointer, but the referee's terms have monomials as coefficients. These are the referees of *Three XORs*,
whose Lean statement holds for all large lengths. We repeat its choice of numbers in order to say how large. -/

noncomputable section
namespace LearningDnf.Identity
open Pke Filter Finset Pke.NormalForm Pke.LookupMatrices Pke.Halving

/-- Two masks between tiles P and P' give referees for all pointers of at least 2^h tiles, with 2^(length / 2^h)
monomials. -/
theorem referees_of_tiles : ∃ c, ∀ (P P' L L' : Type) [Fintype P] [Fintype P'] [Fintype L] [Fintype L'] (h r G : ℕ)
    (B₀ : (P' → F2) →ₗ[F2] (P → F2) →ₗ[F2] (L → F2)) (B₁ : (P → F2) →ₗ[F2] (P' → F2) →ₗ[F2] (L' → F2)),
    4 ^ (2 * h) ≤ Fintype.card P → Fintype.card P' = r * Fintype.card P → IsMask G B₀ → IsMask G B₁ →
    Fintype.card L ≤ G * Fintype.card P' → Fintype.card L' ≤ G * Fintype.card P' → 0 < r → 2 ≤ G → c ≤ h →
    (c * (2 * h + 2) * G) ^ 9 ≤ 2 ^ h → ∃ k U, 1 ≤ k ∧ 1 ≤ U ∧ k * U ≤ (c * (2 * h + 2) * G) ^ 9 ∧
      ∀ f lam, 2 ^ h * Fintype.card P' ≤ lam → r * (k * f) ≤ lam → Ref k lam f U (2 ^ (lam / 2 ^ h)) := by
  classical
  obtain ⟨c₀, c0, Lo⟩ := longSt tileSt
  obtain ⟨cR, Re⟩ := refereeSt
  refine ⟨c₀ + cR + 2, fun P P' L L' _ _ _ _ h r G B₀ B₁ hP hP' hB₀ hB₁ cL cL' r0 G2 hc top => ?_⟩
  obtain ⟨b1, b2, b3⟩ := ref_nums (c₀ := c₀) (cR := cR) (L := 2 * h) (G := G) (by omega) rfl
  have mm : Fintype.card P ≤ Fintype.card P' := hP' ▸ Nat.le_mul_of_pos_left _ r0
  have m0 : 0 < Fintype.card P' := lt_of_lt_of_le (Nat.pow_pos (by omega)) (hP.trans mm)
  have fit : c₀ * (2 * h) * G ≤ 2 ^ (2 * h) := (b1.trans top).trans (two_pow_le (by omega))
  have mask₀ := fun W M => Lo (2 * h) G W M P' P L B₀ hB₀ (by omega) (by omega) fit (hP.trans mm) hP
  have mask₁ := fun W M => Lo (2 * h) G W M P P' L' B₁ hB₁ (by omega) (by omega) fit hP (hP.trans mm)
  have out {W x : ℕ} (hx : x ≤ G * Fintype.card P') : c₀ * (2 * h) * W * x ≤ c₀ * (2 * h) * G * (Fintype.card P' * W) :=
    (Nat.mul_le_mul_left _ hx).trans_eq (by ring)
  have out₀ := fun W => @out W _ cL
  have out₁ := fun W => @out W _ cL'
  have wide : 2 ^ h ≤ Fintype.card P' :=
    ((two_pow_le (show h ≤ 2 * h by omega)).trans (Nat.pow_le_pow_left (by omega) _)).trans (hP.trans mm)
  clear out cL cL' hP fit b1
  replace b3 := b3.trans top
  clear top
  have A0 : 0 < c₀ * (2 * h) * G := Nat.mul_pos (Nat.mul_pos c0 (by omega)) (by omega)
  obtain ⟨k, hk⟩ : ∃ k, k = cR * (c₀ * G) ^ 3 + cR * (c₀ * G * (2 * h)) ^ 2 + 1 := ⟨_, rfl⟩
  rw [← hk] at b2
  obtain ⟨q, hq⟩ : ∃ q, q = c₀ * (2 * h) + cR * (c₀ * G) ^ 3 := ⟨_, rfl⟩
  rw [← hq] at b3
  have q1 : c₀ * (2 * h) ≤ q := hq ▸ Nat.le_add_right _ _
  have q2 : cR * (c₀ * G) ^ 3 ≤ q := hq ▸ Nat.le_add_left _ _
  have q0 : 0 < q := lt_of_lt_of_le (Nat.mul_pos c0 (by omega)) q1
  have k1 : cR * (c₀ * G) ^ 3 + cR * (c₀ * G * (2 * h)) ^ 2 ≤ k := hk ▸ Nat.le_succ _
  have k0 : 0 < k := hk ▸ Nat.succ_pos _
  clear hk hq
  generalize c₀ * (2 * h) * G = A at *
  generalize Fintype.card P' = m' at *
  generalize Fintype.card P = m at *
  refine ⟨k, A * (2 * (A + 1)), k0, Nat.mul_pos A0 (by omega), b2, fun f lam hlam hf => ?_⟩
  have l1 : c₀ * m' ≤ lam := le_trans (Nat.mul_le_mul_right _ (le_trans (by omega) (Nat.lt_two_pow_self (n := h)).le)) hlam
  have t1 : 2 * (q * (2 * h + 2)) * 2 ^ h ≤ lam :=
    le_trans (Nat.mul_le_mul ((Nat.le_mul_of_pos_right _ (by omega)).trans b3) wide) hlam
  obtain ⟨W, hW⟩ : ∃ W, W = lam / m' + 1 := ⟨_, rfl⟩
  have cW : c₀ ≤ W := hW ▸ ((Nat.le_div_iff_mul_le m0).2 l1).trans (Nat.le_succ _)
  have s1 : lam ≤ m' * W := hW ▸ (Nat.lt_mul_div_succ _ m0).le
  have s2 : m' * W ≤ 2 * lam := by
    have a := Nat.mul_div_le lam m'
    have b : m' ≤ c₀ * m' := Nat.le_mul_of_pos_left _ c0
    rw [hW, mul_add, mul_one]
    omega
  have s3 : k * f ≤ m * W := Nat.le_of_mul_le_mul_left ((hf.trans s1).trans_eq (by rw [hP', mul_assoc])) r0
  have s4 : m * W ≤ m' * W := Nat.mul_le_mul_right _ mm
  have s5 : f ≤ k * f := Nat.le_mul_of_pos_left _ k0
  have s6 : W ≤ (A + 1) * W := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have s7 : m' * W ≤ m' * ((A + 1) * W) := Nat.mul_le_mul_left _ s6
  have s8 : lam + A * (m' * W) ≤ m' * ((A + 1) * W) := (Nat.add_le_add_right s1 _).trans_eq (by ring)
  have s9 : m' * ((A + 1) * W) ≤ lam * (2 * (A + 1)) :=
    (le_of_eq (by ring)).trans ((Nat.mul_le_mul_left (A + 1) s2).trans_eq (by ring))
  have s10 : A * (m' * ((A + 1) * W)) ≤ lam * (A * (2 * (A + 1))) := (Nat.mul_le_mul_left A s9).trans_eq (by ring)
  clear hW
  obtain ⟨B, hB⟩ := mask₀ W (m' * W) cW le_rfl s4 (Fin lam) (Fin k × Fin f) (Fin (A * (m' * W)))
    ((Fintype.card_fin _).trans_le s1) (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact s3)
    ((out₀ W).trans (Fintype.card_fin _).ge)
  obtain ⟨B', hB'⟩ := mask₁ ((A + 1) * W) (m' * ((A + 1) * W)) (cW.trans s6) (Nat.mul_le_mul_right _ mm) le_rfl
    (Fin f) (Fin lam ⊕ Fin (A * (m' * W))) (Fin (lam * (A * (2 * (A + 1)))))
    ((Fintype.card_fin _).trans_le ((s5.trans s3).trans (Nat.mul_le_mul_left _ s6)))
    (by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; exact s8)
    (((out₁ _).trans s10).trans (Fintype.card_fin _).ge)
  have cov : m' * ((A + 1) * W) ≤ 2 ^ (2 * h) * (m' * ((A + 1) * W) / 2 ^ (2 * h) + 1) :=
    (Nat.lt_mul_div_succ _ (Nat.two_pow_pos _)).le
  have low := Nat.mul_div_le (m' * ((A + 1) * W)) (2 ^ (2 * h))
  have dv : m' * W / 2 ^ (2 * h) ≤ m' * ((A + 1) * W) / 2 ^ (2 * h) := Nat.div_le_div_right s7
  have ref := Re (Fin lam) (Fin f) (Fin k) _ _ (c₀ * G) (2 * h) (m' * W) (m' * ((A + 1) * W))
    (q * (m' * ((A + 1) * W) / 2 ^ (2 * h) + 1)) B B'
    (le_trans G2 (Nat.le_mul_of_pos_left _ c0)) (by omega)
    (fMask_more hB (Nat.mul_le_mul q1 (Nat.succ_le_succ dv))) (fMask_more hB' (Nat.mul_le_mul_right _ q1))
    (by rw [Fintype.card_fin, Fintype.card_fin]; exact s3.trans s4) s7
    (by rw [Fintype.card_fin, Fintype.card_fin]; exact s8) (by rw [Fintype.card_fin]; exact k1) (Nat.mul_le_mul_right _ q2)
  clear hB hB' dv
  generalize m' * ((A + 1) * W) / 2 ^ (2 * h) = x at *
  have few {s : ℕ} (hs : s ≤ m' * W) : #(univ.filter fun E : Finset (Fin s) => #E ≤ q * (x + 1)) ≤ 2 ^ (lam / 2 ^ h) := by
    refine (ballSt (Fin s) (2 * h) _ ?_).trans (two_pow_le ((Nat.le_div_iff_mul_le (Nat.two_pow_pos h)).2 ?_))
    · rw [Fintype.card_fin]
      exact ((hs.trans s7).trans cov).trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ q0))
    · have t2 : 2 * (q * (2 * h + 2)) * 2 ^ h * x ≤ lam := by
        refine Nat.le_of_mul_le_mul_left ?_ (Nat.two_pow_pos (2 * h))
        calc _ = 2 * (q * (2 * h + 2)) * 2 ^ h * (2 ^ (2 * h) * x) := by ring
          _ ≤ 2 * (q * (2 * h + 2)) * 2 ^ h * (lam * (2 * (A + 1))) := Nat.mul_le_mul_left _ (low.trans s9)
          _ = 2 * (q * (2 * h + 2)) * (2 * (A + 1)) * (2 ^ h * lam) := by ring
          _ ≤ 2 ^ h * (2 ^ h * lam) := Nat.mul_le_mul_right _ b3
          _ = _ := by rw [two_mul, pow_add, mul_assoc]
      have t3 : 2 * (q * (x + 1) * (2 * h + 2) * 2 ^ h) = 2 * (q * (2 * h + 2)) * 2 ^ h * x +
        2 * (q * (2 * h + 2)) * 2 ^ h := by ring
      omega
  exact ⟨A * (m' * W), (Nat.mul_le_mul_left A s7).trans s10, B, B', q * (x + 1), ref, few s1, few ((s5.trans s3).trans s4)⟩

/-- The same with the tiles of *Three XORs*, which have about 2^(8 l) bits for l = 2^(23 w). -/
theorem tiled_referees : ∀ᶠ w in atTop, ∃ k U, 0 < k ∧ 0 < U ∧ k * U ≤ 2 ^ 2 ^ (4 * w) ∧
    ∀ f lam, 2 ^ (11 * 2 ^ (23 * w)) ≤ lam → 2 ^ (22 * w * 2 ^ (22 * w)) * (k * f) ≤ lam →
      Halving.Ref k lam f U (2 ^ (lam / 2 ^ (2 * 2 ^ (23 * w)))) := by
  obtain ⟨c, fin⟩ := referees_of_tiles
  have ev : ∀ᶠ w : ℕ in atTop, (c + 24) * (w + 1) ≤ 2 ^ w := by growth
  filter_upwards [rectSt (maskSt stepSt), ev] with w ⟨P, P', L, L', _, _, _, _, B, B', cP, cP', hB, hB', cL, cL'⟩ big
  have a1 : c + 24 ≤ 2 ^ w := (Nat.le_mul_of_pos_right _ (Nat.succ_pos w)).trans big
  have a2 : 24 * (w + 1) ≤ 2 ^ w := (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)).trans big
  have a3 : 2 * (2 * 2 ^ (23 * w)) + 2 ≤ 2 ^ (23 * w + 3) := by
    have := Nat.two_pow_pos (23 * w)
    rw [pow_add, show (2 : ℕ) ^ 3 = 8 from rfl]
    generalize 2 ^ (23 * w) = y at *
    omega
  have a4 : c * (2 * (2 * 2 ^ (23 * w)) + 2) ≤ 2 ^ 2 ^ (3 * w) := by
    refine (Nat.mul_le_mul ((Nat.le_add_right c 24).trans a1) a3).trans ?_
    rw [← pow_add]
    exact two_pow_le (le_trans (le_trans (by omega) a2) (two_pow_le (by omega)))
  have top : (c * (2 * (2 * 2 ^ (23 * w)) + 2) * 2 ^ 2 ^ (3 * w)) ^ 9 ≤ 2 ^ 2 ^ (4 * w) := by
    refine (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ a4) 9).trans ?_
    rw [← pow_add, ← pow_mul, show 4 * w = 3 * w + w by omega, pow_add 2 (3 * w) w]
    refine two_pow_le (le_trans (le_of_eq (show _ = 2 ^ (3 * w) * 18 by ring)) (Nat.mul_le_mul_left _ (le_trans (by omega) a1)))
  have up {i : ℕ} (hi : i ≤ 23 * w) : 2 ^ i ≤ 2 * 2 ^ (23 * w) := (two_pow_le hi).trans (Nat.le_mul_of_pos_left _ two_pos)
  obtain ⟨k, U, k1, U1, kU, ref⟩ := fin P P' L L' (2 * 2 ^ (23 * w)) _ _ B B'
    (by rw [cP, ← mul_assoc, show 2 * 2 = 4 from rfl]) cP' hB hB' cL cL'
    (Nat.two_pow_pos _) (two_pow_le (i := 1) (Nat.two_pow_pos _)) (((Nat.le_add_right c 24).trans a1).trans (up (by omega)))
    (top.trans (two_pow_le (up (by omega))))
  refine ⟨k, U, k1, U1, kU.trans top, fun f lam long => ref f lam (le_trans ?_ long)⟩
  have ratio : 22 * w * 2 ^ (22 * w) ≤ 2 ^ (23 * w) := by
    rw [show 23 * w = w + 22 * w by omega, pow_add]
    exact Nat.mul_le_mul_right _ (by omega)
  rw [cP', cP, show ∀ s, 4 ^ s = 2 ^ (2 * s) from fun s => (pow_mul 2 2 s).symm, ← pow_add, ← pow_add]
  exact two_pow_le (by omega)

end LearningDnf.Identity
