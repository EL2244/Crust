import ThreeXors.Background.Circuits.AffineMapsOfGroups
import ThreeXors.Background.RandomizedEncodings.PolynomialTimeLocalEncoding
import ThreeXors.Pads.TwoPartDecomposition.DecompositionAndItsSteps
import ThreeXors.Pads.TwoPartDecomposition.ParityCheckMatrices
import ThreeXors.Pads.TwoPartDecomposition.RefereeAndPlayers

/-! # The maps for the referee and the players

A form of Corollary 17.12 (`refSt`). The two short exposing maps are extended to long strings, one for the referee and
one for the players, and Lemma 17.11 is applied to them. -/

open scoped Classical

noncomputable section
namespace Pke.Halving
open Filter Finset Pke.NormalForm Pke.LookupMatrices

/-- The bound on the degree of the coefficients may be raised. -/
theorem fMask_more {I J L : Type} [Fintype I] [Finite J] {g l M ρ ρ' : ℕ} {B : (I → F2) →ₗ[F2] (J → F2) →ₗ[F2] (L → F2)}
    (h : FMask g l M ρ B) (le : ρ ≤ ρ') : FMask g l M ρ' B := fun T S a b c =>
  let ⟨V, z, e⟩ := h T S a b c
  ⟨V, fun E hE => z E (le.trans_lt hE), e⟩

/-- The size of a team, the stretch of the maps and the loss in the number of coefficients are bounded by a fixed power
of `L` and of the exposing degree `G`. -/
theorem ref_nums {c₀ cR L G Y : ℕ} (hG : 1 ≤ G) (hY : Y = (c₀ + cR + 2) * (L + 2) * G) :
    c₀ * L * G ≤ Y ^ 9 ∧
    (cR * (c₀ * G) ^ 3 + cR * (c₀ * G * L) ^ 2 + 1) * (c₀ * L * G * (2 * (c₀ * L * G + 1))) ≤ Y ^ 9 ∧
    2 * ((c₀ * L + cR * (c₀ * G) ^ 3) * (L + 2)) * (2 * (c₀ * L * G + 1)) ≤ Y ^ 9 := by
  -- Each ingredient is at most Y.
  have a1 : c₀ * L * G ≤ Y := by rw [hY]; gcongr <;> omega
  have a0 : (c₀ + cR + 2) * (L + 2) ≤ Y := by rw [hY]; exact Nat.le_mul_of_pos_right _ hG
  have a2 : c₀ * G ≤ Y := by
    rw [hY]; exact Nat.mul_le_mul_right _ (le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega)))
  have a3 : cR ≤ Y := le_trans (le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))) a0
  have a4 : L + 2 ≤ Y := le_trans (Nat.le_mul_of_pos_left _ (by omega)) a0
  have a5 : 4 ≤ Y := le_trans (Nat.mul_le_mul (show 2 ≤ c₀ + cR + 2 by omega) (show 2 ≤ L + 2 by omega)) a0
  have a6 : c₀ * L ≤ Y := (Nat.le_mul_of_pos_right _ hG).trans a1
  have pw {i j : ℕ} (h : i ≤ j) : Y ^ i ≤ Y ^ j := Nat.pow_le_pow_right (by omega) h
  have up (i : ℕ) : 4 * Y ^ i ≤ Y ^ (i + 1) := by rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left _ a5
  -- So the size of a team is at most Y ^ 6.
  have b1 : cR * (c₀ * G) ^ 3 ≤ Y ^ 4 := (Nat.mul_le_mul a3 (Nat.pow_le_pow_left a2 3)).trans_eq (by ring)
  have b2 : cR * (c₀ * G * L) ^ 2 ≤ Y ^ 5 :=
    (Nat.mul_le_mul a3 (Nat.pow_le_pow_left (Nat.mul_le_mul a2 (show L ≤ Y by omega)) 2)).trans_eq (by ring)
  have one (i : ℕ) : 1 ≤ Y ^ i := Nat.pow_pos (by omega)
  have k : cR * (c₀ * G) ^ 3 + cR * (c₀ * G * L) ^ 2 + 1 ≤ Y ^ 6 := by
    have h1 : 4 * Y ^ 5 ≤ Y ^ 6 := up 5
    have := pw (show 4 ≤ 5 by omega); have := one 5; omega
  generalize cR * (c₀ * G) ^ 3 + cR * (c₀ * G * L) ^ 2 + 1 = k' at *
  -- The remaining factors are at most Y ^ 2 and Y ^ 6.
  have W : 2 * (c₀ * L * G + 1) ≤ Y * Y := le_trans (show _ ≤ 4 * Y by omega) (Nat.mul_le_mul_right _ a5)
  have Q : 2 * ((c₀ * L + cR * (c₀ * G) ^ 3) * (L + 2)) ≤ Y ^ 6 := by
    have h0 : c₀ * L + cR * (c₀ * G) ^ 3 ≤ 2 * Y ^ 4 := by
      have := pw (show 1 ≤ 4 by omega); rw [pow_one] at this; omega
    have h1 : 4 * Y ^ 5 ≤ Y ^ 6 := up 5
    exact le_trans ((Nat.mul_le_mul_left _ (Nat.mul_le_mul h0 a4)).trans_eq (by ring)) h1
  exact ⟨a1.trans (Nat.le_self_pow (by omega) Y), (Nat.mul_le_mul k (Nat.mul_le_mul a1 W)).trans_eq (by ring),
    ((Nat.mul_le_mul Q W).trans_eq (show _ = Y ^ 8 by ring)).trans (pw (by omega))⟩

/-- Corollary 17.12 for any pair of short `G`-exposing maps, whose two lengths have the ratio `r`. The size of a team
times the stretch is polynomial in `h` and `G`, while a factor `2 ^ h` is saved in the exponent of the number of
coefficients. -/
theorem ref_of_short_exposing_maps (Lo : LongExposingMaps) :
    ∃ c, ∀ (P P' L L' : Type) [Fintype P] [Fintype P'] [Fintype L] [Fintype L'] (h r G : ℕ)
        (B₀ : (P' → F2) →ₗ[F2] (P → F2) →ₗ[F2] (L → F2)) (B₁ : (P → F2) →ₗ[F2] (P' → F2) →ₗ[F2] (L' → F2)),
      4 ^ (2 * h) ≤ Fintype.card P → Fintype.card P' = r * Fintype.card P → IsMask G B₀ → IsMask G B₁ →
      Fintype.card L ≤ G * Fintype.card P' → Fintype.card L' ≤ G * Fintype.card P' →
      0 < r → 2 ≤ G → c ≤ h → (c * (2 * h + 2) * G) ^ 9 ≤ 2 ^ h →
      ∃ k U lo, 1 ≤ k ∧ 1 ≤ U ∧ k * U ≤ (c * (2 * h + 2) * G) ^ 9 ∧
        ∀ f lam, lo ≤ lam → r * (k * f) ≤ lam → Ref k lam f U (2 ^ (lam / 2 ^ h)) := by
  classical
  have pw {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  obtain ⟨c₀, c0, Lo⟩ := Lo
  obtain ⟨cR, Re⟩ := refereeSt
  refine ⟨c₀ + cR + 2, fun P P' L L' _ _ _ _ h r G B₀ B₁ hP hP' hB₀ hB₁ cL cL' r0 G2 hc top => ?_⟩
  obtain ⟨b1, b2, b3⟩ := ref_nums (c₀ := c₀) (cR := cR) (L := 2 * h) (G := G) (by omega) rfl
  have mm : Fintype.card P ≤ Fintype.card P' := hP' ▸ Nat.le_mul_of_pos_left _ r0
  have m0 : 0 < Fintype.card P' := lt_of_lt_of_le (Nat.pow_pos (by omega)) (hP.trans mm)
  -- Lemma 17.10, with l = 2 h, extends both short maps to long strings.
  have fit : c₀ * (2 * h) * G ≤ 2 ^ (2 * h) := (b1.trans top).trans (pw (by omega))
  have mask₀ := fun W M => Lo (2 * h) G W M P' P L B₀ hB₀ (by omega) (by omega) fit (hP.trans mm) hP
  have mask₁ := fun W M => Lo (2 * h) G W M P P' L' B₁ hB₁ (by omega) (by omega) fit hP (hP.trans mm)
  have out {W x : ℕ} (hx : x ≤ G * Fintype.card P') : c₀ * (2 * h) * W * x ≤ c₀ * (2 * h) * G * (Fintype.card P' * W) :=
    (Nat.mul_le_mul_left _ hx).trans_eq (by ring)
  have out₀ := fun W => @out W _ cL
  have out₁ := fun W => @out W _ cL'
  clear out cL cL' hP fit b1
  replace b3 := b3.trans top
  clear top
  have A0 : 0 < c₀ * (2 * h) * G := Nat.mul_pos (Nat.mul_pos c0 (by omega)) (by omega)
  -- A team has k players, and a long map has A outputs for each bit of its longer argument. The coefficients will have
  -- a degree of about q / 2 ^ l times that length.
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
  refine ⟨k, A * (2 * (A + 1)), c₀ * m' + 2 * (q * (2 * h + 2)) * 2 ^ h, k0, Nat.mul_pos A0 (by omega), b2,
    fun f lam hlam hf => ?_⟩
  have l1 : c₀ * m' ≤ lam := le_trans (Nat.le_add_right _ _) hlam
  have t1 : 2 * (q * (2 * h + 2)) * 2 ^ h ≤ lam := le_trans (Nat.le_add_left _ _) hlam
  -- Round the length of the list up to m' W. The team then fits into m W bits.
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
  -- The referee's map takes the list and the team.
  obtain ⟨B, hB⟩ := mask₀ W (m' * W) cW le_rfl s4 (Fin lam) (Fin k × Fin f) (Fin (A * (m' * W)))
    ((Fintype.card_fin _).trans_le s1) (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact s3)
    ((out₀ W).trans (Fintype.card_fin _).ge)
  -- A player's map takes a block, and the list together with the first masking string.
  obtain ⟨B', hB'⟩ := mask₁ ((A + 1) * W) (m' * ((A + 1) * W)) (cW.trans s6) (Nat.mul_le_mul_right _ mm) le_rfl
    (Fin f) (Fin lam ⊕ Fin (A * (m' * W))) (Fin (lam * (A * (2 * (A + 1)))))
    ((Fintype.card_fin _).trans_le ((s5.trans s3).trans (Nat.mul_le_mul_left _ s6)))
    (by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; exact s8)
    (((out₁ _).trans s10).trans (Fintype.card_fin _).ge)
  -- Lemma 17.11 applies to the two maps.
  have cov : m' * ((A + 1) * W) ≤ 2 ^ (2 * h) * (m' * ((A + 1) * W) / 2 ^ (2 * h) + 1) :=
    (Nat.lt_mul_div_succ _ (Nat.two_pow_pos _)).le
  have low := Nat.mul_div_le (m' * ((A + 1) * W)) (2 ^ (2 * h))
  have dv : m' * W / 2 ^ (2 * h) ≤ m' * ((A + 1) * W) / 2 ^ (2 * h) := Nat.div_le_div_right s7
  have ref := Re (Fin lam) (Fin f) (Fin k) _ _ (c₀ * G) (2 * h) (m' * W) (m' * ((A + 1) * W))
    (q * (m' * ((A + 1) * W) / 2 ^ (2 * h) + 1)) B B'
    (le_trans G2 (Nat.le_mul_of_pos_left _ c0)) (by omega)
    (fMask_more hB (Nat.mul_le_mul q1 (Nat.succ_le_succ dv))) (fMask_more hB' (Nat.mul_le_mul_right _ q1))
    (by rw [Fintype.card_fin, Fintype.card_fin]; exact s3.trans s4) s7
    (by rw [Fintype.card_fin, Fintype.card_fin]; exact s8) (by rw [Fintype.card_fin]; exact k1)
    (Nat.mul_le_mul_right _ q2)
  clear hB hB' dv
  generalize m' * ((A + 1) * W) / 2 ^ (2 * h) = x at *
  -- There are few monomials of the degree of the coefficients.
  have few {s : ℕ} (hs : s ≤ m' * W) :
      #(univ.filter fun E : Finset (Fin s) => #E ≤ q * (x + 1)) ≤ 2 ^ (lam / 2 ^ h) := by
    refine (ballSt (Fin s) (2 * h) _ ?_).trans (pw ((Nat.le_div_iff_mul_le (Nat.two_pow_pos h)).2 ?_))
    · rw [Fintype.card_fin]
      exact ((hs.trans s7).trans cov).trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ q0))
    · have t2 : 2 * (q * (2 * h + 2)) * 2 ^ h * x ≤ lam := by
        refine Nat.le_of_mul_le_mul_left ?_ (Nat.two_pow_pos (2 * h))
        calc _ = 2 * (q * (2 * h + 2)) * 2 ^ h * (2 ^ (2 * h) * x) := by ring
          _ ≤ 2 * (q * (2 * h + 2)) * 2 ^ h * (lam * (2 * (A + 1))) := Nat.mul_le_mul_left _ (low.trans s9)
          _ = 2 * (q * (2 * h + 2)) * (2 * (A + 1)) * (2 ^ h * lam) := by ring
          _ ≤ 2 ^ h * (2 ^ h * lam) := Nat.mul_le_mul_right _ b3
          _ = _ := by rw [two_mul, pow_add, mul_assoc]
      have t3 : 2 * (q * (x + 1) * (2 * h + 2) * 2 ^ h) =
          2 * (q * (2 * h + 2)) * 2 ^ h * x + 2 * (q * (2 * h + 2)) * 2 ^ h := by ring
      omega
  exact ⟨A * (m' * W), (Nat.mul_le_mul_left A s7).trans s10, B, B', q * (x + 1), ref, few s1,
    few ((s5.trans s3).trans s4)⟩

/-- Apply `ref_of_short_exposing_maps` to the maps of Lemma 17.7, with `h = 2 * 2 ^ (23 w)`. -/
theorem refSt (Re : ShortExposingMaps) (Lo : LongExposingMaps) : RefereeMapsExist := by
  have pw {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  obtain ⟨c, fin⟩ := ref_of_short_exposing_maps Lo
  have ev : ∀ᶠ w : ℕ in atTop, (c + 24) * (w + 1) ≤ 2 ^ w := by growth
  filter_upwards [Re, ev] with w ⟨P, P', L, L', _, _, _, _, B, B', cP, cP', hB, hB', cL, cL'⟩ big
  -- The polynomial in h and the exposing degree is at most 2 ^ 2 ^ (4 w).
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
    exact pw (le_trans (le_trans (by omega) a2) (pw (by omega)))
  have top : (c * (2 * (2 * 2 ^ (23 * w)) + 2) * 2 ^ 2 ^ (3 * w)) ^ 9 ≤ 2 ^ 2 ^ (4 * w) := by
    refine (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ a4) 9).trans ?_
    rw [← pow_add, ← pow_mul, show 4 * w = 3 * w + w by omega, pow_add 2 (3 * w) w]
    refine pw (le_trans (le_of_eq (show _ = 2 ^ (3 * w) * 18 by ring)) (Nat.mul_le_mul_left _ (le_trans (by omega) a1)))
  -- This is far below 2 ^ h.
  have up {i : ℕ} (hi : i ≤ 23 * w) : 2 ^ i ≤ 2 * 2 ^ (23 * w) := (pw hi).trans (Nat.le_mul_of_pos_left _ two_pos)
  obtain ⟨k, U, lo, k1, U1, kU, ref⟩ :=
    fin P P' L L' (2 * 2 ^ (23 * w)) _ _ B B' (by rw [cP, ← mul_assoc, show 2 * 2 = 4 from rfl]) cP' hB hB' cL cL'
    (Nat.two_pow_pos _) (pw (i := 1) (Nat.two_pow_pos _)) (((Nat.le_add_right c 24).trans a1).trans (up (by omega)))
    (top.trans (pw (up (by omega))))
  exact ⟨k, U, lo, k1, U1, kU.trans top, ref⟩

end Pke.Halving
