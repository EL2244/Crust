import ThreeXors.Background.Circuits.AffineMapsOfGroups
import ThreeXors.Background.RandomizedEncodings.PolynomialTimeLocalEncoding
import ThreeXors.Pads.TwoPartDecomposition.DecompositionAndItsSteps

/-! # A lookup matrix gives pads

The constants are chosen consistently (`lookups_give_pads`, a form of Lemma 29.13). A wider tree has more coordinates
and needs more lookups, and more lookups have a larger overhead, which calls for a wider tree. The cycle closes because
the overhead is eventually below every fixed power of the number of lookups. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 2048
namespace Pke.Halving
open Filter Pke.LookupMatrices

/-- A digest with small dimension bounds gives a two-part decomposition of `K ≤ 2 ^ κ` lookups whose second exponent is
`z` plus a constant, for blocks of `z + 1` to `2 X z` bits. This takes the place of Theorem 17.4. -/
theorem loop_scales (Ga : ManyLookups) {K Km κ T f τ X z l : ℕ} (hT : 0 < T) (hK : K ≤ Km)
    (hKm : Km = 2 ^ κ) (hX : 0 < X) (hl : 4 * X * ((κ + 3) * Km) ≤ 2 ^ l) (lo : z + 1 ≤ f)
    (hi : f ≤ 2 * (X * z)) (hz : 2 * ((κ + 2) * Km * (κ + 2)) ≤ z)
    (mg : FMerge K f T (f * τ) (2 ^ (f / 2 ^ l)) (2 ^ (f / 2 ^ l))) :
    TwoPartDecomposition K f (Option (Fin (κ + 1 + 1) × Fin T)) (f * ((κ + 2) * τ + 1))
      (κ + 1 + (κ + 2) * Km * (κ + 2) + Km * (T + 3) + z) := by
  -- The exponent q of the dimension bounds is so small that K q is a fraction of z.
  have d : f / 2 ^ l * 2 ^ l ≤ f := Nat.div_mul_le_self _ _
  generalize f / 2 ^ l = q at *
  have m1 : X * (4 * ((κ + 3) * Km * q)) ≤ f := le_trans (le_of_eq (by ring)) ((Nat.mul_le_mul_left q hl).trans d)
  have m3 : 4 * ((κ + 3) * Km * q) ≤ 2 * z := Nat.le_of_mul_le_mul_left (m1.trans (hi.trans (le_of_eq (by ring)))) hX
  have m4 : (κ + 3) * K * q ≤ (κ + 3) * Km * q := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hK)
  have m5 : (κ + 2) * K * (κ + 2) ≤ (κ + 2) * Km * (κ + 2) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hK)
  have m6 : K * (T + 3) ≤ Km * (T + 3) := Nat.mul_le_mul_right _ hK
  have e1 : (κ + 1 + 1) * K * (q + (κ + 1) + 1) + K * q = (κ + 3) * K * q + (κ + 2) * K * (κ + 2) := by ring
  have e2 : K * (q + T + 3) = K * q + K * (T + 3) := by ring
  have e3 : f * ((κ + 2) * τ + 1) = (κ + 1 + 1) * (f * τ) + f := by ring
  -- What remains are the two conditions on the exponents in Lemma 17.18.
  refine Ga K f T _ q q (κ + 1) _ _ hT (hK.trans_lt (hKm ▸ Nat.pow_lt_pow_right one_lt_two κ.lt_succ_self)) mg ?_ ?_
  · omega
  · omega

/-- For large `w`, the choice `g = 2 ^ (22 w + 2)` and `2 ^ j = g ^ g` meets all the constraints. One digest serves the
`2 ^ κ` lookups, the products over its blocks can be reduced to at most `g` factors, its overhead is below `2 ^ j`, and
its dimension bounds are small enough for `loop_scales`. -/
theorem pad_constants_consistent {w x E T τ g j κ : ℕ} (c1 : (3 * x + 1) * (E * (4 * (22 * w + 2)) + 3) + 3 ≤ 2 ^ w)
    (c2 : 23 * w + 2 ≤ 2 ^ w) (c3 : 5 ≤ w) (hT : T ≤ 2 ^ 2 ^ (6 * w + 1)) (hτ : τ ≤ 2 ^ (23 * w * 2 ^ (22 * w)))
    (hg : g = 2 ^ (22 * w + 2)) (hj : j = (22 * w + 2) * g) (hκ : κ = x * (E * j + 3)) :
    κ ≤ 2 ^ (23 * w) ∧ (κ + 1 + 1) * T + 1 < 2 ^ 2 ^ (6 * w + 2) ∧ 256 * (2 ^ (6 * w + 2) + 1) ^ 3 ≤ g ∧ g ≤ j ∧
      (κ + 2) * τ + 1 + 1 ≤ 2 ^ j ∧ 4 * 2 ^ (E * j) * ((κ + 3) * 2 ^ κ) ≤ 2 ^ 2 ^ (23 * w) := by
  have pw {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  have two {p a : ℕ} (h : p ≤ 2 ^ a) : p + 1 + 1 ≤ 2 ^ (a + 2) := by
    have := Nat.two_pow_pos a
    rw [pow_add]; omega
  -- With y = 2 ^ (22 w), the numbers j and κ are of the order w y, far below 2 ^ (23 w) = 2 ^ w y.
  obtain ⟨y, hy⟩ : ∃ y, y = 2 ^ (22 * w) := ⟨_, rfl⟩
  have y0 : 0 < y := hy ▸ Nat.two_pow_pos _
  have gy : g = 4 * y := by rw [hg, hy, pow_add]; omega
  have el : 2 ^ (23 * w) = 2 ^ w * y := by rw [hy, ← pow_add]; congr 1; omega
  have main : 3 * κ + (E * j + 3) + 3 ≤ 2 ^ (23 * w) := by
    rw [el]
    refine le_trans ?_ (Nat.mul_le_mul_right y c1)
    have a : E * j + 3 ≤ (E * (4 * (22 * w + 2)) + 3) * y := by
      have : (E * (4 * (22 * w + 2)) + 3) * y = E * j + 3 * y := by rw [hj, gy]; ring
      omega
    have b := Nat.mul_le_mul_left (3 * x + 1) a
    have c : (3 * x + 1) * (E * j + 3) = 3 * κ + (E * j + 3) := by rw [hκ]; ring
    rw [add_mul, mul_assoc (3 * x + 1)]
    omega
  have k2 : κ + 2 ≤ 2 ^ (23 * w) := by omega
  refine ⟨by omega, ?_, ?_, hj ▸ Nat.le_mul_of_pos_left _ (by omega), ?_, ?_⟩
  -- The number of blocks.
  · refine lt_of_lt_of_le (Nat.lt_succ_self _) ((two ((Nat.mul_le_mul k2 hT).trans (pow_add ..).ge)).trans (pw ?_))
    have a := pw (show w ≤ 6 * w + 1 by omega)
    rw [pow_succ 2 (6 * w + 1)]
    omega
  -- The exponent of the cost of reducing the number of factors.
  · have a : 2 ^ (6 * w + 2) + 1 ≤ 2 ^ (6 * w + 3) := by
      have := Nat.two_pow_pos (6 * w + 2)
      rw [pow_succ 2 (6 * w + 2)]; omega
    calc _ ≤ 2 ^ 8 * (2 ^ (6 * w + 3)) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left a 3)
      _ = 2 ^ (8 + (6 * w + 3) * 3) := by rw [← pow_mul, ← pow_add]
      _ ≤ _ := hg ▸ pw (by omega)
  -- The overhead of the digests.
  · refine (two ((Nat.mul_le_mul k2 hτ).trans (pow_add ..).ge)).trans (pw ?_)
    have a : w ≤ w * y := Nat.le_mul_of_pos_right _ y0
    have b : j = 88 * (w * y) + 8 * y := by rw [hj, gy]; ring
    rw [← hy, mul_assoc]
    omega
  -- The saving in the dimension bounds.
  · calc _ ≤ 2 ^ 2 * 2 ^ (E * j) * (2 ^ (κ + 3) * 2 ^ κ) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le)
      _ = 2 ^ (2 + E * j + (κ + 3 + κ)) := by rw [← pow_add, ← pow_add, ← pow_add]
      _ ≤ _ := pw (by omega)

/-- Take the digest for a large `w`, derive the two-part decomposition and the reduction of the number of factors, and
let `z` exceed all the constants that these produce. -/
theorem lookups_give_pads (Me : OneLookup) (Ga : ManyLookups) (Py : FewerFactors)
    (Pa : Halving.DecompositionGivesPads) : LookupsGivePads := by
  intro E x j₀
  have pw {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  -- Take a large w and its digest.
  have e1 : ∀ᶠ w : ℕ in atTop, (3 * x + 1) * (E * (4 * (22 * w + 2)) + 3) + 3 ≤ 2 ^ w := by growth
  have e2 : ∀ᶠ w : ℕ in atTop, 23 * w + 2 ≤ 2 ^ w := by growth
  obtain ⟨w, ⟨T, τ, f₀, T0, hT, hτ, digest⟩, c1, c2, c3⟩ :=
    (Me.and (e1.and (e2.and (eventually_ge_atTop (j₀ + 5))))).exists
  -- The tree has the width 2 ^ j = g ^ g, and there are 2 ^ κ lookups.
  obtain ⟨g, hg⟩ : ∃ g, g = 2 ^ (22 * w + 2) := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, j = (22 * w + 2) * g := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = x * (E * j + 3) := ⟨_, rfl⟩
  obtain ⟨lookups_le, blocks_lt, cost_le, g_le, overhead_le, saving⟩ :=
    pad_constants_consistent c1 c2 (by omega) hT hτ hg hj hκ
  have gw : 22 * w + 2 < g := hg ▸ Nat.lt_two_pow_self
  have gg : g ^ g = 2 ^ j := by
    calc g ^ g = (2 ^ (22 * w + 2)) ^ g := congrArg (· ^ g) hg
      _ = _ := by rw [← pow_mul, hj]
  -- Reduce the number of factors, which starts at one for each block.
  have cL : Fintype.card (Option (Fin (κ + 1 + 1) × Fin T)) = (κ + 1 + 1) * T + 1 := by simp
  obtain ⟨Pl, _, _, terms, cP, pl⟩ := Py (Option (Fin (κ + 1 + 1) × Fin T)) _ (cL ▸ blocks_lt)
  have g2 : g ≤ g ^ 2 := Nat.le_self_pow two_ne_zero g
  have j4 : 4 ≤ 2 ^ j := pw (i := 2) (by omega)
  obtain ⟨Km, hKm⟩ : ∃ Km, Km = 2 ^ κ := ⟨_, rfl⟩
  rw [← hKm] at saving
  -- Let z exceed all these constants, and apply Theorem 18.27.
  refine ⟨j, by omega, g, by omega, gg.le,
    f₀ + (κ + 1 + 2 * ((κ + 2) * Km * (κ + 2)) + Km * (T + 3)) + terms + ((κ + 1 + 1) * T + 1),
    fun z hz K hK Lv Lv' look room => ?_⟩
  rw [← hκ, ← hKm] at hK
  have zu : 4 * z ≤ 2 ^ j * z := Nat.mul_le_mul_right _ j4
  exact Pa _ Pl _ g _ _ terms ((κ + 2) * τ + 1) K z z z (κ + 1 + (κ + 2) * Km * (κ + 2) + Km * (T + 3) + z) Lv Lv' pl
    (by omega) (by omega) ((pw (cost_le.trans g_le)).trans gg.ge) (overhead_le.trans gg.ge)
    (by omega) (by omega) (by omega) (by omega)
    (fun f a b => loop_scales Ga T0 hK hKm (Nat.two_pow_pos _) saving a b (by omega)
      (digest K (hK.trans (hKm ▸ pw lookups_le)) f (by omega))) look room

end Pke.Halving
