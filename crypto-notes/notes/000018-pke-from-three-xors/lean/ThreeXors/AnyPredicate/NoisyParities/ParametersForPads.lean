import ThreeXors.AnyPredicate.NoisyParities.IteratingTheRound
import ThreeXors.Background.Circuits.AffineMapsOfGroups
import ThreeXors.Background.RandomizedEncodings.PolynomialTimeLocalEncoding

/-! # The constants for the pads

A noisy local generator gives the pads that the general theorem requires (`hasPads_of_noisy_generators`). The constants
depend on each other in a circle. Shorter pointers mean more lookups, these mean a longer digest, and the digest must
still fit in half of the address. The circle closes because the digest grows so slowly with the number of lookups
(`co_nums`).

This belongs to step 5 of the plan in `NoisySamplesAndSteps`. The main theorem does not need it. -/

open scoped Classical

set_option synthInstance.maxSize 4096
noncomputable section
namespace NoisyParity
open Pke Pke.Keys Pke.WeakPrfs.Lin Filter

/-- The decomposition of 2^κ lookups that every round uses, at the scale z. For pointers of f ≤ 2Xz bits, the referee
has 2^z terms, and the players have 2^z products up to a constant factor. -/
theorem decomposesWithDigest_at_scale (Ga : DigestDecomposesLookups) {K κ T f τ X z l : ℕ} (hT : 0 < T) (hK : K = 2 ^ κ)
    (hX : 0 < X) (hl : 4 * X * ((κ + 3) * K) ≤ 2 ^ l) (hi : f ≤ 2 * (X * z)) (hz : 2 * ((κ + 2) * K * (κ + 2)) ≤ z)
    (mg : LookupMatrices.FMerge K f T (f * τ) (2 ^ (f / 2 ^ l)) (2 ^ (f / 2 ^ l))) :
    DecomposesWithDigest K f ((κ + 2) * T + 1) (f * ((κ + 2) * τ)) z
      (κ + 1 + (κ + 2) * K * (κ + 2) + K * (T + 3) + z) := by
  have d : f / 2 ^ l * 2 ^ l ≤ f := Nat.div_mul_le_self _ _
  generalize f / 2 ^ l = q at *
  have m1 : X * (4 * ((κ + 3) * K * q)) ≤ f := le_trans (le_of_eq (by ring)) ((Nat.mul_le_mul_left q hl).trans d)
  have m3 : 4 * ((κ + 3) * K * q) ≤ 2 * z := Nat.le_of_mul_le_mul_left (m1.trans (hi.trans (le_of_eq (by ring)))) hX
  have e1 : (κ + 1 + 1) * K * (q + (κ + 1) + 1) + K * q = (κ + 3) * K * q + (κ + 2) * K * (κ + 2) := by ring
  have e2 : K * (q + T + 3) = K * q + K * (T + 3) := by ring
  rw [show f * ((κ + 2) * τ) = (κ + 1 + 1) * (f * τ) by ring]
  refine Ga K f T _ q q (κ + 1) _ _ hT (hK ▸ Nat.pow_lt_pow_right one_lt_two κ.lt_succ_self) mg ?_ ?_
  · omega
  · omega

/-- The inequalities between the constants, for large w. The digest for single lookups has T players and is τ times as
long as a pointer. There are 2^κ lookups and Ej rounds, the digest of a round is at most 2^s times as long as a pointer,
and the tree has the constant g, with g^g = 2^j. -/
theorem co_nums {w x E T τ g j s κ : ℕ} (c1 : (E + 2) * ((22 * w + (x + 2)) * 2 ^ (x + 2)) + 5 ≤ 2 ^ w)
    (c2 : 46 * w + 3 ≤ 2 ^ w) (c3 : 5 ≤ w) (hT : T ≤ 2 ^ 2 ^ (6 * w + 1)) (hτ : τ ≤ 2 ^ (23 * w * 2 ^ (22 * w)))
    (hg : g = 2 ^ (22 * w + (x + 2))) (hj : j = (22 * w + (x + 2)) * g) (hs : s = 23 * w + 23 * w * 2 ^ (22 * w))
    (hκ : κ = x * (s + 5 + 1)) :
    κ ≤ 2 ^ (23 * w) ∧
      1 + E * j * ((κ + 2) * T + 1) < 2 ^ 2 ^ (6 * w + 2) ∧ 512 * (2 ^ (6 * w + 2) + 1) ^ 3 ≤ g ∧ g ≤ j ∧
      (κ + 2) * τ ≤ 2 ^ s ∧
      2 ^ κ + 32 * 2 ^ s + 2 ≤ 2 ^ j ∧ 3 * (E * j) + 4 ≤ 2 ^ j ∧
      4 * 2 ^ (E * j) * ((κ + 3) * 2 ^ κ) ≤ 2 ^ 2 ^ (23 * w) := by
  have one {p a : ℕ} (h : p ≤ 2 ^ a) : p + 1 ≤ 2 ^ (a + 1) := by
    have := Nat.two_pow_pos a
    rw [pow_succ]; omega
  -- Both κ and j are O(w 2^(22w)), and so far below 2^(23w).
  obtain ⟨y, hy⟩ : ∃ y, y = 2 ^ (22 * w) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = 2 ^ (x + 2) := ⟨_, rfl⟩
  have y0 : 0 < y := hy ▸ Nat.two_pow_pos _
  have xR : 4 * (x + 1) ≤ R := by
    have := Nat.lt_two_pow_self (n := x)
    rw [hR, pow_add]; omega
  have gy : g = y * R := by rw [hg, hy, hR, pow_add]
  have el : 2 ^ (23 * w) = 2 ^ w * y := by rw [hy, ← pow_add]; congr 1; omega
  rw [← hy, mul_assoc] at hs hτ
  rw [← hR] at c1
  have wy : w ≤ w * y := Nat.le_mul_of_pos_right _ y0
  have jl : 88 * (x * (w * y)) + 88 * (w * y) ≤ j := by
    rw [hj, gy]
    exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul (Nat.le_add_right (22 * w) (x + 2)) (Nat.mul_le_mul_left y xR))
  have kl : κ ≤ 48 * (x * (w * y)) := by
    rw [hκ, mul_left_comm]; exact Nat.mul_le_mul_left _ (by omega)
  have main : E * j + 2 * j + 5 ≤ 2 ^ (23 * w) := by
    rw [el]
    refine le_trans ?_ (Nat.mul_le_mul_right y c1)
    have : ((E + 2) * ((22 * w + (x + 2)) * R) + 5) * y = E * j + 2 * j + 5 * y := by rw [hj, gy]; ring
    omega
  have k2 : κ + 2 ≤ 2 ^ (23 * w) := by omega
  have Ej : E * j ≤ 2 ^ (23 * w) := by omega
  refine ⟨by omega, ?_, ?_, hj ▸ Nat.le_mul_of_pos_left _ (by omega), ?_, ?_, ?_, ?_⟩
  -- The players of all the rounds number less than 2^Q, for Q = 2^(6w + 2).
  · have a := one (one ((Nat.mul_le_mul Ej (one ((Nat.mul_le_mul k2 hT).trans (pow_add ..).ge))).trans (pow_add ..).ge))
    refine lt_of_lt_of_le (by omega) (a.trans (Nat.pow_le_pow_right two_pos ?_))
    have a := Nat.pow_le_pow_right two_pos (show w ≤ 6 * w + 1 by omega)
    rw [pow_succ 2 (6 * w + 1)]
    omega
  -- The constant g is large enough for reducing that many players to a few.
  · calc _ ≤ 2 ^ 9 * (2 ^ (6 * w + 2 + 1)) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (one le_rfl) 3)
      _ = 2 ^ (9 + (6 * w + 2 + 1) * 3) := by rw [← pow_mul, ← pow_add]
      _ ≤ _ := hg ▸ Nat.pow_le_pow_right two_pos (by omega)
  -- The digest of a round is at most 2^s times as long as a pointer.
  · rw [hs, pow_add]; exact Nat.mul_le_mul k2 hτ
  -- The constant in the exponents of both parts fits below g^g.
  · have a := Nat.pow_le_pow_right two_pos (show s + 7 ≤ j by omega)
    have b := Nat.pow_le_pow_right two_pos (show κ + 1 ≤ j by omega)
    have p := Nat.two_pow_pos s
    rw [pow_add] at a b
    generalize 2 ^ s = y at *
    generalize 2 ^ κ = y' at *
    generalize 2 ^ j = w at *
    omega
  -- So does the growth of the exponents over the rounds.
  · have a := Nat.pow_le_pow_right two_pos (show 23 * w + 2 ≤ j by omega)
    rw [pow_add] at a
    generalize 2 ^ (23 * w) = y at *
    generalize 2 ^ j = w at *
    omega
  -- The coefficients for single lookups are few enough, even for 2^κ lookups and the longest pointers.
  · calc _ ≤ 2 ^ 2 * 2 ^ (E * j) * (2 ^ (κ + 3) * 2 ^ κ) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le)
      _ = 2 ^ (2 + E * j + (κ + 3 + κ)) := by rw [← pow_add, ← pow_add, ← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right two_pos (by omega)

/-- Noisy generators give pads on 2^(Ej) z coordinates at every large scale z, for arbitrarily large constants j. The
generators need advantage 1/(ez), against size 2^O(L + z). -/
theorem hasPads_of_noisy_generators (Me : Halving.OneLookup) (Ga : DigestDecomposesLookups) (Py : Halving.FewerFactors)
    (ba : NoisyTwoPartBaseAndMono) (ro : RoundLengthensAddress) (Pa : NoisyTwoPartGivesPads) {k d b x : ℕ} (hx : 0 < x)
    (ch : CompositionGivesLookupsWith k d b x) {E : ℕ} (hE : 0 < E) (j₀ : ℕ) :
    ∃ j ≥ j₀, ∃ g e, 2 ≤ g ∧ g ^ g ≤ 2 ^ j ∧ ∀ c, ∃ F z₀, ∀ (P : V k → F2) a, 2 * a ≤ b →
      ∀ z ≥ z₀, ∀ (L K : ℕ) (ε : ℝ), F * (L + z) ≤ 2 ^ z → F * (L + z) ≤ K → 0 ≤ ε → (e * z : ℕ) * ε ≤ 1 →
      NoisyGeneratorsBetween P a b d c z (2 ^ (E * j) * z) K ε →
      LookupMatrices.HasPads (2 ^ (E * j) * z) g (2 ^ j * z) L := by
  -- Take a large w, and with it the digest for single lookups. This fixes the other constants.
  obtain ⟨R, hR⟩ : ∃ R, R = 2 ^ (x + 2) := ⟨_, rfl⟩
  have e1 : ∀ᶠ w : ℕ in atTop, (E + 2) * ((22 * w + (x + 2)) * R) + 5 ≤ 2 ^ w := by growth
  have e2 : ∀ᶠ w : ℕ in atTop, 46 * w + 3 ≤ 2 ^ w := by growth
  obtain ⟨w, ⟨T₀, τ, f₀, T0, hT₀, hτ, Me⟩, c1, c2, c3⟩ :=
    (Me.and (e1.and (e2.and (eventually_ge_atTop (j₀ + 5))))).exists
  obtain ⟨g, hg⟩ : ∃ g, g = 2 ^ (22 * w + (x + 2)) := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, j = (22 * w + (x + 2)) * g := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = 23 * w + 23 * w * 2 ^ (22 * w) := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = x * (s + 5 + 1) := ⟨_, rfl⟩
  obtain ⟨n0, n1, n2, gj, τs, n3, n4, big⟩ := co_nums (hR ▸ c1) c2 (by omega) hT₀ hτ hg hj hs hκ
  have gw : 22 * w + (x + 2) < g := hg ▸ Nat.lt_two_pow_self
  have gg : g ^ g = 2 ^ j := by
    calc g ^ g = (2 ^ (22 * w + (x + 2))) ^ g := congrArg (· ^ g) hg
      _ = _ := by rw [← pow_mul, hj]
  have g2 : g ≤ g ^ 2 := Nat.le_self_pow two_ne_zero g
  clear hg hs hj hT₀ hτ c1 c2 e1 e2 hR
  -- Each round has T players. Products over all the players can be replaced by products over a small set `Pl`.
  obtain ⟨T, hT⟩ : ∃ T, T = (κ + 2) * T₀ + 1 := ⟨_, rfl⟩
  rw [← hT] at n1
  generalize 2 ^ (6 * w + 2) = Q at n1 n2
  obtain ⟨Pl, _, _, terms, cP, pl⟩ := Py (Fin (1 + E * j * T)) Q (by rwa [Fintype.card_fin])
  have cost : 2 ^ (256 * (Q + 1) ^ 3) * (1 + E * j * T + 1) ≤ g ^ g := by
    have := Nat.le_self_pow three_ne_zero (Q + 1)
    exact (Nat.mul_le_mul_left _ n1).trans
      ((pow_add ..).ge.trans ((Nat.pow_le_pow_right two_pos (by omega)).trans gg.ge))
  -- There are G lookups and X z coordinates. The circuits of a round have size 2^O(H X z).
  obtain ⟨G, hG⟩ : ∃ G, G = 2 ^ κ := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = 2 ^ (E * j) := ⟨_, rfl⟩
  have X0 : 0 < X := hX ▸ Nat.two_pow_pos _
  have jX : 2 ^ j ≤ X := hX ▸ Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_left _ hE)
  rw [← hG] at n3
  rw [← hG, ← hX] at big
  refine ⟨j, by omega, g, G * (3 * X), by omega, gg.le, fun c => ?_⟩
  obtain ⟨H, hH⟩ : ∃ H, H = 14 + 2 * (x + c) + 5 * G + 2 * (T + 1) + 4 * (E * j * T) := ⟨_, rfl⟩
  refine ⟨(x + c + 3) * ((3 + 2 * H) * X), f₀ + (κ + 1 + 2 * ((κ + 2) * G * (κ + 2)) + G * (T₀ + 3)) + terms +
    (1 + E * j * T), fun P a ha z hz L K ε room hK e0 hε src => ?_⟩
  -- At a large scale z, the assumed security covers all the reductions.
  have nI : X * z ≤ z * 2 ^ (E * j) := le_of_eq (by rw [hX, mul_comm])
  rw [← hX] at src ⊢
  have zn : z ≤ X * z := Nat.le_mul_of_pos_left _ X0
  have un : 2 ^ j * z ≤ X * z := Nat.mul_le_mul_right _ jX
  have zu : E * j * (z + z + 1) + 4 * z ≤ 2 ^ j * z := by
    have a : E * j * (z + z + 1) ≤ E * j * (3 * z) := Nat.mul_le_mul_left _ (by omega)
    exact (Nat.add_le_add_right a _).trans (le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right z n4))
  have r1 : X * z + L + 2 + 2 * (H * (X * z)) ≤ (3 + 2 * H) * X * (L + z) := by
    have a : L ≤ (3 + 2 * H) * X * L := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) X0)
    have e : (3 + 2 * H) * X * (L + z) = (3 + 2 * H) * X * L + 3 * (X * z) + 2 * (H * (X * z)) := by ring
    omega
  rw [mul_assoc] at room hK
  have r2 := (Nat.mul_le_mul_left (x + c + 3) r1).trans hK
  have r3 := r1.trans ((Nat.le_mul_of_pos_left _ (by omega)).trans room)
  have nH : X * z ≤ H * (X * z) := Nat.le_mul_of_pos_left _ (by omega)
  have z2 : 2 ^ z ≤ 2 ^ (2 ^ j * z) := Nat.pow_le_pow_right two_pos (by omega)
  rw [mul_assoc G, mul_assoc 3] at hε
  -- The rounds give tables in two parts, and these give pads.
  exact Pa Pl _ g _ (1 + E * j * T) (G + 32 * 2 ^ s) _ terms L (X * z + L + 2) pl (by omega)
    (by omega) cost (n3.trans gg.ge) (by omega) (by omega) le_rfl (by omega)
    fun ze f _ h1 _ h2 => noisyTwoPart_of_generators ba ro ch P ha τs hκ hG
      (fun lam a b => hT ▸ decomposesWithDigest_at_scale Ga T0 hG X0 big b (by omega)
         (Me G (hG ▸ Nat.pow_le_pow_right two_pos n0) lam (by omega)))
      nI (by omega) (by omega) zu un h1 h2 (by rw [← hH]) r3 r2 e0 hε src

end NoisyParity
