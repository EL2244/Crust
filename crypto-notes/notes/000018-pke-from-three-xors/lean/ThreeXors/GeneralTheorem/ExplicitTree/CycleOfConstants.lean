import ThreeXors.AnyPredicate.NoisyParities.ClosurePropertiesOfHiding
import ThreeXors.Background.Translation.EnumeratingLists
import ThreeXors.Background.Translation.SumsAndAffineForms
import ThreeXors.GeneralTheorem.ExplicitTree.PadsFromDecomposition
import ThreeXors.Pads.Tree.LookupsGivePads
import ThreeXors.Pads.Tree.SplittingLookupsAtNodes
import ThreeXors.Pads.TwoPartDecomposition.BilinearMapFromDerivatives
import ThreeXors.Pads.TwoPartDecomposition.HalvingTheDegree
import ThreeXors.Pads.TwoPartDecomposition.IsolatingOneProduct
import ThreeXors.Pads.TwoPartDecomposition.LookupsOnMovingWindows
import ThreeXors.Pads.TwoPartDecomposition.ManyLookups
import ThreeXors.Pads.TwoPartDecomposition.MapsForLongStrings
import ThreeXors.Pads.TwoPartDecomposition.MergingManyPointers
import ThreeXors.Pads.TwoPartDecomposition.RectangularBilinearMaps
import ThreeXors.Pads.TwoPartDecomposition.RefereeForLongStrings
import ThreeXors.Pads.TwoPartDecomposition.TilesMeetingDenseSets

/-! # Closing the cycle of constants

This is Lemma 29.13. The number K of lookups is a large power of ω, while ω has to exceed the overhead of turning K
lookups into products. Both can hold because the overhead is eventually below every fixed power of K. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 2048
namespace Pke.GeneralProof
open Filter Finset Pke.Keys Pke.BiasedNoise.Node Pke.LocalGenerators Pke.Halving Pke.WeakPrfs.Lin ThreeXors.Split

/-- A form of Theorem 18.27 for pointers of z bits and 2^z terms: a pseudorandom lookup matrix gives pads if its K
lookups have a two-part decomposition for which the numbers leave room. -/
theorem pads_of_lookup (Fi : TreeFitsCoordinates) (Fo : TwoPartFormsGivePads) {κ j z n K τ B Lv : ℕ} {L : Type}
    [Fintype L] [Nonempty L] (room : Generic.Room κ j z n (Fintype.card L) (τ + 1) (B + z)) (zu : 2 * z ≤ 2 ^ j * z)
    (sc : ∀ f, z + 1 ≤ f → f ≤ 2 * n → TwoPartDecomposition K f L (f * τ) B)
    (look : Generic.LookupMatrix n K z z (Lv + 2 ^ j * z)) :
    PadsI κ (2 ^ j) z n (2 ^ Lv) (lv Lv) := by
  obtain ⟨r, ν, ptr, lab, S, Φ, hν, prf⟩ := look
  replace prf := (pseudorandom_iff (ι := V n × V n × V n) _ _ _).1 prf
  rw [inv_cast] at prf
  have z0 := room.2.2.1
  have short := (Fi κ j z n z0 room.1 room.2.1 room.2.2.2.1).short
  have ul : 2 ^ j * z ≤ 2 ^ j * (2 ^ j * z) := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos j)
  -- By Proposition 18.25 it suffices to read an array of two-part forms from the matrix.
  refine (Fo κ j z n (τ + 1) (B + z) (2 ^ (Lv + 2 ^ j * z)) (lv (Lv + 2 ^ j * z)) L room fun G D Z dj hD hZ => ?_).mono
    (Nat.pow_le_pow_right two_pos (Nat.le_add_right ..)) (NoisyTools.mul_err_le le_rfl (add_comm ..).le)
  have cG : #(G 1) ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin n)
  obtain ⟨addr, inj⟩ := exists_distinct_entries (v := 4 * (2 ^ j * (2 ^ j * z))) (n := n) (by omega)
  refine ⟨_, inferInstance, inferInstance, _,
    Pseudorandom.curry (α := F2) (Pseudorandom.restrict (α := F2) prf (inj (Z 1))), fun k i => ?_⟩
  obtain ⟨h, E, W, a, b, c, eq⟩ :=
    glueSt n K z z ν z _ B L _ _ _ _ D Z (ptr k) (lab k) Φ (fun q row => S k q (addr i) row) hD hZ
      (dj (by decide)) (dj (by decide)) (dj (by decide)) (dj (by decide)) (dj (by decide)) hν
      (sc _ (by omega) (by omega))
  refine twoForm_mk (by simp) ?_ h E W a b c ((funext fun x => sum_eq _ _).trans eq)
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
  refine Nat.pow_le_pow_right two_pos ?_
  have := Nat.mul_le_mul_right τ (show #(G 1) + z + 1 ≤ #(G 1) + 2 ^ j * z by omega)
  rw [add_mul τ, mul_comm τ]
  omega

/-- The two-part decomposition is constructed for the exponents (22w + 2) 2^(22w + 2) only. Every large j exceeds one of
them by at most a constant factor. -/
theorem exists_usable_exponent_near (w₀ : ℕ) : ∃ j₀, ∀ j ≥ j₀, ∃ w ≥ w₀, (22 * w + 2) * 2 ^ (22 * w + 2) ≤ j ∧
    j ≤ 2 ^ 23 * ((22 * w + 2) * 2 ^ (22 * w + 2)) := by
  refine ⟨(22 * (w₀ + 1) + 2) * 2 ^ (22 * (w₀ + 1) + 2), fun j hj => ?_⟩
  have le {w : ℕ} (h : (22 * w + 2) * 2 ^ (22 * w + 2) ≤ j) : w ≤ j :=
    le_trans (le_trans (by omega) (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))) h
  have a := Nat.le_findGreatest (P := fun w => (22 * w + 2) * 2 ^ (22 * w + 2) ≤ j) (le hj) hj
  have b := Nat.findGreatest_spec (P := fun w => (22 * w + 2) * 2 ^ (22 * w + 2) ≤ j) (le hj) hj
  have c (w) (h : (22 * w + 2) * 2 ^ (22 * w + 2) ≤ j) :=
    Nat.le_findGreatest (P := fun w => (22 * w + 2) * 2 ^ (22 * w + 2) ≤ j) (le h) h
  generalize Nat.findGreatest (fun w => (22 * w + 2) * 2 ^ (22 * w + 2) ≤ j) j = w at a b c
  refine ⟨w, by omega, b, (not_le.1 fun h => Nat.not_succ_le_self w (c (w + 1) h)).le.trans ?_⟩
  rw [show 22 * (w + 1) + 2 = 22 + (22 * w + 2) by omega, pow_add, ← mul_assoc, ← mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

/-- **Lemma 29.13.** Choose a usable exponent just below j, take the two-part decomposition of Section 17 for it, and
check that its overhead is at most 2^j. -/
theorem cycle_of_constants_closes (Fi : TreeFitsCoordinates) (Pi : PadsIff) (Fo : TwoPartFormsGivePads) :
    Generic.MatrixGivesPads := by
  intro ka c₀ x k0 x0
  have pw {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  have hU (j) : Generic.U ka j = 2 ^ (Generic.E ka * j) := (pow_mul' ..).symm
  obtain ⟨E, hE⟩ : ∃ E, E = Generic.E ka := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = Generic.segments ka := ⟨_, rfl⟩
  rw [← hE] at hU ⊢
  -- For large exponents, the tree fits and the pair is a setting.
  have e0 : ∀ᶠ j : ℕ in atTop,
      R * (R + E * j + 2) + c₀ ^ 2 * (j + 2) + 4 * c₀ ^ 2 * (x * (E * j + 4) + 12) ^ 2 ≤ 2 ^ j := by growth
  obtain ⟨j₁, e0⟩ := eventually_atTop.1 e0
  -- For large w, Section 17 merges many pointers into one lookup (Proposition 17.16).
  obtain ⟨E', hE'⟩ : ∃ E', E' = E * 2 ^ 23 := ⟨_, rfl⟩
  have e1 : ∀ᶠ w : ℕ in atTop, (3 * x + 1) * (E' * (4 * (22 * w + 2)) + 3) + 3 ≤ 2 ^ w := by growth
  have e2 : ∀ᶠ w : ℕ in atTop, 23 * w + 2 ≤ 2 ^ w := by growth
  obtain ⟨w₀, ev⟩ := eventually_atTop.1 (Eventually.and (mergeSt (refSt (rectSt (maskSt stepSt)) (longSt tileSt)))
    (e1.and (e2.and (eventually_ge_atTop 5))))
  -- Now ω = 2^J. Let j be a usable exponent just below J. There are at most 2^κ lookups.
  obtain ⟨j₂, mid⟩ := exists_usable_exponent_near w₀
  refine ⟨j₁ + j₂, fun J hJ => ?_⟩
  obtain ⟨w, hw, lo, hi⟩ := mid J (by omega)
  obtain ⟨⟨T, τ, f₀, T0, hT, hτ, Me⟩, c1, c2, c3⟩ := ev w hw
  obtain ⟨g, hg⟩ : ∃ g, g = 2 ^ (22 * w + 2) := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, j = (22 * w + 2) * g := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = x * (E' * j + 3) := ⟨_, rfl⟩
  rw [← hg, ← hj] at lo hi
  have EJ : E * J ≤ E' * j := by rw [hE', mul_assoc]; exact Nat.mul_le_mul_left _ hi
  clear hi hE'
  obtain ⟨n1, n2, n3, n4, -, n6⟩ := pad_constants_consistent c1 c2 (by omega) hT hτ hg hj hκ
  have gw : 22 * w + 2 < g := hg ▸ Nat.lt_two_pow_self
  -- The decomposition has (κ + 2) T + 1 blocks, and its overhead is at most 2^j.
  have cL : Fintype.card (Option (Fin (κ + 1 + 1) × Fin T)) = (κ + 1 + 1) * T + 1 := by simp
  have wide : 2 ^ (256 * (((κ + 1 + 1) * T + 1).log2 + 2) ^ 3) * ((κ + 2) * τ + 1 + 1 + 1) ≤ 2 ^ j := by
    have a : ((κ + 1 + 1) * T + 1).log2 < 2 ^ (6 * w + 2) := (Nat.log2_lt (by omega)).2 n2
    have b := (Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left (Nat.succ_le_succ a) 3)).trans n3
    obtain ⟨y, hy⟩ : ∃ y, y = 2 ^ (22 * w) := ⟨_, rfl⟩
    have y0 : 0 < y := hy ▸ Nat.two_pow_pos _
    have gy : g = 4 * y := by rw [hg, hy, pow_add]; omega
    have c : κ + 2 ≤ 2 ^ (23 * w + 2) := by have := Nat.two_pow_pos (23 * w); rw [pow_add]; omega
    have d := (Nat.mul_le_mul c hτ).trans (pow_add ..).ge
    rw [← hy, mul_assoc] at d
    have e : (κ + 2) * τ + 1 + 1 + 1 ≤ 2 ^ (23 * w + 2 + 23 * (w * y) + 2) := by
      have := Nat.two_pow_pos (23 * w + 2 + 23 * (w * y))
      rw [pow_add _ _ 2]; omega
    have p : w ≤ w * y := Nat.le_mul_of_pos_right _ y0
    have q : j = 88 * (w * y) + 8 * y := by rw [hj, gy]; ring
    exact (Nat.mul_le_mul (pw b) e).trans ((pow_add ..).ge.trans (pw (by omega)))
  -- Take z so large that the constants of the decomposition are negligible.
  have j4 : 4 ≤ 2 ^ J := pw (i := 2) (by omega)
  obtain ⟨Km, hKm⟩ : ∃ Km, Km = 2 ^ κ := ⟨_, rfl⟩
  rw [← hKm] at n6
  replace e0 := e0 J (by omega)
  refine ⟨⟨Nat.mul_pos x0 (by omega), by omega, by omega, by omega⟩,
    f₀ + (κ + 1 + 2 * ((κ + 2) * Km * (κ + 2)) + Km * (T + 3)) + 256 * ((κ + 1 + 1) * T + 1 + 1) ^ 3,
    fun z hz K Lv hK look => ?_⟩
  replace hK : K ≤ Km := hK.trans (hKm ▸ pw (hκ ▸ Nat.mul_le_mul_left _ (by omega)))
  have zu : 4 * z ≤ 2 ^ J * z := Nat.mul_le_mul_right _ j4
  refine (Pi _ _ _ _ _ _ (Nat.two_pow_pos J) (by omega)).2 ?_
  rw [inv_cast]
  have : Nonempty (Option (Fin (κ + 1 + 1) × Fin T)) := ⟨none⟩
  refine pads_of_lookup Fi Fo (L := Option (Fin (κ + 1 + 1) × Fin T)) (τ := (κ + 2) * τ + 1)
    (B := κ + 1 + (κ + 2) * Km * (κ + 2) + Km * (T + 3) + z) ?_ (by omega) (fun f a b => ?_) look
  -- The numbers leave room,
  · rw [cL]
    exact ⟨k0, by rw [← hR, ← hE]; omega, by omega, le_rfl, by omega, wide.trans (pw lo), by omega⟩
  -- and the decomposition exists for every block length f.
  · exact loop_scales (gameSt startSt halveSt roundsSt) T0 hK hKm (Nat.two_pow_pos _) n6 a
      (b.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ((hU J).trans_le (pw EJ))))) (by omega)
      (Me K (hK.trans (hKm ▸ pw n1)) f (by omega))

end Pke.GeneralProof
