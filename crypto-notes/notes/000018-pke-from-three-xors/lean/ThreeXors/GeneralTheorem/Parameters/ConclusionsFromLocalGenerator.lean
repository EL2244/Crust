import ThreeXors.Background.Translation.LocalGeneratorHypothesis
import ThreeXors.Compression.NoiseSystem.WeakerSecurityBounds
import ThreeXors.GeneralTheorem.Parameters.StatementsAtScales
import ThreeXors.IndependentFactors.QuadraticGenerator.WeakeningHypotheses
import ThreeXors.IndependentFactors.RunningTime.NoiseFactorSites
import ThreeXors.IndependentFactors.RunningTime.ShiftValidityTests
import ThreeXors.IndependentFactors.Shifts.Hybrids.EntriesAndParts
import ThreeXors.IndependentFactors.Shifts.RepeatedOpening.PointwiseEvaluation
import ThreeXors.IndependentFactors.Shifts.Windows.RemainderLiteralsAndGrids
import ThreeXors.Pads.FewerFactors.ManyFactorsToFew
import ThreeXors.Pads.Splitting.SplittingAtTwoScales
import ThreeXors.Pads.Tree.DecompositionGivesPads
import ThreeXors.Pads.Tree.LookupsGivePads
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
import ThreeXors.PublicKeys.PathHiding.MonotonicityOfEncodings
import ThreeXors.ThreeObjects.MatrixAndFunction.LocalityGivesMatrix

/-! # From a local generator to the conclusions

A local generator gives a shallow weak pseudorandom function and a lookup matrix, and the matrix gives pads. So whatever
follows from the three objects also follows from a local generator and a hard hint problem. This is shown first at one
length, as in Section 29.5, and then for polynomial and for subexponential hardness, as in the proof of Theorem 11.3(a)
in Section 29.6. -/

open scoped Classical

namespace Pke.Halving

/-- **A lookup matrix gives pads,** a form of Lemma 29.13 for the tree that the main theorem uses. The proof joins the
steps of Sections 17 and 18. -/
theorem pads_from_lookup_matrices : LookupsGivePads :=
  lookups_give_pads (mergeSt (refSt (rectSt (maskSt stepSt)) (longSt tileSt))) (gameSt startSt halveSt roundsSt)
    (playersSt startSt halveSt roundsSt) (padSt nodeSt glueSt)

end Pke.Halving

noncomputable section
set_option synthInstance.maxSize 4096
namespace Pke.Schemes
open Filter Pke.LocalGenerators Pke.WeakPrfs.Lin Pke.LookupMatrices

/-- A local generator and a hard hint problem give `Concl c' m β`, for one family c' that is chosen before the scale m
and the level β. The generators are k-local, stretch 2^u bits to 2^(u + u/d), have index maps of size 2^(c u), and are
secure with advantage 1/e against size 2^(f (β + m)). They are needed for all u from m to C m. -/
def LocalGeneratorGives {κ : Type} (Concl : κ → ℕ → ℕ → Prop) : Prop :=
  ∀ k d, 0 < d → ∃ e, 0 < e ∧ ∀ c, ∃ (C Y : ℕ) (c' : κ) (f m₀ : ℕ), 0 < C ∧ 0 < Y ∧
  ∀ m ≥ m₀, ∀ β, f * (β + m) ≤ 2 ^ m →
  (∀ u, m ≤ u → u ≤ C * m →
    (∃ p, HasLocalGenerator k u (u + u / d) p (2 ^ (f * (β + m))) (2 ^ (c * u)) (1 / e)) ∧
    HintHardAt (Y * u) (f * (β + m))) →
  Concl c' m β

/-- A form of Proposition 29.14. Fix j so large that the cycle of constants closes. At every scale from m to C m, the
generator then gives the function and the matrix, and the matrix gives pads. -/
theorem localGeneratorGives_of_three_objects {κ : Type} {Concl : κ → ℕ → ℕ → Prop} (Lo : Halving.LookupsGivePads)
    (En : ThreeObjectsGive Concl) (So : LookupMatrices.LocalityGivesMatrix) : LocalGeneratorGives Concl := by
  intro k d hd
  have pw {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  -- The generator determines x. Choose j large enough both for the construction and for the pads.
  obtain ⟨x, hx, So⟩ := So k d hd
  obtain ⟨E, hE, En⟩ := En
  obtain ⟨j₀, En⟩ := En (x * (E + 4))
  obtain ⟨j, hj, g, g2, gg, z₁, Lo⟩ := Lo E x j₀
  -- The generator is composed over e doublings of the exponent, from z to 8 n, where n = X z.
  obtain ⟨e, he⟩ : ∃ e, e = E * j + 3 := ⟨_, rfl⟩
  have xe' : x * (e + 1) ≤ x * (E + 4) * (j + 1) := by
    rw [mul_assoc]
    refine Nat.mul_le_mul_left _ ?_
    have : (E + 4) * (j + 1) = E * j + E + 4 * j + 4 := by ring
    omega
  obtain ⟨X, hX⟩ : ∃ X, X = 2 ^ (E * j) := ⟨_, rfl⟩
  have X0 : 0 < X := hX ▸ Nat.two_pow_pos _
  have e8 : 2 ^ e = 8 * X := by rw [he, hX, pow_add]; omega
  obtain ⟨C, Y, c', f, m₀, C0, Y0, En⟩ := En j hj g g2 gg
  unfold ThreeObjectsAt at En
  rw [← hX] at En Lo
  rw [← he] at Lo
  refine ⟨x * (e + 1), by positivity, fun c => ?_⟩
  obtain ⟨F, z₀, So⟩ := So e c
  refine ⟨8 * X * C, Y, c', (F + 16) * (f + (F + 2) * (X * C)), m₀ + z₀ + z₁ + 1, by positivity, Y0,
    fun m hm β room H => En m (by omega) β
      (((Nat.le_add_right β m).trans (Nat.le_mul_of_pos_left _ (by positivity))).trans room) fun z lo hi => ?_⟩
  -- Fix a scale z. The generators are secure at a level high enough for Theorem 17.2.
  replace Lo := Lo z (by omega)
  have top : 8 * X * z ≤ 8 * X * C * m := by rw [mul_assoc _ C]; exact Nat.mul_le_mul_left _ hi
  have zn : z ≤ X * z := Nat.le_mul_of_pos_left _ X0
  have e1 : 8 * X * z = 8 * (X * z) := mul_assoc ..
  have nb : X * z ≤ X * C * (β + m) := by
    rw [mul_assoc]; exact Nat.mul_le_mul_left _ (hi.trans (Nat.mul_le_mul_left _ (by omega)))
  have split : (F + 16) * (f + (F + 2) * (X * C)) * (β + m) =
      (F + 16) * (f * (β + m) + (F + 2) * (X * C * (β + m))) := by ring
  rw [split] at room H
  generalize f * (β + m) = L at *
  generalize X * C * (β + m) = w at *
  generalize hn : X * z = n at *
  have Fn : (F + 2) * n ≤ (F + 2) * w := Nat.mul_le_mul_left _ nb
  have ex : (F + 2) * n = F * n + 2 * n := by ring
  have r1 : F * (n + L + n) ≤ (F + 16) * (L + (F + 2) * w) := Nat.mul_le_mul (by omega) (by omega)
  have r2 : 16 * (n + L + F * n) ≤ (F + 16) * (L + (F + 2) * w) := Nat.mul_le_mul (by omega) (by omega)
  -- So they give a lookup matrix and a weak pseudorandom function,
  obtain ⟨⟨K, hK, look⟩, D, hD, prf⟩ := So z (by omega) n (n + L) zn (by rw [e8]; omega) (r2.trans (room.trans (pw lo)))
    fun u a b => (H u (by omega) (by omega)).1.imp fun p G =>
      G.mono le_rfl (pw r1) le_rfl (le_of_eq (by first | (push_cast; done) | (push_cast; rfl) | norm_cast))
  -- and the matrix gives pads.
  exact ⟨Lo K hK L (n + L) look le_rfl,
    ⟨D, hD.trans xe', (prf.mono (by omega)).wide (Nat.mul_le_mul_right _ xe')⟩, (H z lo (by omega)).2.mono (by omega)⟩

-- Another paper uses this short name.
alias core := localGeneratorGives_of_three_objects

end Pke.Schemes

open ThreeXors Filter Pke.WeakPrfs.Lin Pke.LookupMatrices in
/-- From one length to all large lengths. Polynomial hardness gives the conclusion at every level j m, and hence P.
Subexponential hardness gives it at a level 2^(m/s), and hence X. -/
theorem Schemes.fromLocalGenerator_of_levels {κ : Type} {Concl : κ → ℕ → ℕ → Prop} {P X : Prop}
    (Co : Pke.Schemes.LocalGeneratorGives Concl) (of_pol : ∀ c, (∀ j, ∃ N, ∀ m ≥ N, Concl c m (j * m)) → P)
    (of_sub : ∀ c s N, 0 < s → (∀ m ≥ N, Concl c m (2 ^ (m / s))) → X) :
    Schemes.FromLocalGenerator P X := fun k d hd => by
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  obtain ⟨e, he, Co⟩ := Co k d hd
  refine ⟨⌈e⌉₊, Nat.pos_of_ne_zero fun h0 => absurd (Nat.le_ceil e) (by rw [h0, Nat.cast_zero]; exact not_le.2 he),
    fun c₀ => ?_⟩
  obtain ⟨C, Y, c, f, m₀, hC, hY, core⟩ := Co c₀
  refine ⟨fun T H => ?_, fun r r' hr hr' T ⟨N', H⟩ => ?_⟩
  -- The polynomial case: the level j m needs the assumptions against size 2^(q m).
  · refine of_pol c fun j => ?_
    obtain ⟨q, hq⟩ : ∃ q, q = f * (j + 1) := ⟨_, rfl⟩
    obtain ⟨N, T⟩ := hasLocalGenerator_of_hypothesis_real he (T q)
    obtain ⟨N', H⟩ := H q
    have ev : ∀ᶠ m : ℕ in atTop, q * m ≤ 2 ^ m := by growth
    obtain ⟨m₁, ev⟩ := eventually_atTop.1 ev
    refine ⟨m₀ + m₁ + N + N' + j + 1, fun m hm => ?_⟩
    have W : f * (j * m + m) = q * m := by rw [hq]; ring
    refine core m (by omega) _ (W ▸ ev m (by omega)) fun z lo hi => ?_
    have zY : z ≤ Y * z := Nat.le_mul_of_pos_left _ hY
    rw [W]
    exact ⟨T z (by omega) _ (Nat.mul_le_mul_left q lo),
      HintHardAt.mono (L := q * (Y * z)) (fun g => H _ (by omega) (Bridge.hintSolved g))
        (Nat.mul_le_mul_left _ (by omega))⟩
  -- The subexponential case: the level 2^(m/s) needs the assumptions at the square of this level, at most.
  · obtain ⟨N, T⟩ := hasLocalGenerator_of_hypothesis_real he T
    obtain ⟨s, hs⟩ : ∃ s, s = 2 * (r + r' + 1) := ⟨_, rfl⟩
    have spos : 0 < s := by omega
    have ev : ∀ᶠ m : ℕ in atTop, f * (m + 1) ≤ 2 ^ (m / s) :=
      Pke.UpExp.eventually_le_two_pow (α := 1) (by growth) (Pke.LowExp.id.div_const one_pos spos) one_pos
    obtain ⟨m₁, ev⟩ := eventually_atTop.1 ev
    refine of_sub c s (m₀ + m₁ + N + N' + 1) spos fun m hm => ?_
    have ev := ev m (by omega)
    have B := Nat.two_pow_pos (m / s)
    have two {ρ x : ℕ} (pos : 0 < ρ) (le : 2 * ρ ≤ s) (hx : m ≤ x) : 2 ^ (m / s) * 2 ^ (m / s) ≤ 2 ^ (x / ρ) := by
      rw [← pow_add]
      refine pow ((Nat.le_div_iff_mul_le pos).2 (le_trans ?_ ((Nat.div_mul_le_self m s).trans hx)))
      rw [← two_mul, mul_comm 2, mul_assoc]
      exact Nat.mul_le_mul_left _ le
    have main : f * (2 ^ (m / s) + m) ≤ 2 ^ (m / s) * 2 ^ (m / s) := by
      refine le_trans ?_ (Nat.mul_le_mul_right _ ev)
      generalize 2 ^ (m / s) = B' at *
      rw [mul_assoc, add_mul, one_mul, add_comm]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ B) _)
    refine core m (by omega) _ (main.trans (by simpa using two one_pos (by omega) le_rfl)) fun z lo hi => ?_
    have zY : z ≤ Y * z := Nat.le_mul_of_pos_left _ hY
    exact ⟨T z (by omega) _ (main.trans (two hr (by omega) lo)),
      HintHardAt.mono (L := 2 ^ (Y * z / r')) (fun g => H _ (by omega) (Bridge.hintSolved g))
        (main.trans (two hr' (by omega) (lo.trans zY)))⟩

/-- A local generator with advantage 1/e' also has every larger advantage 1/e. -/
theorem Schemes.localGenerator_mono_advantage {k d c e e' : ℕ} {L : ℕ → ℕ → Prop} (he : 0 < e) (le : e ≤ e') :
    Local.LocalGenerator k d c e' L → Local.LocalGenerator k d c e L :=
  have q : (1 : ℚ) / (e' : ℚ) ≤ 1 / (e : ℚ) := one_div_le_one_div_of_le (by exact_mod_cast he) (Nat.cast_le.2 le)
  fun ⟨N, H⟩ => ⟨N, fun u hu => let ⟨p, a, b, c, h⟩ := H u hu
    ⟨p, a, b, c, fun j hj A hA => ⟨le_trans (α := ℚ) (h j hj A hA).1 q, le_trans (α := ℚ) (h j hj A hA).2 q⟩⟩⟩

/-- Two conclusions from a local generator hold together, since a generator with a small enough advantage serves
both. -/
theorem Schemes.FromLocalGenerator.and {A X A' X' : Prop} (P : Schemes.FromLocalGenerator A X)
    (P' : Schemes.FromLocalGenerator A' X') : Schemes.FromLocalGenerator (A ∧ A') (X ∧ X') := fun k d hd =>
  let ⟨e, he, h⟩ := P k d hd
  let ⟨e', he', h'⟩ := P' k d hd
  ⟨e + e', by omega, fun c =>
    ⟨fun T H =>
      ⟨(h c).1 (fun j => Schemes.localGenerator_mono_advantage he (by omega) (T j)) H,
        (h' c).1 (fun j => Schemes.localGenerator_mono_advantage he' (by omega) (T j)) H⟩,
    fun s r hs hr T H =>
      ⟨(h c).2 s r hs hr (Schemes.localGenerator_mono_advantage he (by omega) T) H,
        (h' c).2 s r hs hr (Schemes.localGenerator_mono_advantage he' (by omega) T) H⟩⟩⟩

/-- The conclusions from a local generator may be weakened. -/
theorem Schemes.FromLocalGenerator.imp {A X A' X' : Prop} (P : Schemes.FromLocalGenerator A X) (a : A → A')
    (x : X → X') : Schemes.FromLocalGenerator A' X' := fun k d hd =>
  let ⟨e, he, h⟩ := P k d hd
  ⟨e, he, fun c => ⟨fun T H => a ((h c).1 T H), fun s r hs hr T H => x ((h c).2 s r hs hr T H)⟩⟩
