import ThreeXors.AnyPredicate.NoisyParities.ParametersForPads
import ThreeXors.GeneralTheorem.Parameters.StatementsAtScales
import ThreeXors.Pads.TwoPartDecomposition.LowDegreeModuloProducts

/-! # The conclusion at one length

A noisy local generator gives a weak pseudorandom function of small depth. Together with the pads from the same
generator and a hard hint problem, this gives the conclusion of the general theorem at one length (`core`).

This belongs to step 8 of the plan in `NoisySamplesAndSteps`. The main theorem does not need it. -/

open scoped Classical

set_option synthInstance.maxSize 4096
noncomputable section
namespace NoisyParity
open Pke Pke.Keys Pke.WeakPrfs.Lin Filter

/-- Noisy generators give the weak pseudorandom function that goes with pads on 2^(Ej) z coordinates. It has O(j + 1)
layers, of width 2^O((j + 1) z). -/
theorem hasWeakPrf_of_noisy_generators (De : DecSt) {k d b x : ℕ} (ch : CompositionGivesLookupsWith k d b x) (E : ℕ) :
    ∃ x', ∀ j, ∃ e, 0 < e ∧ ∀ c, ∃ F z₀, ∀ (P : V k → F2) a, 2 * a ≤ b →
      ∀ z ≥ z₀, ∀ (L K : ℕ) (ε : ℝ), F * (L + z) ≤ 2 ^ (z / e) → F * (L + z) ≤ K → 0 ≤ ε → z * ε ≤ 1 →
      NoisyGeneratorsBetween P a b d c z (8 * (2 ^ (E * j) * z)) K ε →
      ∃ D ≤ x' * (j + 1), HasWeakPrf (2 ^ (E * j) * z) (x' * (j + 1) * z) D L := by
  obtain ⟨cD, De⟩ := De
  refine ⟨cD * (2 * x * (E + 4) + E + 8), fun j => ?_⟩
  -- The constants. There are G = 2^κ lookups, and the pads have X z coordinates.
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = x * (E * j + 3 + 1) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = 2 ^ κ := ⟨_, rfl⟩
  have G0 : 0 < G := hG ▸ Nat.two_pow_pos κ
  obtain ⟨X, hX⟩ : ∃ X, X = 2 ^ (E * j) := ⟨_, rfl⟩
  have X0 : 0 < X := hX ▸ Nat.two_pow_pos _
  have e8 : 2 ^ (E * j + 3) = 8 * X := by rw [hX, pow_add]; omega
  have eα : 2 ^ (E * j + κ + 7) = 128 * (X * G) := by rw [hX, hG, pow_add, pow_add]; omega
  have deep : cD * (κ + (E * j + κ + 7) + 1) ≤ cD * (2 * x * (E + 4) + E + 8) * (j + 1) := by
    rw [mul_assoc cD]
    refine Nat.mul_le_mul_left _ ?_
    have e : (2 * x * (E + 4) + E + 8) * (j + 1) = 2 * κ + E * j + 8 + (2 * x * (E + 4 * j) + E + 8 * j) := by
      rw [hκ]; ring
    omega
  refine ⟨4 * G, by omega, fun c => ?_⟩
  obtain ⟨H, hH⟩ : ∃ H, H = 8 * (x + c) + 1 + 2 * cD := ⟨_, rfl⟩
  refine ⟨(x + c + 1) * ((H + 11) * X), x + κ + 8 * G + 2 ^ (E * j + κ + 7 + 1),
    fun P a ha z hz L K ε room hK e0 hε src => ?_⟩
  rw [← hX] at src ⊢
  -- The exponent ζ, about z/(4G), governs both the probability of an error and the number of copies.
  have ζ2 : 2 ≤ z / (4 * G) := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have lo : 4 * G * (z / (4 * G)) ≤ z := Nat.mul_div_le _ _
  have hi : z < 4 * G * (z / (4 * G) + 1) := Nat.lt_mul_div_succ z (by omega)
  have ζz : z / (4 * G) ≤ z := Nat.div_le_self _ _
  generalize z / (4 * G) = ζ at *
  have zn : z ≤ X * z := Nat.le_mul_of_pos_left _ X0
  have ρz : G * (ζ + 2 + ζ) ≤ z :=
    le_trans (le_trans (Nat.mul_le_mul_left G (show _ ≤ 4 * ζ by omega)) (le_of_eq (by ring))) lo
  -- A constant number of votes is enough for all the addresses.
  have votes : 4 * (X * z) + 5 ≤ ζ * 2 ^ (E * j + κ + 7) := by
    have a : z ≤ 4 * G * (2 * ζ) := hi.le.trans (Nat.mul_le_mul_left _ (by omega))
    have a' := Nat.mul_le_mul_left X a
    have e : ζ * (128 * (X * G)) = 16 * (X * (4 * G * (2 * ζ))) := by ring
    rw [eα, e]; omega
  -- The assumed security covers the sizes of all the reductions.
  have r1 : L + H * (X * z) + 11 * (X * z) ≤ (H + 11) * X * (L + z) := by
    have a : L ≤ (H + 11) * X * L := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) X0)
    have e : (H + 11) * X * (L + z) = (H + 11) * X * L + 11 * (X * z) + H * (X * z) := by ring
    omega
  rw [mul_assoc] at room hK
  have r2 := (Nat.mul_le_mul_left (x + c + 1) r1).trans hK
  have r3 := r1.trans ((Nat.le_mul_of_pos_left _ (by omega)).trans room)
  have cover : 4 * (X * z) + 3 ≤ z * 2 ^ (E * j + 3) := by
    rw [e8, show z * (8 * X) = 8 * (X * z) by ring]; omega
  have z2 := Nat.pow_le_pow_right two_pos ζz
  generalize X * z = n at *
  have j1 : (x + c) * (L + H * n + (4 * n + 3) + ζ) ≤ (x + c) * (L + H * n + 11 * n) := Nat.mul_le_mul_left _ (by omega)
  have j2 : (x + c) * (4 * n + 3 + ζ) ≤ (x + c) * (8 * n) := Nat.mul_le_mul_left _ (by omega)
  have j3 : cD * (n + z) ≤ cD * (2 * n) := Nat.mul_le_mul_left _ (by omega)
  have eH : H * n = (x + c) * (8 * n) + n + cD * (2 * n) := by rw [hH]; ring
  -- Compose the generators to a table on 4n + 3 address bits, and turn it into the function.
  have cell := ch P a c (4 * n + 3) z (E * j + 3) (ζ + 2) ζ (L + H * n) K (L + H * n) G ε ha (by rw [hG, hκ]) (by omega)
    (by omega) cover (by omega) (by omega) (le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ρz) e0) hε)
    (by rw [Nat.add_mul (x + c), one_mul] at r2; omega) fun v h1 h2 => src v h1 (by omega)
  exact ⟨_, deep, (De n z G κ _ ζ ζ (E * j + κ + 7) z _ L _ hG.le votes le_rfl (by omega) ρz ζz (by omega) (by omega)
    (by omega) cell).wide (Nat.mul_le_mul_right _ deep)⟩

/-- Noisy generators and a hard hint problem give the conclusion `Concl`, for one family c', at each large scale m and
each level β that is not too large. The generators have key lengths from 2^m to 2^(Cm) and advantage 1/(em), and both
assumptions hold against size 2^(f(β + m)). -/
def Core {κ : Type} (Concl : κ → ℕ → ℕ → Prop) : Prop :=
  ∀ k d b, 0 < d → ∃ e, 0 < e ∧ ∀ c, ∃ (C Y : ℕ) (c' : κ) (f m₀ : ℕ), 0 < Y ∧
    ∀ (P : V k → F2) a, 2 * a ≤ b → ∀ m ≥ m₀, ∀ β, f * (β + m) ≤ 2 ^ (m / e) →
      NoisyGeneratorsBetween P a b d c m (C * m) (f * (β + m)) (1 / ((e * m : ℕ) : ℝ)) →
      (∀ u, m ≤ u → HintHardAt (Y * u) (f * (β + m))) → Concl c' m β

/-- Whatever follows from pads, a shallow weak pseudorandom function and a hard hint problem follows from noisy
generators and a hard hint problem. -/
theorem core {κ : Type} {Concl : κ → ℕ → ℕ → Prop} (Me : Halving.OneLookup) (Ga : DigestDecomposesLookups)
    (Py : Halving.FewerFactors) (Ch : CompositionGivesLookups) (ba : NoisyTwoPartBaseAndMono)
    (ro : RoundLengthensAddress) (Pa : NoisyTwoPartGivesPads) (De : DecSt) (En : Pke.Schemes.ThreeObjectsGive Concl) :
    Core Concl := by
  intro k d b hd
  -- Choose the constants in order. The depth of the function comes before j, and the tree after it.
  obtain ⟨x, hx, ch⟩ := Ch k d b hd
  obtain ⟨E, hE, En⟩ := En
  obtain ⟨x', dec⟩ := hasWeakPrf_of_noisy_generators De ch E
  obtain ⟨j₀, En⟩ := En x'
  obtain ⟨j, hj, g, e₁, g2, gg, pads⟩ := hasPads_of_noisy_generators Me Ga Py ba ro Pa hx ch hE j₀
  obtain ⟨e₂, e2, dec⟩ := dec j
  obtain ⟨C, Y, c', f, m₀, C0, Y0, En⟩ := En j hj g g2 gg
  unfold Pke.Schemes.ThreeObjectsAt at En
  -- One advantage 1/(em) serves both the pads and the function, at every scale from m to Cm.
  obtain ⟨e, he⟩ : ∃ e, e = (e₁ + e₂) * C := ⟨_, rfl⟩
  have ee : e₁ + e₂ ≤ e := he ▸ Nat.le_mul_of_pos_right _ C0
  refine ⟨e, by omega, fun c => ?_⟩
  obtain ⟨F₁, z₁, pads⟩ := pads c
  obtain ⟨F₂, z₂, dec⟩ := dec c
  generalize 2 ^ (E * j) = X at *
  refine ⟨8 * (X * C), Y, c', (F₁ + F₂ + 1) * (f + C), m₀ + z₁ + z₂ + 1, Y0, fun P a ha m hm β room src H => ?_⟩
  have me : 2 ^ (m / e) ≤ 2 ^ m := Nat.pow_le_pow_right two_pos (Nat.div_le_self _ _)
  -- It remains to supply the three things at a scale z between m and Cm.
  refine En m (by omega) β
    (((Nat.le_add_right β m).trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega)))).trans
      (room.trans me)) fun z lo hi => ?_
  -- The assumptions cover the key lengths, sizes and advantages that this scale needs.
  have top : 8 * (X * z) ≤ 8 * (X * C) * m := by
    rw [mul_assoc, mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hi)
  have nb : z ≤ C * (β + m) := hi.trans (Nat.mul_le_mul_left _ (by omega))
  rw [mul_assoc (F₁ + F₂ + 1), Nat.add_mul f] at room src H
  generalize f * (β + m) = L at *
  generalize C * (β + m) = w at *
  have r0 : L + w ≤ (F₁ + F₂ + 1) * (L + w) := Nat.le_mul_of_pos_left _ (by omega)
  have r1 : F₁ * (L + z) ≤ (F₁ + F₂ + 1) * (L + w) := Nat.mul_le_mul (by omega) (by omega)
  have r2 : F₂ * (L + z) ≤ (F₁ + F₂ + 1) * (L + w) := Nat.mul_le_mul (by omega) (by omega)
  have em : 0 < e * m := Nat.mul_pos (by omega) (by omega)
  have gap {y : ℕ} (h : y ≤ e * m) : (y : ℝ) * (1 / ((e * m : ℕ) : ℝ)) ≤ 1 := by
    rw [mul_one_div, div_le_one (by exact_mod_cast em)]; exact Nat.cast_le.2 h
  have all : (e₁ + e₂) * z ≤ e * m := by rw [he, mul_assoc]; exact Nat.mul_le_mul_left _ hi
  have ez : z ≤ e₂ * z := Nat.le_mul_of_pos_left _ e2
  rw [Nat.add_mul] at all
  have dv : m / e ≤ z / e₂ := (Nat.div_le_div_right lo).trans (Nat.div_le_div_left (by omega) e2)
  exact ⟨pads P a ha z (by omega) L _ _ (r1.trans (room.trans (me.trans (Nat.pow_le_pow_right two_pos lo)))) r1
      (by positivity) (gap (by omega)) fun v h1 h2 => src v (by omega) (by omega),
    dec P a ha z (by omega) L _ _ (r2.trans (room.trans (Nat.pow_le_pow_right two_pos dv))) r2 (by positivity)
      (gap (by omega)) fun v h1 h2 => src v (by omega) (by omega),
    (H z lo).mono (by omega)⟩

end NoisyParity
