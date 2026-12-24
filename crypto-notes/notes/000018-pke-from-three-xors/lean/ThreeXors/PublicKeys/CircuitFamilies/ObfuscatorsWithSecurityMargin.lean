import ThreeXors.AnyPredicate.ToParities.BlocksForListDecoder
import ThreeXors.Background.Arithmetic.SixthPowerBelowExponential
import ThreeXors.Background.Translation.ObfuscatorsOnStrings
import ThreeXors.Background.Translation.SolvingHintProblem
import ThreeXors.GeneralTheorem.Parameters.ConclusionsFromLocalGenerator
import ThreeXors.PublicKeys.CircuitFamilies.EncodingsFromPads
import ThreeXors.PublicKeys.CircuitFamilies.FamiliesOfObfuscators
import ThreeXors.Statements.Quantum
import ThreeXors.ThreeObjects.HintProblem.HardnessWithStretchedLabels
import ThreeXors.ThreeObjects.HintProblem.LabelsFromOutputBlocks
import ThreeXors.ThreeObjects.InvertingToDistinguishing.CircuitForPredictor

/-! # The same obfuscators, with security to spare

A variant of `ObfuscationFromLocalFunctions` that the classical theorems do not need. It is the form from which the
quantum theorem starts. The obfuscator for all circuits is 2^(4t)-secure in place of 2^t, and the obfuscators for single
sizes are not yet assembled into families (`margin_obfuscators_from_local_generator`). -/

open scoped Classical

set_option synthInstance.maxSize 4096
noncomputable section

/-- The map `f` has at most `T` inputs, outputs and gates, and uses no extra gates. The obfuscator must stay an ordinary
circuit when the attacker has extra gates. -/
def WithGates.CircuitObfuscation.Size {a b : Nat} (f : ThreeXors.Bits (Fin a) → ThreeXors.Bits (Fin b)) (T : Nat) :
    Prop :=
  a ≤ T ∧ b ≤ T ∧ ExtraGates.HasCircuit ExtraGates.noGates f T

/-- With extra gates there is only one notion of circuit, so this translation between two notions is trivial. -/
theorem WithGates.ThreeXors.LPN.hasCircuit_back (G : ExtraGates.Gates) {ι κ : Type}
    {f : _root_.ThreeXors.Bits ι → _root_.ThreeXors.Bits κ} {S : Nat} (h : ExtraGates.HasCircuit G f S) :
    ExtraGates.HasCircuit G (ι := ι) (κ := κ) f S := h

namespace GateRows

/-- Some perfectly correct obfuscator of size `T`, for `l` inputs and `t` gates, is `S`-secure. -/
def At (l t T S : Nat) : Prop := ∃ O : CircuitObfuscation.Obfuscator l t, O.Fits T ∧ O.Keeps ∧ O.Hides S

/-- For all large `t`, some obfuscator of polynomial size for `t` inputs and gates is 2^(4t)-secure. -/
def ObfuscatorsForAllInputs : Prop := ∃ a N, ∀ t ≥ N, At t t (t ^ a) (2 ^ (4 * t))

/-- For every `j` and all large `t`, some obfuscator for A log t inputs is t^j-secure. Its size t^a depends neither on
`A` nor on `j`. -/
def ObfuscatorsForFewInputs : Prop := ∃ a, ∀ A j, ∃ N, ∀ t ≥ N, At (A * t.log2) t (t ^ a) (t ^ j)

/-- The assumption `T` and a hard hint problem give the obfuscators for few inputs if both hold against polynomial size,
and those for all circuits if both hold against subexponential size. -/
def WithHint (T : (Nat → Nat → Prop) → Prop) : Prop :=
  ((∀ j, T (ThreeXors.polynomialSize j)) → ThreeXors.HintHardPolynomially → ObfuscatorsForFewInputs) ∧
  ∀ s r, 0 < s → 0 < r →
    T (ThreeXors.subexponentialSize s) → ThreeXors.HintHardSubexponentially r → ObfuscatorsForAllInputs

/-- This holds for the assumption of Theorem 11.3(a), a local generator with a public index. -/
def LocalGeneratorGivesObfuscators : Prop := ∀ k d, 0 < d → ∃ e, 0 < e ∧ ∀ c, WithHint (Local.LocalGenerator k d c e)

open ThreeXors ThreeXors.Bridge Pke Pke.Obf Pke.Keys Filter CircuitObfuscation

/-- Publishing the description itself is a perfectly correct obfuscator of polynomial size. It serves at the small
sizes, where no security is claimed. -/
theorem exists_identity_obfuscator : ∃ u, ∀ l t, ∃ O : Obfuscator l t, O.Fits ((l + t + t + 2) ^ u) ∧ O.Keeps := by
  obtain ⟨u, universal⟩ := Kdm.exists_hasCirc_run
  refine ⟨u + 5, fun l t => ⟨ofObf (r := 0) ⟨Prod.fst, fun p => Notions.Description.run (s := t) p.1 p.2⟩, ?_,
    ofObf_keeps fun c x j => by simp [Law.pr]⟩⟩
  have a : (l + t + t + 2) ^ 5 ≤ (l + t + t + 2) ^ (u + 5) := Nat.pow_le_pow_right (by omega) (by omega)
  have b : 4 * (l + t + t) ^ 2 + (l + t + t) ≤ (l + t + t + 2) ^ 5 := by
    generalize l + t + t = x
    have : (x + 2) ^ 5 = x ^ 5 + 10 * x ^ 4 + 40 * x ^ 3 + 80 * x ^ 2 + 80 * x + 32 := by ring
    omega
  exact ofObf_fits (by omega) (by omega) (by omega) IsProj.id.fst.hasCirc
    ((universal ..).mono (Nat.pow_le_pow_right (by omega) (by omega)))

/-- Encodings of size t^e with security `S` give an obfuscator of size t^(e+4) with security `S'`, if 2^l S' ≤ S. -/
theorem obfuscator_at_of_encodings : ∃ k, ∀ {l t e S S' : ℕ}, HasEncodings (t ^ (2 * k)) (t ^ e) S (1 / S) →
    l ≤ t → 40 ≤ t → 0 < S' → 2 ^ l * S' ≤ S → At l t (t ^ (e + 4)) S' := by
  obtain ⟨k, obf⟩ := HasEncodings.exists_obf
  refine ⟨k, fun {l t e S S'} h short large pos le => ?_⟩
  obtain ⟨r, b, O, errs, hides, lens, c₁, c₂⟩ := obf h (program_le k short (by omega))
  -- A description has at most 36 t² bits, so all lengths fit in t^(e+4).
  have sq : (l + t + t) ^ 2 ≤ (3 * t) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have p : 0 < t ^ e := Nat.pow_pos (by omega)
  have t3 : 40 * t ^ 2 ≤ t ^ 3 := by rw [pow_succ t 2, mul_comm]; exact Nat.mul_le_mul_left _ large
  have t2 : t ≤ t ^ 2 := Nat.le_self_pow (by decide) _
  have a₁ : t ^ 3 ≤ t ^ (e + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have a₂ : t ^ e ≤ t ^ (e + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have a₃ : t ^ (e + 3) * 40 ≤ t ^ (e + 4) := by rw [pow_succ t (e + 3)]; exact Nat.mul_le_mul_left _ large
  rw [mul_pow] at sq
  exact ⟨ofObf O, ofObf_fits (by omega) (by omega) (by omega) (c₁.mono (by omega)) (c₂.mono (by omega)),
    ofObf_keeps errs, ofObf_hides (hides_mono hides pos le)⟩

/-- Encodings at the level 2^(m/s) for all large scales `m` give the obfuscators for all circuits. -/
theorem obfuscatorsForAllInputs_of_encodings {c s N : ℕ} (hs : 0 < s)
    (h : ∀ m ≥ N, Enc c m (2 ^ (m / s))) : ObfuscatorsForAllInputs := by
  obtain ⟨k, obfuscate⟩ := obfuscator_at_of_encodings
  obtain ⟨j, hj⟩ : ∃ j, j = 2 * k := ⟨_, rfl⟩
  rw [← hj] at obfuscate
  refine ⟨c * (s * (4 * (j + 1))) + 4, eventually_atTop.1 ?_⟩
  filter_upwards [tendsto_log_two.eventually_ge_atTop (N + 1), eventually_ge_atTop 40] with t large pos
  -- The scale 4 s (j + 1) log t gives security 2^(t²), which pays for the loss 2^t.
  have big : 4 * (j + 1) ≤ s * (4 * (j + 1)) := Nat.le_mul_of_pos_left _ hs
  have lx : Nat.log 2 t ≤ s * (4 * (j + 1)) * Nat.log 2 t := Nat.le_mul_of_pos_left _ (by omega)
  refine obfuscate (hasEncodings_of_atLevel (j := j) (S := 2 ^ t ^ 2) (h (s * (4 * (j + 1)) * Nat.log 2 t) (by omega))
    (by omega) (by omega) (by omega) (Nat.two_pow_pos _)
    (Nat.pow_le_pow_right two_pos (by
      rw [mul_assoc, Nat.mul_div_cancel_left _ hs]
      exact pow_le_two_pow_mul_log (by omega) (by omega)))) le_rfl pos (Nat.two_pow_pos _) ?_
  rw [← pow_add, sq]
  exact Nat.pow_le_pow_right two_pos (le_trans (by omega) (Nat.mul_le_mul_right t pos))

/-- Encodings at the level j m, for every `j` and all large scales `m`, give the obfuscators for few inputs. -/
theorem obfuscatorsForFewInputs_of_encodings {c : ℕ} (h : ∀ j, ∃ N, ∀ m ≥ N, Enc c m (j * m)) :
    ObfuscatorsForFewInputs := by
  obtain ⟨k, obfuscate⟩ := obfuscator_at_of_encodings
  obtain ⟨j, hj⟩ : ∃ j, j = 2 * k := ⟨_, rfl⟩
  rw [← hj] at obfuscate
  refine ⟨c * (2 * (j + 1)) + 4, fun A C => eventually_atTop.1 ?_⟩
  obtain ⟨N, h⟩ := h (A + C)
  have short : ∀ᶠ t : ℕ in atTop, A * t.log2 ≤ t := by
    simp only [Nat.log2_eq_log_two]
    growth
  filter_upwards [tendsto_log_two.eventually_ge_atTop (N + 1), eventually_ge_atTop 40, short] with t large pos short
  -- The scale 2 (j + 1) log t gives security t^(A+C), which pays for the loss t^A.
  have lx : Nat.log 2 t ≤ 2 * (j + 1) * Nat.log 2 t := Nat.le_mul_of_pos_left _ (by omega)
  refine obfuscate (hasEncodings_of_atLevel (j := j) (S := t ^ (A + C)) (h (2 * (j + 1) * Nat.log 2 t) (by omega))
      (by omega) (by omega) (by omega) (Nat.pow_pos (by omega)) (by
    rw [← mul_assoc]
    refine pow_le_two_pow_mul_log ?_ (by omega)
    rw [mul_comm 2 (A + C)]
    exact Nat.mul_le_mul_left _ (by omega))) short pos (Nat.pow_pos (by omega)) ?_
  rw [mul_comm A, pow_mul, pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.log2_self_le (by omega)) A)

end GateRows

open ThreeXors Filter Pke.WeakPrfs.Lin Pke.LookupMatrices in
/-- The choice of levels in the proof of Theorem 11.3, for the polynomial and the subexponential case. -/
theorem GateRows.margin_obfuscators_of_encodings (Co : LocalGeneratorGivesEncodings) :
    GateRows.LocalGeneratorGivesObfuscators := fun k d hd => by
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  obtain ⟨e, he, Co⟩ := Co k d hd
  refine ⟨⌈e⌉₊, Nat.pos_of_ne_zero fun h0 => absurd (Nat.le_ceil e) (by rw [h0, Nat.cast_zero]; exact not_le.2 he),
    fun c₀ => ?_⟩
  obtain ⟨C, Y, c, f, m₀, hC, hY, core⟩ := Co c₀
  refine ⟨fun T H => ?_, fun r r' hr hr' T ⟨N', H⟩ => ?_⟩
  -- The polynomial case. The level j m needs the hypotheses at the level q m, with q = f (j + 1).
  · refine GateRows.obfuscatorsForFewInputs_of_encodings (c := c) fun j => ?_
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
  -- The subexponential case. We aim for the level B = 2^(m/s), with s more than twice r and r'.
  · obtain ⟨N, T⟩ := hasLocalGenerator_of_hypothesis_real he T
    obtain ⟨s, hs⟩ : ∃ s, s = 2 * (r + r' + 1) := ⟨_, rfl⟩
    have spos : 0 < s := by omega
    have ev : ∀ᶠ m : ℕ in atTop, f * (m + 1) ≤ 2 ^ (m / s) :=
      Pke.UpExp.eventually_le_two_pow (α := 1) (by growth) (Pke.LowExp.id.div_const one_pos spos) one_pos
    obtain ⟨m₁, ev⟩ := eventually_atTop.1 ev
    refine GateRows.obfuscatorsForAllInputs_of_encodings (c := c) (N := m₀ + m₁ + N + N' + 1) spos fun m hm => ?_
    have ev := ev m (by omega)
    have B := Nat.two_pow_pos (m / s)
    -- The hypotheses hold at the level B² at every scale from m on.
    have two {ρ x : ℕ} (pos : 0 < ρ) (le : 2 * ρ ≤ s) (hx : m ≤ x) : 2 ^ (m / s) * 2 ^ (m / s) ≤ 2 ^ (x / ρ) := by
      rw [← pow_add]
      refine pow ((Nat.le_div_iff_mul_le pos).2 (le_trans ?_ ((Nat.div_mul_le_self m s).trans hx)))
      rw [← two_mul, mul_comm 2, mul_assoc]
      exact Nat.mul_le_mul_left _ le
    -- The construction needs no more than this.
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

open Pke.LookupMatrices in
/-- A local generator and a hard hint problem give both kinds of obfuscators. -/
theorem GateRows.margin_obfuscators_from_local_generator : GateRows.LocalGeneratorGivesObfuscators :=
  GateRows.margin_obfuscators_of_encodings (local_generator_gives_encodings Pke.Halving.pads_from_lookup_matrices
    Pke.WeakPrfs.Lin.three_objects_give_encodings locality_gives_matrix)
