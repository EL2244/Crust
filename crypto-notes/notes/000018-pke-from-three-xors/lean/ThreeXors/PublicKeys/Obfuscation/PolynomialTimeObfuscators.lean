import ThreeXors.Background.Translation.ObfuscatorsOnStrings
import ThreeXors.Compression.NoiseSystem.WeakerSecurityBounds
import ThreeXors.Definitions.Quantum
import ThreeXors.GeneralTheorem.Parameters.ObfuscationFromTwoScales
import ThreeXors.IndependentFactors.QuadraticGenerator.WeakeningHypotheses
import ThreeXors.IndependentFactors.Shifts.NoiseFactors.KeysAndTheirTables
import ThreeXors.IndependentFactors.Shifts.Windows.RemainderLiteralsAndGrids
import ThreeXors.Pads.FewerFactors.ValuesAtMovedPoints
import ThreeXors.Pads.Splitting.ExtraSummandsAndPlayers
import ThreeXors.Pads.TwoPartDecomposition.ComposingMerges
import ThreeXors.Pads.TwoPartDecomposition.LowDegreeModuloProducts
import ThreeXors.Pads.TwoPartDecomposition.RefereeAndPlayers
import ThreeXors.Pads.TwoPartDecomposition.WhatTheRefereeKnows
import ThreeXors.ThreeObjects.MatrixAndFunction.ComposingLocalGenerators
import Foundations.Machines

/-! # The two polynomial-time obfuscators

Theorem 11.2(c) and (d) from the general construction, as in Proposition 29.12(b). A family of obfuscators that is
subexponentially secure in its scale is indexed anew by the size t of the circuit. It is then an obfuscator with a
common random string (`obfuscator_with_common_string`). An obfuscator in the plain model draws the string itself and
includes it in its output (`uniform`). Both are 2^(4t)-secure, which is more than the theorem needs. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 4096
namespace Pke.Schemes
open Pke.Keys Pke.IndependentFactors Pke.WeakPrfs.Lin Unif Crypto

/-- A polynomially bounded function is at most t^a for all t ≥ 2. -/
theorem le_pow_of_pbound {f : ℕ → ℕ} (h : PBound (Coded.enc : ℕ → Unif.Tree) f) : ∃ a, ∀ t ≥ 2, f t ≤ t ^ a := by
  obtain ⟨c, hc⟩ := h
  refine ⟨3 * c, fun t two => (hc t).trans ?_⟩
  replace two : 2 ≤ t := two
  have base : 2 * t + 2 ≤ t ^ 3 := by monomial_bound two
  rw [pow_mul, size_enc_nat]
  exact Nat.pow_le_pow_left base c

/-- For circuits with `t` inputs and gates, take the scale 4 s log t. The running time is then polynomial in `t`, and
the security level is at least t², which pays for the loss 2^t. All strings are padded to one polynomial length `P`. -/
theorem obfuscators_by_circuit_size (F : ObfuscatorFamily) {s N : ℕ} (hs : 0 < s)
    (h : ∀ m ≥ N, ObfuscatorAt F m (2 ^ (m / s))) :
    ∃ (P : LenExpr) (O : ∀ t, V (P.eval t) → Obf t t (P.eval t) (P.eval t)) (N' : ℕ),
      UPub (Coded.enc : ℕ → Unif.Tree) O ∧
      ∀ t ≥ N', Good (O t) (2 ^ (4 * t + 1)) (lv (4 * t + 1)) (lv (4 * t + 1)) := by
  -- At the scale m = 4 s log t, time polynomial in 2^m is polynomial in t.
  have log : PTime (Coded.enc : ℕ → Unif.Tree) fun t => s * 4 * Nat.log 2 t :=
    (PTime.const (s * 4)).mulNat (.log (.const 2) .self)
  have bud : PTime (Coded.enc : ℕ → Unif.Tree) fun t => 2 ^ (s * 4 * Nat.log 2 t) :=
    (ptime_two_pow_mul (s * 4)).pull (Nat.log 2) ptree_budget_log
  have tree : PTree (Coded.enc : ℕ → Unif.Tree) fun t =>
      Unif.Tree.node (budget id (s * 4 * Nat.log 2 t)) (Coded.enc t) :=
    PTree.node (PTree.node log bud) PTree.self
  have time := F.time.pull (fun t : ℕ => (s * 4 * Nat.log 2 t, t)) tree
  -- Pad all strings to one length.
  obtain ⟨P, long⟩ := ((time.pub.addNat time.coins).addNat time.text).exists_lenExpr_ge
  obtain ⟨N', large⟩ := Filter.eventually_atTop.1 (tendsto_log_two.eventually_ge_atTop (N + 1))
  refine ⟨P, _, N' + 6, time.pad (ptime_lenExpr P), fun t ht => Good.pad ?_ (long t)⟩
  -- The level 2^(m/s) is at least t² ≥ 6t, which leaves 4t + 1 after the loss 2^t.
  have large := large t (by omega)
  have four : 4 * Nat.log 2 t ≤ s * 4 * Nat.log 2 t := by rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ hs
  have sq : t ^ 2 ≤ 2 ^ (4 * Nat.log 2 t) := pow_le_two_pow_mul_log (by omega) (by omega)
  have six : 6 * t ≤ t ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right t (by omega)
  have up := Nat.pow_le_pow_right two_pos four
  have good := h (s * 4 * Nat.log 2 t) (by omega) t (by omega)
  rw [show s * 4 * Nat.log 2 t / s = 4 * Nat.log 2 t by rw [mul_assoc, Nat.mul_div_cancel_left _ hs]] at good
  refine good.mono (Nat.pow_le_pow_right two_pos (by omega)) ?_ (lv_le (by omega))
  have := loss_lv (Z := 2 ^ t) (β := 4 * t + 1) (L := 2 ^ (4 * Nat.log 2 t)) le_rfl (by omega)
  rwa [Nat.cast_pow, Nat.cast_two] at this

/-- Restates a bound on a probability in the terms of the working definitions, where probabilities are rational. -/
theorem plain_le {n S : ℕ} {E : V n → Prop} (h : (unif (V n)).pr E ≤ 1 / S) :
    ThreeXors.prob (ThreeXors.bits n) E ≤ 1 / (S : ℚ) :=
  le_of_eq_of_le (ThreeXors.Bridge.prob_eq (Ω := V n) (ThreeXors.full_bits n) E).symm (prob_le_iff.2 h)

/-! ## With a common random string -/

/-- The obfuscators `O` as one obfuscator with a common random string, whose maps read their arguments from a single
string. -/
def withCommonString {t B : ℕ} (O : V B → Obf t t B B) : _root_.ThreeXors.ObfuscatorWithSetup t :=
  ⟨B, B, B, fun z : V (B + (4 * (t + t + t) ^ 2 + B)) => (O (left z)).obf (left (right z), right (right z)),
    fun z : V (B + (B + t)) => (O (left z)).eval (left (right z), right (right z))⟩

/-- Fixing the common string to `y` gives back the obfuscator `O y`. -/
theorem withCommonString_fix {t B : ℕ} (O : V B → Obf t t B B) (y : V B) :
    (withCommonString O).fix y = GateRows.ofObf (O y) := by
  have a : (fun z : V (4 * (t + t + t) ^ 2 + B) =>
      (O (left (Fin.append y z))).obf (left (right (Fin.append y z)), right (right (Fin.append y z)))) =
      fun z => (O y).obf (left z, right z) := by simp only [left_append, right_append]
  have b : (fun z : V (B + t) =>
      (O (left (Fin.append y z))).eval (left (right (Fin.append y z)), right (right (Fin.append y z)))) =
      fun z => (O y).eval (left z, right z) := by simp only [left_append, right_append]
  unfold _root_.ThreeXors.ObfuscatorWithSetup.fix GateRows.ofObf
  rw [ThreeXors.Bridge.append_fun, ← a, ← b]
  rfl

/-- The length 4 (3t)² of a description with t inputs, gates and outputs, as an expression in t. -/
def descriptionLenExpr : LenExpr := .mul (.const 4) (.pow (.add (.add .var .var) .var) 2)

variable {P : LenExpr} {O : ∀ t, V (P.eval t) → Obf t t (P.eval t) (P.eval t)}

/-- A polynomial-time family has lengths and circuits of size t^a. -/
theorem UPub.sized (h : UPub (Coded.enc : ℕ → Unif.Tree) O) :
    ∃ a, ∀ t ≥ 2, 4 * (t + t + t) ^ 2 + 2 * P.eval t + t ≤ t ^ a ∧
      HasCirc (fun q : V (P.eval t) × V (4 * (t + t + t) ^ 2) × V (P.eval t) => (O t q.1).obf q.2) (t ^ a) ∧
      HasCirc (fun q : V (P.eval t) × V (P.eval t) × V t => (O t q.1).eval q.2) (t ^ a) := by
  have hP := h.pub
  have hk : PTime (Coded.enc : ℕ → Unif.Tree) fun t => 4 * (t + t + t) ^ 2 := ptime_lenExpr descriptionLenExpr
  obtain ⟨s₁, h₁, c₁⟩ :=
    PTime.hasCirc (f := fun t (q : V (P.eval t) × V (4 * (t + t + t) ^ 2) × V (P.eval t)) => (O t q.1).obf q.2) h.obf
      ((PSpace.cube hP).prod ((PSpace.cube hk).prod (.cube hP))) (.cube hP)
  obtain ⟨s₂, h₂, c₂⟩ := PTime.hasCirc (f := fun t (q : V (P.eval t) × V (P.eval t) × V t) => (O t q.1).eval q.2) h.eval
    ((PSpace.cube hP).prod ((PSpace.cube hP).prod (.cube h.inputs))) (.cube h.gates)
  obtain ⟨a, ha⟩ :=
    le_pow_of_pbound ((((hk.pbound.add ((PBound.const 2).mul hP.pbound)).add h.inputs.pbound).add h₁).add h₂)
  exact ⟨a, fun t two => have := ha t two; ⟨by omega, (c₁ t).mono (by omega), (c₂ t).mono (by omega)⟩⟩

/-- Both maps of the obfuscator with a common random string run in polynomial time. -/
theorem withCommonString_polyTime (h : UPub (Coded.enc : ℕ → Unif.Tree) O) :
    ThreeXors.PolyTime _ _ (fun t => (withCommonString (O t)).obf) ∧
    ThreeXors.PolyTime _ _ (fun t => (withCommonString (O t)).eval) := by
  have hP := h.pub
  have ht := h.inputs
  have hk : PTime (Coded.enc : ℕ → Unif.Tree) fun t => 4 * (t + t + t) ^ 2 := ptime_lenExpr descriptionLenExpr
  constructor
  · have rest : PTime (ext Coded.enc fun t : ℕ => V (P.eval t + (4 * (t + t + t) ^ 2 + P.eval t))) fun p => right p.2 :=
      .right hP.weaken (hk.addNat hP).weaken .var
    have main : PTime (ext Coded.enc fun t : ℕ => V (P.eval t + (4 * (t + t + t) ^ 2 + P.eval t))) fun p =>
        (O p.1 (left p.2)).obf (left (right p.2), right (right p.2)) :=
      h.obf.substAlong (f := fun t (q : V (P.eval t) × V (4 * (t + t + t) ^ 2) × V (P.eval t)) => (O t q.1).obf q.2)
        _ ptree_ext
        ((PTime.left hP.weaken .var).pair ((PTime.left hk.weaken rest).pair (.right hk.weaken hP.weaken rest)))
    exact ThreeXors.Bridge.polyTime (polyTime_of_ptime (la := P.add (descriptionLenExpr.add P)) (lb := P) main)
  · have rest : PTime (ext Coded.enc fun t : ℕ => V (P.eval t + (P.eval t + t))) fun p => right p.2 :=
      .right hP.weaken (hP.addNat ht).weaken .var
    have main : PTime (ext Coded.enc fun t : ℕ => V (P.eval t + (P.eval t + t))) fun p =>
        (O p.1 (left p.2)).eval (left (right p.2), right (right p.2)) :=
      h.eval.substAlong (f := fun t (q : V (P.eval t) × V (P.eval t) × V t) => (O t q.1).eval q.2) _ ptree_ext
        ((PTime.left hP.weaken .var).pair ((PTime.left hP.weaken rest).pair (.right hP.weaken ht.weaken rest)))
    exact ThreeXors.Bridge.polyTime (polyTime_of_ptime (la := P.add (P.add .var)) (lb := .var) main)

/-- **The conclusion of Theorem 11.2(c).** All common strings but a fraction 2^-t give a perfectly correct and
2^(4t)-secure obfuscator. -/
theorem obfuscator_with_common_string (h : UPub (Coded.enc : ℕ → Unif.Tree) O) {N : ℕ}
    (good : ∀ t ≥ N, Good (O t) (2 ^ (4 * t + 1)) (lv (4 * t + 1)) (lv (4 * t + 1))) :
    _root_.Schemes.StrongObfuscatorWithSetupExists := by
  obtain ⟨a, sized⟩ := h.sized
  refine ⟨fun t => withCommonString (O t), a, N + 2, (withCommonString_polyTime h).1, (withCommonString_polyTime h).2,
    fun t ht => ⟨fun (y : V (P.eval t)) => ?_, ?_⟩⟩
  -- Every string gives circuits of polynomial size.
  · obtain ⟨lens, c₁, c₂⟩ := sized t (by omega)
    refine (withCommonString_fix (O t) y).symm ▸ (show (GateRows.ofObf (O t y)).Fits (t ^ a) from ?_)
    exact GateRows.ofObf_fits (by omega) (by omega) (by omega)
      (c₁.comp_proj (f := fun p => (y, p)) ((IsProj.const _).prodMk .id))
      (c₂.comp_proj (f := fun p => (y, p)) ((IsProj.const _).prodMk .id))
  -- Few strings are bad.
  · have few := (good t (by omega)).mono (Nat.pow_le_pow_right two_pos (Nat.le_succ _)) (lv_le (Nat.le_succ _))
      (lv_le (show t ≤ _ by omega))
    refine plain_le (n := P.eval t) (le_trans (Law.pr_mono _ fun y => mt fun fine => ?_) few)
    rw [withCommonString_fix]
    exact ⟨GateRows.ofObf_keeps fine.1, GateRows.ofObf_hides fine.2⟩

/-! ## In the plain model -/

/-- The obfuscator of Lemma 29.2(c), which draws the common string as a part of its coins and includes it in its
output. -/
def publishString {t B : ℕ} (O : V B → Obf t t B B) : Obf t t (B + B) (B + B) :=
  ⟨fun p => Fin.append (left p.2) ((O (left p.2)).obf (p.1, right p.2)), fun p => (O (left p.1)).eval (right p.1, p.2)⟩

/-- Publishing the string adds the fraction of bad strings to the advantage. -/
theorem publishString_hides {t B S : ℕ} {O : V B → Obf t t B B} {ε η : ℝ} (pos : 0 ≤ ε) (h : Good O S ε η) :
    (publishString O).Hides S (ε + η) := fun c c' same => by
  have key (c) : (law fun ρ => (publishString O).obf (c, ρ)) =
      law fun q : V B × V B => (Fin.append q.1 ((O q.1).obf (c, q.2)) : V (B + B)) := by
    rw [← law_comp (law_bijective (Fin.appendEquiv B B).bijective)]
    refine law_congr fun q => ?_
    change Fin.append (left (Fin.append q.1 q.2))
      ((O (left (Fin.append q.1 q.2))).obf (c, right (Fin.append q.1 q.2))) = _
    simp only [left_append, right_append]
  rw [key, key]
  refine Indist.law_prod_bad pos h fun y fine => ?_
  exact ((not_not.1 fine).2 c c' same).map_proj (f := fun b : V B => (Fin.append y b : V (B + B)))
    ((IsProj.const _).append .id)

/-- Coins that begin with a good string are correct for all descriptions and inputs. -/
theorem publishString_almostAlwaysCorrect {t B S S' : ℕ} {O : V B → Obf t t B B} {ε : ℝ} (h : Good O S ε (1 / S')) :
    _root_.ThreeXors.AlmostAlwaysCorrect (GateRows.ofObf (publishString O)) S' := by
  have few : ((unif (V B)).pr fun y => ¬(O y).Errs 0) ≤ 1 / S' := le_trans (Law.pr_mono _ fun y => mt And.left) h
  have cut : law (left : V (B + B) → V B) = unif _ :=
    law_restrict fun i j e => Fin.ext (congrArg (Fin.val (n := B + B)) e)
  rw [← cut, pr_law] at few
  refine plain_le (n := B + B) (le_trans (Law.pr_mono _ fun ρ ⟨c, x, ne⟩ errs => ne ?_) few)
  rw [ThreeXors.Bridge.append_fun, CircuitObfuscation.run_eq]
  have key (c : V (4 * (t + t + t) ^ 2)) (x : V t) : (publishString O).eval
      (left (Fin.append ((publishString O).obf (left (Fin.append c ρ), right (Fin.append c ρ))) x),
        right (Fin.append ((publishString O).obf (left (Fin.append c ρ), right (Fin.append c ρ))) x)) =
      Notions.Description.run (n := t) (s := t) (m := t) c x := by
    simp only [publishString, left_append, right_append]
    exact funext (errs.eq c _ x)
  exact key c x

/-- The obfuscator that publishes its string runs in polynomial time. -/
theorem publishString_polyTime (h : UPub (Coded.enc : ℕ → Unif.Tree) O) :
    ThreeXors.PolyTime _ _ (fun t => (GateRows.ofObf (publishString (O t))).obf) ∧
    ThreeXors.PolyTime _ _ (fun t => (GateRows.ofObf (publishString (O t))).eval) := by
  have hP := h.pub
  have ht := h.inputs
  have hk : PTime (Coded.enc : ℕ → Unif.Tree) fun t => 4 * (t + t + t) ^ 2 := ptime_lenExpr descriptionLenExpr
  constructor
  · have rest : PTime (ext Coded.enc fun t : ℕ => V (4 * (t + t + t) ^ 2 + (P.eval t + P.eval t))) fun p => right p.2 :=
      .right hk.weaken (hP.addNat hP).weaken .var
    have main : PTime (ext Coded.enc fun t : ℕ => V (4 * (t + t + t) ^ 2 + (P.eval t + P.eval t))) fun p =>
        (O p.1 (left (right p.2))).obf (left p.2, right (right p.2)) :=
      h.obf.substAlong (f := fun t (q : V (P.eval t) × V (4 * (t + t + t) ^ 2) × V (P.eval t)) => (O t q.1).obf q.2)
        _ ptree_ext
        ((PTime.left hP.weaken rest).pair ((PTime.left hk.weaken .var).pair (.right hP.weaken hP.weaken rest)))
    exact ThreeXors.Bridge.polyTime (polyTime_of_ptime (la := descriptionLenExpr.add (P.add P)) (lb := P.add P)
      ((PTime.left hP.weaken rest).finAppend main))
  · have rest : PTime (ext Coded.enc fun t : ℕ => V (P.eval t + P.eval t + t)) fun p => left p.2 :=
      .left (hP.addNat hP).weaken .var
    have main : PTime (ext Coded.enc fun t : ℕ => V (P.eval t + P.eval t + t)) fun p =>
        (O p.1 (left (left p.2))).eval (right (left p.2), right p.2) :=
      h.eval.substAlong (f := fun t (q : V (P.eval t) × V (P.eval t) × V t) => (O t q.1).eval q.2) _ ptree_ext
        ((PTime.left hP.weaken rest).pair
          ((PTime.right hP.weaken hP.weaken rest).pair (.right (hP.addNat hP).weaken ht.weaken .var)))
    exact ThreeXors.Bridge.polyTime (polyTime_of_ptime (la := (P.add P).add .var) (lb := .var) main)

/-- Publishing the string takes no further gates. -/
theorem publishString_hasCirc {t B T : ℕ} {O : V B → Obf t t B B}
    (c₁ : HasCirc (fun q : V B × V (4 * (t + t + t) ^ 2) × V B => (O q.1).obf q.2) T)
    (c₂ : HasCirc (fun q : V B × V B × V t => (O q.1).eval q.2) T) :
    HasCirc (publishString O).obf T ∧ HasCirc (publishString O).eval T := by
  have a := c₁.comp_proj (f := fun p : V (4 * (t + t + t) ^ 2) × V (B + B) => (left p.2, p.1, right p.2)) (by fun_prop)
  have first : IsProj fun p : V (4 * (t + t + t) ^ 2) × V (B + B) => (left p.2 : V B) := by fun_prop
  have glue : IsProj fun p : V B × V B => (Fin.append p.1 p.2 : V (B + B)) := by fun_prop
  exact ⟨(glue.comp_circ ((first.hasCirc (s := 0)).prodMk a)).mono (by omega),
    c₂.comp_proj (f := fun p : V (B + B) × V t => (left p.1, right p.1, p.2)) (by fun_prop)⟩

/-- **The conclusion of Theorem 11.2(d).** There is a polynomial-time obfuscator in the plain model that is
2^(4t)-secure and correct for all coins but a fraction 2^-t. -/
theorem uniform (h : UPub (Coded.enc : ℕ → Unif.Tree) O) {N : ℕ}
    (good : ∀ t ≥ N, Good (O t) (2 ^ (4 * t + 1)) (lv (4 * t + 1)) (lv (4 * t + 1))) :
    _root_.Schemes.StrongObfuscatorExists := by
  obtain ⟨a, sized⟩ := h.sized
  refine ⟨fun t => GateRows.ofObf (publishString (O t)), a, N + 2, (publishString_polyTime h).1,
    (publishString_polyTime h).2, fun t ht => ?_⟩
  obtain ⟨lens, c₁, c₂⟩ := sized t (by omega)
  have good := good t (by omega)
  -- The advantage and the fraction of bad strings add up to 2^(-4t).
  have pos : (0 : ℝ) ≤ lv (4 * t + 1) := by unfold lv; positivity
  have twice : lv (4 * t + 1) + lv (4 * t + 1) ≤ lv (4 * t) := by
    have := loss_lv (Z := 2) (x := 1) (β := 4 * t) (L := 4 * t + 1) le_rfl le_rfl
    rw [Nat.cast_two] at this
    linarith
  exact ⟨GateRows.ofObf_fits (by omega) (by omega) (by omega)
      (publishString_hasCirc c₁ c₂).1 (publishString_hasCirc c₁ c₂).2,
    publishString_almostAlwaysCorrect (good.mono le_rfl le_rfl (lv_le (show t ≤ _ by omega))),
    GateRows.ofObf_hides (hides_le (publishString_hides pos good) (Nat.pow_le_pow_right two_pos (Nat.le_succ _)) twice)⟩

end Pke.Schemes

/-- Subexponential security at all large scales gives both polynomial-time obfuscators. -/
theorem Schemes.pubEnd : Schemes.FamilyGivesObfuscators := fun F _ _ hs h =>
  let ⟨_, _, _, time, good⟩ := Pke.Schemes.obfuscators_by_circuit_size F hs h
  ⟨Pke.Schemes.obfuscator_with_common_string time good, Pke.Schemes.uniform time good⟩
