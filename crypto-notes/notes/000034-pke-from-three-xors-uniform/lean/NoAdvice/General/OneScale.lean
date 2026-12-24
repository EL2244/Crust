import NoAdvice.Circuits.HardGates
import NoAdvice.General.Constants
import NoAdvice.General.Generator
import NoAdvice.General.Tables
import NoAdvice.Tools.Laws

/-! # From the three objects to tables and a generator

A parameter consists of constants, a scale, and data that only the reduction uses. The tables and the generator are
computed from the constants and the scale alone. Given the three objects, the reduction fills in the other data so that
both are secure. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 4096
namespace NoAdvice
open Pke Pke.Schemes Pke.Keys Pke.BiasedNoise Pke.IndependentFactors Pke.Split Unif Time

/-- Constants and a scale z. The code omits the lengths `lam` and `lam'` of the pads' keys, and the gates. -/
structure Parameter (m c : ℕ) : Type where
  K : Constants m c
  z : ℕ
  large : K.z₀ ≤ z
  (lam lam' : ℕ)
  gates : Schemes.Hidden (Sig.R + 2) (K.W * z) (K.width z)

namespace Parameter
variable {m c : ℕ}

abbrev tree (a : Parameter m c) : Base Sig.ka m := a.K.base a.large

abbrev circuits (a : Parameter m c) : Pass.Circuits (Sig.R + 2) := a.gates.circ (a.K.D + 11)

def code (a : Parameter m c) : Unif.Tree := enc ((a.K.ω, a.K.g, a.K.W, a.K.D, a.K.P), a.z, 2 ^ a.z, 2 ^ (a.K.U * a.z))

theorem ptime_constants : PTime code fun a : Parameter m c => (a.K.ω, a.K.g, a.K.W, a.K.D, a.K.P) := PTree.self.fst

theorem ptime_scale : PTime code fun a : Parameter m c => (a.z, 2 ^ a.z, 2 ^ (a.K.U * a.z)) := PTree.self.snd

theorem uBase : UBase code (tree (m := m) (c := c)) :=
  ⟨ptime_constants.fst, ptime_constants.snd.fst, ptime_scale.fst, ptime_scale.snd.snd⟩

theorem ptime_depth : PTime code fun a : Parameter m c => a.K.D + 11 :=
  ptime_constants.snd.snd.snd.fst.addNat (.const 11)

theorem ptime_bias : PTime code fun a : Parameter m c => 2 ^ (a.K.P * a.z) :=
  uBase.two_pow (ptime_constants.snd.snd.snd.snd.mulNat ptime_scale.fst) fun a => a.K.bias_le_coordinates a.large

/-- The shape of the circuits is computed from the code, although their gates are not. -/
theorem uCircuits : Pass.UCircuits code (circuits (m := m) (c := c)) :=
  have hW : PTime code fun a : Parameter m c => a.K.W := ptime_constants.snd.snd.fst
  uCircuits_hidden gates
    (uBase.two_pow (hW.mulNat ptime_scale.fst) fun a =>
      (Nat.le_of_add_right_le (a.K.keys_le_width a.large)).trans (a.K.width_le a.large))
    (uBase.two_pow ((PTime.const 32).mulNat (hW.succ.mulNat ptime_scale.fst)) fun a => a.K.width_le a.large) ptime_depth

theorem expSize : ExpSize code fun a : Parameter m c => a.K.U * a.z :=
  ⟨5, fun a => code_le ((Nat.le_add_left ..).trans (a.K.large.trans a.large)) le_rfl (a.K.scale_le a.large)
    ((a.K.pos a.large).trans_le (a.K.scale_le a.large))⟩

/-- The parameter that the scheme uses at the scale y + z₀. -/
def plain (K : Constants m c) (y : ℕ) : Parameter m c := ⟨K, y + K.z₀, Nat.le_add_left .., 0, 0, .zero ..⟩

theorem ptree_plain (K : Constants m c) : PTree (budget id) fun y => (plain K y).code :=
  have scale : PTime (budget id) fun y => 2 ^ (y + K.z₀) :=
    (ptime_two_pow.mulNat (.const (2 ^ K.z₀))).congr fun _ => pow_add ..
  (PTime.const (K.ω, K.g, K.W, K.D, K.P)).pair
    ((ptime_level.addNat (.const K.z₀)).pair (scale.pair (scale.two_pow_mul K.U)))

end Parameter

theorem HardGates.extended {α α' : Type} [HasInput α] [HasInput α'] {e : α → Unif.Tree} {e' : α' → Unif.Tree} {R : ℕ}
    {Γ : α → Pass.Circuits R} {q : α → ℕ} (h : HardGates e Γ q) {χ : α' → α} (hχ : Extends e' e χ) :
    HardGates e' (fun a => Γ (χ a)) fun a => q (χ a) :=
  ⟨ptime_along h.labels χ hχ.code, ptime_along h.pad χ hχ.code, h.function.extend hχ, h.hint.extend hχ⟩

section Objects
variable {α : Type} [HasInput α] {e : α → Unif.Tree} {m c : ℕ} {K : Constants m c} {z : α → ℕ} (large : ∀ a, K.z₀ ≤ z a)
  (tree : UBase e fun a => K.base (large a))
  (function : HasFunction e (fun a => K.U * z a) (fun a => K.W * z a) fun _ => K.D)
  (hint : HasHint e fun a => (K.W + 1) * z a)
include tree function hint

/-- With keys of a suitable length, the three objects make the pads, rows and quadratic generators secure. -/
theorem Constants.exists_key_length (pads : HasSecurePads e (fun a => K.U * z a) (fun _ => K.g) fun a => K.ω * z a)
    {k : ℕ} (pos : 0 < k) (le : k ≤ m) : ∃ lam, BaseLaws e (fun a => K.base (large a)) k lam := by
  have : NeZero Sig.ka := ⟨by have := Sig.le_nB; unfold Sig.ka; omega⟩
  obtain ⟨lam, hlam, pads⟩ := pads _ tree (fun _ => ⟨rfl, rfl, rfl⟩) pos le
  refine ⟨lam, baseLaws tree hlam pads function hint fun a => ?_⟩
  have keys := K.keys_fit (large a)
  exact ⟨by omega, by omega, le_trans (Nat.mul_le_mul_right _ (by decide)) (K.width_le_chunk (z a))⟩

/-- The weak pseudorandom function and the hint problem supply gates that make the circuits hard. -/
theorem Constants.exists_gates : ∃ H : ∀ a, Schemes.Hidden (Sig.R + 2) (K.W * z a) (K.width (z a)),
    HardGates e (fun a => (H a).circ (K.D + 11)) fun a => 4 ^ (K.U * z a) := by
  have scale : PTime e fun a => 2 ^ z a := tree.two_pow tree.z fun a => K.scale_le (large a)
  refine hard_gates (Sig.R + 2) function hint tree.points (scale.two_pow_mul K.W)
    ((scale.two_pow_mul (K.W + 1)).two_pow_mul 32) (.const K.D) fun a => ?_
  have keys := K.keys_fit (large a)
  exact ⟨by omega, by omega, le_rfl, K.width_le (large a)⟩

end Objects

open Parameter in
/-- **Tables and a generator from the three objects** (Proposition 20.7). There is one family that has, for every ratio
κ and all large constants, tables and generators that are secure wherever the three objects are. -/
theorem one_scale : ∃ E, 0 < E ∧ ∃ F : ScaleFamily, ∀ κ x, ∃ j₀, ∀ j ≥ j₀, ∀ g, 2 ≤ g → g ^ g ≤ 2 ^ j →
    ∀ D ≤ x * (j + 1), Nonempty (F.Scales κ fun _ _ => ThreeObjects E x j g D (x * (j + 1) + 1)) := by
  -- The absolute constants k, c of the tables and k' of the generator.
  obtain ⟨k, c, kpos, draws⟩ := draws_tables
  obtain ⟨k', hk'⟩ := exists_gt (Sig.ka * 5 + Sig.c₀ (2 * Sig.ka + 1) + Sig.frameLen (2 * Sig.ka + 1) 24)
  have k'pos := Nat.zero_lt_of_lt hk'
  have : NeZero k' := ⟨k'pos.ne'⟩
  obtain ⟨E, Epos, constants⟩ := exists_constants (k + k') c
  -- The family.
  have scale : PTime Parameter.code fun a : Parameter (k + k') c => 2 ^ a.z := ptime_scale.snd.fst
  obtain ⟨tables⟩ := draws (p := fun a => a.K.P * a.z) (ℓ := fun a : Parameter (k + k') c => a.K.Λ * a.z) lam
    (Nat.le_add_right k k') uBase ((PTime.const 2).mulNat ptime_depth) scale uCircuits
    (fun a => a.K.depth_le a.large)
    (fun a => a.gates.fits (a.K.keys_le_width a.large) (a.K.levels_fit a.large)
      (Nat.le_of_add_right_le (a.K.circuits_fit a.z)))
    (fun a => a.K.bias_le a.large) fun a => a.K.saving_le a.z
  obtain ⟨generator⟩ := draws_generator (ka := Sig.ka) (k := k') (by have := Sig.le_nB; unfold Sig.ka; omega) (by omega)
    (by omega) (by omega) (Nat.le_add_left k' k) lam' uBase scale
    fun a => a.K.le_chunk a.large (le_trans (by omega) a.K.wide)
  refine ⟨E, Epos, ⟨_, _, _, _, _, _, _, _, tables, generator, scale, uBase.points, ptime_bias, expSize,
    fun a => lt_of_lt_of_le (by omega) (a.K.bias_le a.large), fun a => a.K.coordinates_le a.large⟩, fun κ x => ?_⟩
  -- The constants.
  refine (constants κ x).imp fun j₀ h j large g two le D deep => ?_
  obtain ⟨K, hω, hU, rfl, hW, rfl, ratio⟩ := h j large g two le D deep
  refine ⟨K.U, K.P, K.Λ, K.z₀, hU ▸ Nat.two_pow_pos _, ratio, plain K, ptree_plain K, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl, fun y hy ⟨pads, function, hint⟩ δ _ e'' χ hχ => ?_⟩
  -- The reduction chooses the key lengths and the gates.
  simp only [← hU, ← hω, ← hW] at pads function hint
  have large (a) : K.z₀ ≤ y a + K.z₀ := Nat.le_add_left ..
  have tree : UBase _ fun a => K.base (large a) := uBase.pull (fun a => plain K (y a)) ((ptree_plain K).pull y hy)
  obtain ⟨lam, laws⟩ := Constants.exists_key_length large tree function hint pads kpos (Nat.le_add_right ..)
  obtain ⟨lam', laws'⟩ := Constants.exists_key_length large tree function hint pads k'pos (Nat.le_add_left ..)
  obtain ⟨H, hard⟩ := Constants.exists_gates large tree function hint
  let filled (a : δ) : Parameter (k + k') c := ⟨K, _, large (χ a), lam (χ a), lam' (χ a), H (χ a)⟩
  exact ⟨⟨filled, fun _ => rfl, laws.pull hχ, hard.extended hχ⟩, filled, fun _ => rfl, laws'.pull hχ⟩

end NoAdvice
