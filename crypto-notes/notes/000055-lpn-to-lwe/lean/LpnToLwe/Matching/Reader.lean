import LpnToLwe.Matching.Gates
import LpnToLwe.Matching.Rounds
import Shared.Algebra.Fields.Defs
import Shared.LinearAlgebra.Logb

/-!
# The matching reader

The input wires give the values of a small set of linear maps to `F₃`. Any other linear map has a short derivation from
them, and so can be made known by few gates. The nine combinations of a map `f` and a bit make the pair known.
-/

noncomputable section
namespace LpnToLwe
open Complexity Filter Finset Pricing Real

namespace Matching

/-- A map is known together with a bit once their nine linear combinations are known. -/
theorem builds_pair {R β : Type} [CommRing R] [Fintype β] [DecidableEq β] {P : Pricing (β → F2)}
    {V : Submodule R ((β → F2) → R)} {n : ℕ} (three : IsUnit (3 : R))
    (any : ∀ f : β → ZMod 3, P.Builds V n (Known · (linearMap f))) (f : β → ZMod 3) (r : β) :
    P.Builds V (3 * 3 * n) (Known · fun y => (linearMap f y, y r)) := by
  have nine := Builds.all fun t : ZMod 3 × ZMod 3 => any fun i => t.1 * f i + if i = r then t.2 else 0
  rw [Fintype.card_prod, ZMod.card] at nine
  refine nine.imp fun V _ known => ?_
  have combination (t t' : ZMod 3) : Known V fun y => t * linearMap f y + (y r).val * t' := by
    intro v
    simpa only [linearMap, nsmul_eq_mul, mul_add, sum_add_distrib, mul_sum, mul_left_comm t, mul_ite, mul_zero,
      sum_ite_eq', mem_univ, ite_true] using known (t, t') v
  refine (known_affine three (linearMap f) (fun y => AddMonoidHom.mulLeft ((y r).val : ZMod 3))
    (fun t => by simpa using combination 0 t) fun t => by simpa using combination 1 t).of_determined
    fun y y' same => Prod.ext (Prod.mk.inj same).1 ?_
  exact (by decide : ∀ a b : F2, (a.val : ZMod 3) * 1 = b.val * 1 → a = b) _ _ (congrArg (·.2 1) same)

/-- If every vector of `K ^ β` is derivable, there is a reader on the bits `β` whose gates have up to `q` checks. -/
theorem Derivable.exists_reader {R K L β : Type} [CommRing R] [Field K] [Field L] [Fintype K] [Fintype L] [Algebra K L]
    [Algebra (ZMod 3) K] [Fintype β] [DecidableEq β] {N h : ℕ} (small : Derivable K L (β → K) N)
    (three : IsUnit (3 : R)) (checks : h ≤ Fintype.card L) : ∃ ρ : LinearReader R β (ZMod 3),
      ρ.toReader.size ≤ N * 3 + Fintype.card β * (N * (3 * 3 * (N * (3 * Fintype.card L ^ 5)))) ∧
        ρ.toReader.Fits h 2 := by
  let _ : Module (ZMod 3) L := .compHom L (algebraMap (ZMod 3) K)
  obtain ⟨A, nonempty, card, derives⟩ := small
  have := nonempty.to_subtype
  let trace (a : β → K) (r : β) := Algebra.trace (ZMod 3) K (a r)
  let value (y : β → F2) : (β → K) →+ ZMod 3 :=
    .mk' (fun a => linearMap (trace a) y) fun _ _ => by simp only [linearMap, trace, Pi.add_apply, map_add, smul_add,
      sum_add_distrib]
  let maps (a : A) := trace a
  have any (f : β → ZMod 3) :
      (balancedGates h 2).Builds (linearForms R maps) (N * (3 * Fintype.card L ^ 5)) (Known · (linearMap f)) := by
    choose a ha using fun r => Algebra.trace_surjective (ZMod 3) K (f r)
    obtain rfl : trace a = f := funext ha
    have inputs (a) (ha : a ∈ A) : Known (linearForms R maps) (value · a) := known_linearMap maps ⟨a, ha⟩
    exact ((derives a).builds three checks value inputs inputs).imp fun _ _ known => known a rfl
  obtain ⟨ρ, size, fits, -⟩ :=
    exists_linearReader maps (Builds.all fun r => Builds.all fun a => builds_pair three any (maps a) r)
  refine ⟨ρ, size.trans ?_, fits⟩
  rw [Fintype.card_coe, ZMod.card]
  gcongr

/-- The size `q` of the field of degree `2 ^ s` over the field with `3 ^ (s + 1)` elements. -/
def fieldSize (s : ℕ) : ℕ := (3 ^ (s + 1)) ^ 2 ^ s

theorem le_fieldSize (s : ℕ) : 3 ^ 2 ^ s ≤ fieldSize s := Nat.pow_le_pow_left (Nat.le_self_pow s.succ_ne_zero 3) _

theorem fieldSize_le (s : ℕ) : fieldSize s ≤ 2 ^ (2 * (s + 1) * 2 ^ s) := by
  rw [fieldSize, pow_mul, pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_le_pow_left (by decide) _) _

/-- Every large number is within a fourth power of the size of one of these fields. -/
theorem exists_fieldSize {x : ℝ} {s₀ : ℕ} (large : fieldSize s₀ < x) :
    ∃ s ≥ s₀, x ≤ fieldSize s ∧ fieldSize s ≤ x ^ 4 := by
  by_contra! none
  have below (s) (hs : s₀ ≤ s) : fieldSize s < x := by
    induction s, hs using Nat.le_induction with
    | base => exact large
    | succ s hs ih =>
      have step : fieldSize (s + 1) ≤ fieldSize s ^ 4 := by
        simp only [fieldSize, ← pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by rw [pow_succ]; nlinarith [Nat.zero_le (s * 2 ^ s)])
      exact not_le.1 fun le => (none _ (by omega) le).not_ge
        ((Nat.cast_le.2 step).trans (by rw [Nat.cast_pow]; gcongr))
  obtain ⟨s, hs⟩ := exists_nat_ge x
  have : s + s₀ < fieldSize (s + s₀) :=
    (Nat.lt_two_pow_self.trans (Nat.lt_pow_self (by decide))).trans_le (le_fieldSize _)
  exact (below (s + s₀) (by omega)).not_ge (hs.trans (Nat.cast_le.2 (by omega)))

/-- The reader in terms of its field: it has up to `2 ^ (B * s)` bits, up to `q` checks and size `q ^ E`, where `q = fieldSize s`. -/
theorem eventually_reader (B : ℕ) : ∃ E > 0, ∀ᶠ s in atTop, ∀ (R : Type) [CommRing R], IsUnit (3 : R) →
    ∀ (β : Type) [Fintype β] [DecidableEq β], Fintype.card β ≤ 2 ^ (B * s) → ∀ h ≤ fieldSize s,
      ∃ ρ : LinearReader R β (ZMod 3), ρ.toReader.size ≤ fieldSize s ^ E ∧ ρ.toReader.Fits h 2 := by
  obtain ⟨E, reaches⟩ := eventually_reaches B
  refine ⟨2 * E + 10, by omega, ?_⟩
  filter_upwards [reaches, show ∀ᶠ s : ℕ in atTop, B * s ≤ 2 ^ s by growth]
    with s reaches hs R _ three β _ _ bits h checks
  let K := GaloisField 3 (s + 1)
  let L := FiniteField.ExtensionOfDegree K (2 ^ s)
  have cardK : Fintype.card K = 3 ^ (s + 1) := GaloisField.fintype_card 3 _ s.succ_ne_zero
  have cardL : Fintype.card L = fieldSize s := by rw [FiniteField.card_extension K (by positivity), cardK, fieldSize]
  have small : Derivable K L (β → K) (Fintype.card L ^ E) := Derivable.of_finrank_le (reaches K L
    ⟨FiniteField.finrank_extensionOfDegree K (by positivity), cardK ▸ Nat.pow_le_pow_left (by decide) _⟩) (by simpa)
  obtain ⟨ρ, size, fits⟩ := small.exists_reader three (cardL ▸ checks)
  refine ⟨ρ, size.trans ?_, fits⟩
  have h3 : 3 ≤ fieldSize s := (Nat.le_self_pow (by positivity) 3).trans (le_fieldSize s)
  have hβ : Fintype.card β ≤ fieldSize s := bits.trans <|
    ((Nat.pow_le_pow_right two_pos hs).trans (Nat.pow_le_pow_left (by decide) _)).trans (le_fieldSize s)
  rw [cardL]
  generalize fieldSize s = q at h3 hβ
  calc _ ≤ q ^ E * q + q * (q ^ E * (q * q * (q ^ E * (q * q ^ 5)))) := by gcongr
    _ = q ^ (E + 1) + q ^ (2 * E + 9) := by ring
    _ ≤ 2 * q ^ (2 * E + 9) := by
      have := Nat.pow_le_pow_right (n := q) (by omega) (show E + 1 ≤ 2 * E + 9 by omega)
      omega
    _ ≤ _ := by rw [pow_succ' q (2 * E + 9)]; exact Nat.mul_le_mul_right _ (by omega)

end Matching
open Matching

/-- **Proposition 16.1.** An input of polylogarithmic length has a reader of size `n ^ O(c)` whose gates have order 2
and `n ^ c` checks. -/
theorem matchingReader (B : ℕ) : ∃ E : ℝ, 0 < E ∧ ∀ c : ℝ, 0 < c → ∀ᶠ n : ℕ in atTop,
    ∀ (R : Type) [CommRing R], IsUnit (3 : R) → ∀ (β : Type) [Fintype β] [DecidableEq β],
      Fintype.card β ≤ logb 2 n ^ B → ∀ h : ℕ, h ≤ (n : ℝ) ^ c →
        ∃ ρ : LinearReader R β (ZMod 3), ρ.toReader.size ≤ (n : ℝ) ^ (E * c) ∧ ρ.toReader.Fits h 2 := by
  obtain ⟨E, pos, readers⟩ := eventually_reader (2 * B)
  refine ⟨(4 * E : ℕ), by positivity, fun c hc => ?_⟩
  obtain ⟨s₀, good⟩ := eventually_atTop.1 (readers.and (show ∀ᶠ s : ℕ in atTop, 2 * (s + 1 : ℝ) ≤ c * 2 ^ s by growth))
  filter_upwards [((tendsto_rpow_atTop hc).comp tendsto_natCast_atTop_atTop).eventually_gt_atTop (fieldSize s₀ : ℝ),
    eventually_ge_atTop 1] with n large one R _ three β _ _ bits h checks
  have one : (1 : ℝ) ≤ n := by exact_mod_cast one
  obtain ⟨s, hs, lower, upper⟩ := exists_fieldSize (x := (n : ℝ) ^ c) large
  have short : logb 2 n ≤ 2 ^ (2 * s) := (mul_le_mul_iff_right₀ hc).1 <|
    calc c * logb 2 n = logb 2 ((n : ℝ) ^ c) := (logb_rpow_eq_mul_logb_of_pos (by linarith)).symm
      _ ≤ logb 2 (2 ^ (2 * (s + 1) * 2 ^ s)) :=
        logb_le_logb_of_le one_lt_two (by positivity) (lower.trans (by exact_mod_cast fieldSize_le s))
      _ = 2 * (s + 1) * 2 ^ s := by rw [logb_two_two_pow]; push_cast; rfl
      _ ≤ c * 2 ^ s * 2 ^ s := mul_le_mul_of_nonneg_right (good s hs).2 (by positivity)
      _ = _ := by ring
  have bits : (Fintype.card β : ℝ) ≤ 2 ^ (2 * B * s) :=
    bits.trans ((pow_le_pow_left₀ (logb_nonneg one_lt_two one) short B).trans_eq (by ring))
  obtain ⟨ρ, size, fits⟩ := (good s hs).1 R three β (by exact_mod_cast bits) h (Nat.cast_le.1 (checks.trans lower))
  refine ⟨ρ, (Nat.cast_le.2 size).trans ?_, fits⟩
  rw [mul_comm _ c, rpow_mul n.cast_nonneg, rpow_natCast, pow_mul, Nat.cast_pow]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) upper E

end LpnToLwe
