import Bridges.ThreeXors.Circuits
import NashFromLpn.Assumptions.Companions
import NashFromLpn.Definitions
import Shared.Cryptography.Noise.LPN

/-!
# LPN, in the form in which the companion papers assume it

They use the dimension `n = 2 ^ (q ζ)` and the noise rate `2 ^ (-ζ)`. For `q ≥ 1 / δ` this rate is at least `n ^ (-δ)`, so their
assumption follows from ours by adding noise.
-/

noncomputable section
namespace NashFromLpn
open Complexity Cryptography Bridges

variable {D Q a b L : ℕ}

/-! ## At one length -/

/-- Three XORs draws a noise bit by rolling a die with `b` sides, of which `a` are marked. -/
def die (a : ℕ) (side : Fin b) : F2 := if side.val < a then 1 else 0

theorem law_die [NeZero b] (le : a ≤ b) : law (die (b := b) a) = bernoulliBit (a / b) := by
  have marked (side : Fin b) : die a side = 1 ↔ side.val < a := by simp [die]
  rw [law, Law.map_eq_bernoulliBit, Law.pr_congr _ marked, pr_unif, Fin.card_filter_val_lt, min_eq_right le, Fintype.card_fin]

theorem law_dice [NeZero b] (le : a ≤ b) :
    (law fun (sides : Fin Q → Fin b) i => die a (sides i)) = bernoulliBits (Fin Q) (a / b) := by
  rw [law_pi_eq_pi fun _ : Fin Q => die (b := b) a, law_die le, bernoulliBits]

theorem threeXors_sum_eq (g : Str D) : ThreeXors.sum D g = ∑ i, g i := by
  induction D with
  | zero => rfl
  | succ D ih => exact (Fin.foldl_succ_last ..).trans ((congrArg (· + g (.last D)) (ih _)).trans (Fin.sum_univ_castSucc g).symm)

/-- The shared library and Three XORs define the same problem. -/
theorem hard_of_decisionHard [NeZero b] (le : a ≤ b) (h : (lpn D Q (a / b)).DecisionHard (2 ^ L) (1 / (2 ^ L : ℕ))) :
    StandardLpn.Hard D Q a b L := by
  have matrices := (describes_bits D).tuples_unif Q
  refine (indistinguishable_iff (matrices.pairs ((describes_bits D).pairs ((describes_finRange b).tuples_unif Q)))
    (matrices.pairs (describes_bits Q)) _ _).2 ?_
  have rewired := Indist.map_proj (f := fun p => Sum.elim (fun i : Fin Q × Fin D => p.1 i.1 i.2) p.2) h <| .pi fun
    | .inl i => (IsProj.apply i.2).comp ((IsProj.apply (δ := fun _ => Str D) i.1).comp IsProj.id.fst)
    | .inr i => (IsProj.apply i).comp IsProj.id.snd
  rw [lpn, ← law_dice le] at rewired
  rw [show ThreeXors.sum D = fun g : Str D => ∑ i, g i from funext threeXors_sum_eq]
  exact rewired

/-! ## At all large lengths -/

theorem rate_le {q ζ : ℕ} {δ : ℝ} (enough : 1 ≤ q * δ) : ((2 ^ (q * ζ) : ℕ) : ℝ) ^ (-δ) ≤ 1 / (2 ^ ζ : ℕ) := by
  push_cast
  rw [one_div, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_neg zero_le_two, Nat.cast_mul]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [mul_le_mul_of_nonneg_left enough (Nat.cast_nonneg ζ)])

/-- Definition 10.1 gives the assumption of the companion papers. -/
theorem LpnIsHard.lowNoiseLpn {hardness : Hardness} {δ : ℝ} (hard : LpnIsHard hardness.level δ) (pos : 0 < δ) :
    hardness.LowNoiseLpn := by
  obtain ⟨q, hq, enough⟩ : ∃ q : ℕ, 0 < q ∧ 1 ≤ q * δ :=
    ⟨⌈1 / δ⌉₊, Nat.ceil_pos.2 (by positivity), (div_le_iff₀ pos).1 (Nat.le_ceil _)⟩
  refine ⟨q, hq, fun C => (Hardness.holds_of_level (hard C) (by monotonic)).reduce (C + q + 3) 1 fun ζ large L _ hard => ?_⟩
  have longer : ζ ≤ q * ζ := Nat.le_mul_of_pos_left ζ hq
  have fewer : 2 ^ (C * ζ) ≤ (2 ^ (q * ζ)) ^ C :=
    (pow_mul' ..).trans_le (Nat.pow_le_pow_left (Nat.pow_le_pow_right two_pos longer) C)
  have half : (1 / (2 ^ ζ : ℕ) : ℝ) ≤ 1 / 2 := by exact_mod_cast one_div_natCast_le two_pos (Nat.pow_le_pow_right two_pos large)
  have size : 2 ^ L + 2 * 2 ^ (C * ζ) * (2 ^ (q * ζ) + 1) ≤ 2 ^ (L + (C * ζ + q * ζ) + 3) := by
    have := Nat.pow_le_pow_right two_pos (Nat.le_add_right L (C * ζ + q * ζ))
    have := Nat.pow_le_pow_right two_pos (Nat.le_add_left (C * ζ + q * ζ) L)
    have := Nat.pow_le_pow_right two_pos (Nat.le_add_right (C * ζ) (q * ζ))
    rw [mul_assoc, mul_add_one, ← pow_add, pow_add 2 _ 3]
    omega
  have noisier := lpn_decision_mono (hard _ longer (L + (C * ζ + q * ζ) + 3) (by grind)) le_rfl fewer (rate_le enough) half size
  refine hard_of_decisionHard ζ.two_pow_pos ?_
  rw [Nat.cast_one]
  exact noisier.mono le_rfl (one_div_natCast_le L.two_pow_pos (Nat.pow_le_pow_right two_pos (by omega)))

end NashFromLpn
