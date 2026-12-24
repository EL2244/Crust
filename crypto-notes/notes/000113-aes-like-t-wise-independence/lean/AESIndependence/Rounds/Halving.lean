import AESIndependence.Rounds.Keyed
import AESIndependence.Angles.TwoProjections

/-!
# No bias survives four keys

Three consecutive keys do the work of a group `B`, the even permutations of each column, up to a factor `Λ`. The three
keys that start one round earlier do the work of a conjugate of `B`, which belongs to another division into columns. If
the cosine `ν` between the two groups is below one, then no bias is almost fixed by both, and so it shrinks at a fixed
rate.

This is Proposition 9.4. Its part (a) is used here as a recurrence, which gives a somewhat better rate than cutting the
cipher into pieces of three rounds.
-/

noncomputable section
namespace AESIndependence
open Equiv Real
open Subgroup (normalizer)

variable {V : Type} [AddCommGroup V] [Fintype V] [DecidableEq V] {R : Perm V} {t : ℕ} {B : Subgroup (Perm V)}
  {Λ ν c : ℝ} {f : TupleSpace V t}

/-- After two rounds to get started, the round `R` halves the bias of `t` states once in every `c` rounds. -/
def HalvesEvery (R : Perm V) (t : ℕ) (c : ℝ) : Prop :=
  ∀ (r : ℕ) (halvings : ℝ), 0 ≤ halvings → 2 + c * halvings ≤ r →
    Mixes (.replicate r R) t (alternatingGroup V) (2 ^ (-halvings))

theorem HalvesEvery.mono {c' : ℝ} (h : HalvesEvery R t c) (le : c ≤ c') : HalvesEvery R t c' :=
  fun r n hn hr => h r n hn (by linarith [mul_le_mul_of_nonneg_right le hn])

/-- **Definition 9.2.** The two numbers that govern the round `R`. -/
structure TwoDivisions (R : Perm V) (t : ℕ) (B : Subgroup (Perm V)) (Λ ν : ℝ) : Prop where
  three_keys : Mixes [R, R] t B Λ
  angle : CosLE (alternatingGroup V) B (after R⁻¹ B) ν
  sq_le_one : Λ ^ 2 ≤ 1
  keys_before : translations V ≤ normalizer B
  keys_after : translations V ≤ normalizer (after R⁻¹ B)

private theorem sq_norm_add_le {E : Type} [NormedAddCommGroup E] {u v : E} {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : ‖u‖ ^ 2 ≤ a * x) (hv : ‖v‖ ^ 2 ≤ b * y) : ‖u + v‖ ^ 2 ≤ (a + b) * (x + y) := by
  have cross : 2 * ‖u‖ * ‖v‖ ≤ a * y + b * x := le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
    (by linarith [mul_le_mul hu hv (sq_nonneg _) (mul_nonneg ha hx), sq_nonneg (a * y - b * x)])
  linarith [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2]

local notation "ρ" => tuples V t
local notation "Alt" => alternatingGroup V

omit [DecidableEq V] in
private theorem keyed_add (i j : ℕ) (f : TupleSpace V t) :
    (ρ).keyed (.replicate (i + j) R) f = (ρ).keyed (.replicate j R) ((ρ).keyed (.replicate i R) f) := by
  rw [← OrthRep.keyed_append, List.replicate_append_replicate]

omit [DecidableEq V] in
private theorem sq_norm_keyed_le (gs : List (Perm V)) (f : TupleSpace V t) : ‖(ρ).keyed gs f‖ ^ 2 ≤ ‖f‖ ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _) (OrthRep.norm_keyed_le _ gs f) 2

private theorem still_bias (hf : (ρ).avg Alt f = 0) (gs : List (Perm V)) : (ρ).avg Alt ((ρ).keyed gs f) = 0 := by
  rw [OrthRep.avg_alternating_keyed, hf, map_zero]

namespace TwoDivisions

variable (h : TwoDivisions R t B Λ ν)
include h

/-- One round carries the first division to the second. -/
theorem avg_round (f : TupleSpace V t) : (ρ).avg (after R⁻¹ B) ((ρ).keyed [R] f) = (ρ).keyed [R] ((ρ).avg B f) := by
  rw [OrthRep.keyed_single, OrthRep.keyed_single, OrthRep.avg_comm _ h.keys_after,
    OrthRep.avg_conj _ (X := B) (by simp [mem_after, mul_assoc]), OrthRep.avg_comm _ h.keys_before]

/-- Three rounds shrink a bias that `B` fixes, since after one round it is almost orthogonal to all that `B` fixes. -/
theorem three_rounds_of_fixed (hf : (ρ).avg Alt f = 0) :
    ‖(ρ).keyed [R, R] ((ρ).keyed [R] ((ρ).avg B f))‖ ^ 2 ≤ (Λ ^ 2 + ν ^ 2) * ‖(ρ).avg B f‖ ^ 2 := by
  have shorter := sq_norm_keyed_le [R] ((ρ).avg B f)
  rw [← h.avg_round] at shorter ⊢
  have far := pow_le_pow_left₀ (norm_nonneg _) (h.angle.symm.norm_avg_le ρ ((ρ).fixed_avg _ ((ρ).keyed [R] f))
    (((ρ).avg_avg_of_ge h.angle.right_le _).trans (still_bias hf _))) 2
  generalize (ρ).avg (after R⁻¹ B) ((ρ).keyed [R] f) = g at *
  linarith [h.three_keys g, mul_nonneg (sq_nonneg Λ) (sq_nonneg ‖(ρ).avg B g‖),
    mul_le_mul_of_nonneg_left shorter (add_nonneg (sq_nonneg Λ) (sq_nonneg ν)), mul_pow ν ‖g‖ 2]

/-- The part of a bias that `B` averages away shrinks in two rounds, and the part that `B` fixes in three. -/
theorem recurrence {r : ℕ} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (shorter : ∀ f, (ρ).avg Alt f = 0 → ‖(ρ).keyed (.replicate r R) f‖ ^ 2 ≤ x * ‖f‖ ^ 2)
    (longer : ∀ f, (ρ).avg Alt f = 0 → ‖(ρ).keyed (.replicate (r + 1) R) f‖ ^ 2 ≤ y * ‖f‖ ^ 2)
    (hf : (ρ).avg Alt f = 0) :
    ‖(ρ).keyed (.replicate (r + 3) R) f‖ ^ 2 ≤ (x * (Λ ^ 2 + ν ^ 2) + y * Λ ^ 2) * ‖f‖ ^ 2 := by
  have hB := ((ρ).avg_avg_of_ge h.angle.left_le f).trans hf
  have fixed : ‖(ρ).keyed (.replicate (r + 3) R) ((ρ).avg B f)‖ ^ 2 ≤ x * (Λ ^ 2 + ν ^ 2) * ‖(ρ).avg B f‖ ^ 2 := by
    rw [show r + 3 = 1 + 2 + r by omega, keyed_add, keyed_add 1 2, mul_assoc]
    exact (shorter _ (still_bias (still_bias hB _) _)).trans (mul_le_mul_of_nonneg_left (h.three_rounds_of_fixed hf) hx)
  have rest : ‖(ρ).keyed (.replicate (r + 3) R) (f - (ρ).avg B f)‖ ^ 2 ≤ y * Λ ^ 2 * ‖f - (ρ).avg B f‖ ^ 2 := by
    rw [show r + 3 = 2 + (r + 1) by omega, keyed_add 2, mul_assoc]
    exact (longer _ (still_bias (by rw [map_sub, hB, hf, sub_self]) _)).trans
      (mul_le_mul_of_nonneg_left (h.three_keys.damps.sq_norm_le (OrthRep.avg_sub_avg _ B f)) hy)
  have := sq_norm_add_le (by positivity) (by positivity) (sq_nonneg _) (sq_nonneg _) fixed rest
  rwa [← map_add, add_sub_cancel, ((ρ).isProjection B).sq_norm_sub, add_sub_cancel] at this

/-- **Proposition 9.4(a).** -/
theorem three_rounds (hc : ν ^ 2 + 2 * Λ ^ 2 ≤ c ^ 2) : Mixes [R, R, R] t Alt c :=
  .of_kernel_alternating fun f hf =>
    (h.recurrence (r := 0) zero_le_one zero_le_one (fun f _ => (sq_norm_keyed_le _ f).trans (one_mul _).ge)
      (fun f _ => (sq_norm_keyed_le _ f).trans (one_mul _).ge) hf).trans
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))

/-- The rate for small `Λ`: each round multiplies the squared length of the bias by the root `z` of the recurrence. -/
theorem halvesEvery_of_root {z : ℝ} (pos : 0 < z) (le_one : z ≤ 1) (root : Λ ^ 2 + ν ^ 2 + z * Λ ^ 2 ≤ z ^ 3)
    (hc : z ^ c ≤ 1 / 4) : HalvesEvery R t c := by
  have decay (r : ℕ) : ∀ f, (ρ).avg Alt f = 0 → ‖(ρ).keyed (.replicate r R) f‖ ^ 2 ≤ z ^ r / z ^ 2 * ‖f‖ ^ 2 := by
    induction r using Nat.strongRecOn with | _ r ih =>
    intro f hf
    obtain small | ⟨r, rfl⟩ : r ≤ 2 ∨ ∃ r', r = r' + 3 := (le_or_gt r 2).imp_right fun _ => ⟨r - 3, by omega⟩
    · exact (sq_norm_keyed_le _ f).trans (le_mul_of_one_le_left (sq_nonneg _)
        ((one_le_div (by positivity)).2 (pow_le_pow_of_le_one pos.le le_one small)))
    · refine (h.recurrence (by positivity) (by positivity) (ih r (by omega)) (ih (r + 1) (by omega)) hf).trans
        (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      linear_combination mul_le_mul_of_nonneg_left root (show 0 ≤ z ^ r / z ^ 2 by positivity)
  refine fun r n hn hr => .of_kernel_alternating fun f hf =>
    (decay r f hf).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  calc z ^ r / z ^ 2 = z ^ ((r : ℝ) - 2) := by rw [rpow_sub pos, rpow_natCast, rpow_two]
    _ ≤ (z ^ c) ^ n := by rw [← rpow_mul pos.le]; exact rpow_le_rpow_of_exponent_ge pos le_one (by linarith)
    _ ≤ (2⁻¹ * 2⁻¹) ^ n := rpow_le_rpow (rpow_nonneg pos.le _) (by linarith) hn
    _ = _ := by rw [mul_rpow (by norm_num) (by norm_num), inv_rpow zero_le_two, rpow_neg zero_le_two, sq]

/-- The losses to the first three and to the last three of four keys add up to a fixed part of the bias. -/
theorem four_keys (hf : (ρ).avg Alt f = 0) : (1 - ν) * (1 - Λ ^ 2) * ‖(ρ).keyed [R] f‖ ^ 2 ≤
    (‖f‖ ^ 2 - ‖(ρ).keyed [R, R] f‖ ^ 2) + (‖(ρ).keyed [R] f‖ ^ 2 - ‖(ρ).keyed [R, R] ((ρ).keyed [R] f)‖ ^ 2) := by
  have moved := sq_norm_keyed_le [R] (f - (ρ).avg B f)
  rw [map_sub, ← h.avg_round] at moved
  have apart := (h.angle.almost_fixed ρ ((ρ).keyed [R] f)).trans (add_le_add le_rfl moved)
  rw [still_bias hf, sub_zero, ((ρ).isProjection B).sq_norm_sub, ((ρ).isProjection B).sq_norm_sub] at apart
  linarith [mul_le_mul_of_nonneg_left apart (sub_nonneg.2 h.sq_le_one), h.three_keys f, h.three_keys ((ρ).keyed [R] f)]

/-- **Proposition 9.4(b).** -/
theorem decay {κ : ℝ} (pos : 0 ≤ κ) (hκ : κ ≤ (1 - ν) * (1 - Λ ^ 2)) (hf : (ρ).avg Alt f = 0) {n r : ℕ}
    (hr : 2 * n + 1 ≤ r) : (1 + κ / 2) ^ n * ‖(ρ).keyed (.replicate r R) f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  obtain ⟨φ, hφ⟩ : ∃ φ : ℕ → ℝ, ∀ j, φ j = ‖(ρ).keyed (.replicate j R) f‖ ^ 2 := ⟨_, fun _ => rfl⟩
  have anti : Antitone φ := antitone_nat_of_succ_le fun j => by rw [hφ, hφ, keyed_add]; exact sq_norm_keyed_le _ _
  have step (j : ℕ) : (1 + κ / 2) * (φ (j + 2) + φ (j + 1 + 2)) ≤ φ j + φ (j + 1) := by
    have loss : κ * φ (j + 1) ≤ (φ j - φ (j + 2)) + (φ (j + 1) - φ (j + 1 + 2)) := by
      rw [hφ, hφ, hφ, hφ, keyed_add (j + 1) 2, keyed_add j 2, keyed_add j 1]
      exact (mul_le_mul_of_nonneg_right hκ (sq_nonneg _)).trans (h.four_keys (still_bias hf _))
    linarith [mul_le_mul_of_nonneg_left (anti (show j + 1 ≤ j + 2 by omega)) pos,
      mul_le_mul_of_nonneg_left (anti (show j + 1 ≤ j + 1 + 2 by omega)) pos]
  have pairs (n : ℕ) : (1 + κ / 2) ^ n * (φ (2 * n) + φ (2 * n + 1)) ≤ φ 0 + φ 1 := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_assoc]; exact (mul_le_mul_of_nonneg_left (step (2 * n)) (by positivity)).trans ih
  have last := mul_le_mul_of_nonneg_left (add_le_add (anti (show 2 * n ≤ r by omega)) (anti hr))
    (show 0 ≤ (1 + κ / 2) ^ n by positivity)
  rw [← hφ]
  linarith [pairs n, anti (Nat.zero_le 1), (hφ 0).trans_le (sq_norm_keyed_le _ f)]

/-- **Proposition 9.4(d).** The rate for `Λ` close to one: a halving takes at most `8 ln 2 / κ + 2 ln 2` rounds. -/
theorem halvesEvery {κ : ℝ} (pos : 0 < κ) (hκ : κ ≤ (1 - ν) * (1 - Λ ^ 2)) (hc : 0.6932 * (8 + 2 * κ) ≤ c * κ) :
    HalvesEvery R t c := by
  have log_two : log 2 ≤ 0.6932 := by linarith [log_two_lt_d9]
  have hc0 : 0 ≤ c := le_of_mul_le_mul_right (by linarith) pos
  have rate : 4 * log 2 ≤ c * log (1 + κ / 2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_log_one_add_of_nonneg (by positivity)) hc0)
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right log_two pos.le]
  refine fun r n hn hr => .of_kernel_alternating fun f hf => ?_
  have two : 2 ≤ r := by exact_mod_cast (show (2 : ℝ) ≤ r by linarith [mul_nonneg hc0 hn])
  obtain ⟨j, lower, upper⟩ : ∃ j, 2 * j + 1 ≤ r ∧ r ≤ 2 * j + 2 := ⟨(r - 1) / 2, by omega⟩
  have enough : c * n ≤ 2 * j := by linarith [show (r : ℝ) ≤ 2 * j + 2 from mod_cast upper]
  have growth : (2 ^ n) ^ 2 ≤ (1 + κ / 2) ^ j := by
    rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_pow, log_rpow two_pos, Nat.cast_ofNat]
    linarith [mul_le_mul_of_nonneg_right rate hn,
      mul_le_mul_of_nonneg_right enough (log_nonneg (show 1 ≤ 1 + κ / 2 by linarith))]
  rw [rpow_neg zero_le_two, inv_pow, inv_mul_eq_div, le_div_iff₀' (by positivity)]
  exact (mul_le_mul_of_nonneg_right growth (sq_nonneg _)).trans (h.decay pos.le hκ hf lower)

end TwoDivisions
end AESIndependence
