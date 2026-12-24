import Forrelation.Pairs
import Forrelation.Projections.Frullani
import Forrelation.Projections.Images
import Shared.LinearAlgebra.Numerical

/-!
# A graded piece has level-two sum O(d³) on average (Lemma 11.4)

Lemma 11.2 bounds each second difference of a graded piece by dimensions `κ` and `τ`, and Proposition 10.5 bounds the total
of these dimensions. A corner has only `O(d)` degrees of columns, so the total is `O(d³)` even at `q = 1` and a little
beyond.
-/

noncomputable section
namespace Forrelation.Projections
open Finset Function Real
open Complexity (Restriction)

variable {K ι κ : Type} [Field K] [Fintype ι] [DecidableEq ι]

/-! ## The effect of a set of variables on a generating function -/

/-- The factors of a generating function in which the variables in `s` are always deleted. -/
def factors (g : ι → ℕ) (α : ι → ℝ) (q : ℝ) (s : Finset ι) (i : ι) : Option Bool → ℝ
  | none => if i ∈ s then 0 else α i
  | some false => if i ∈ s then 1 else 1 / 2 - α i
  | some true => if i ∈ s then 0 else 1 / 2 / q ^ g i - α i

/-- Fix the variables in `s` to their bits of the base point, and take the generating function of `h` in the others. The
*effect* of `s` is the Fourier coefficient of the result in these bits. For a pair it is the second difference `Δᵢⱼ⟨h⟩`. -/
def effect (g : ι → ℕ) (α : ι → ℝ) (q : ℝ) (h : (ι → Bool) → Quantity ι) (s : Finset ι) : ℝ :=
  restrictionSum (factors g α q s) fun ρ => Cube.coeff (h · (subcube ρ)) s

variable {g : ι → ℕ} {i j : ι} {F : Finset ι}

/-- **Lemma 9.10.** The states in which `i` and `j` are free have `αᵢ αⱼ` times the weight of the states of the other
variables. -/
theorem abs_effect_le {α : ι → ℝ} {q : ℝ} (nonneg : ∀ l state, 0 ≤ factors g α q ∅ l state) (ne : i ≠ j)
    {h : (ι → Bool) → Quantity ι} {H : Restriction ι → ℝ} (H_nonneg : ∀ ρ, 0 ≤ H ρ)
    (le : ∀ ρ, ρ i = none → ρ j = none → |Cube.coeff (h · (subcube ρ ∩ half i false ∩ half j false)) {i, j}| ≤ H ρ) :
    |α j * (α i * effect g α q h {i, j})| ≤ restrictionSum (factors g α q ∅) H := by
  have release {l : ι} {s : Finset ι} (new : l ∉ s) (H : Restriction ι → ℝ) :
      α l * restrictionSum (factors g α q (insert l s)) H =
        restrictionSum (factors g α q s) fun ρ => if ρ l = none then H (update ρ l (some false)) else 0 := by
    have moved := restrictionSum_of_free (factors g α q s) l (factors g α q (insert l s) l) H
    rw [show update (factors g α q s) l _ = factors g α q (insert l s) from
      update_eq_iff.2 ⟨rfl, fun k ne => funext fun state => by simp [factors, ne]⟩] at moved
    simpa [factors, new] using moved.symm
  rw [effect, release (notMem_singleton.2 ne), ← insert_empty_eq, release (notMem_empty j)]
  refine abs_restrictionSum_le nonneg fun ρ => ?_
  split_ifs with free_j free_i
  · rw [← subcube_inter_half_of_free free_i, ← subcube_inter_half_of_free free_j, Set.inter_right_comm]
    exact le ρ ((update_of_ne ne ..).symm.trans free_i) free_j
  all_goals simpa using H_nonneg ρ

/-- A sum over ordered pairs counts each pair twice. -/
theorem sum_pairs_le {f : Finset ι → ℝ} {Φ : ι → ι → ℝ} (nonneg : ∀ i j, 0 ≤ Φ i j)
    (le : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → f {i, j} ≤ 2 * Φ i j) : ∑ s ∈ F.powersetCard 2, f s ≤ ∑ i, ∑ j, Φ i j := by
  rw [← Fintype.sum_prod_type', ← Finset.sum_fiberwise univ fun p : ι × ι => ({p.1, p.2} : Finset ι)]
  refine le_trans (sum_le_sum fun s mem => ?_)
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sum_nonneg fun _ _ => nonneg _ _)
  obtain ⟨subset, two⟩ := mem_powersetCard.1 mem
  obtain ⟨i, j, ne, rfl⟩ := card_eq_two.1 two
  obtain ⟨hi, hj⟩ : i ∈ F ∧ j ∈ F := by simpa [insert_subset_iff] using subset
  refine le_trans ?_
    (add_le_sum (i := (i, j)) (j := (j, i)) (fun _ _ => nonneg _ _) (by simp) (by simp [pair_comm]) (by simp [ne]))
  linarith [le i hi j hj ne, pair_comm j i ▸ le j hj i hi ne.symm]

/-! ## The parameters -/

/-- The factor of a free variable, as a function of `a = z - g y`. On the box it is at most 1/2. -/
def alpha (a : ℝ) : ℝ := exp (-(3 / 4)) / 2 * exp a

/-- The factors of the free variables at the parameters `t`. -/
def alphas (g : ι → ℕ) (t : Params) (i : ι) : ℝ := alpha (t 2 - g i * t 1)

variable {d : ℕ} [NeZero d] {t : Params}

theorem Central.le_alphas (central : Central d t) (hg : g i = 1 ∨ g i = 2) : 1 / 6 ≤ alphas g t i := by
  have := radius_le d
  obtain ⟨_, _⟩ := abs_le.1 central.y
  obtain ⟨_, _⟩ := abs_le.1 central.z
  refine le_trans (show 1 / 6 ≤ exp (-(3 / 4)) / 2 * exp (-(5 / 16)) by numerical)
    (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity))
  rcases hg with e | e <;> rw [e] <;> push_cast <;> linarith

variable (d) in
/-- The average of Part II, for the weights `g`. Every variable is unbiased, and the band has width `D = 4 d`. -/
def averaging (hg : ∀ i, g i = 1 ∨ g i = 2) : Averaging ι where
  weight := g
  bias _ := 1 / 2
  rate _ := exp (-(3 / 4)) / 2
  D := 4 * d
  N := Fintype.card ι * 2 + 1
  box := box d
  qMax := exp (2 * radius d)
  weight_pos i := by have := hg i; omega
  q_le t mem := exp_le_exp.2 (by obtain ⟨⟨-, _⟩, ⟨-, _⟩, -⟩ := mem_box.1 mem; linarith)
  factor_nonneg t mem i state := by
    have := radius_le d
    obtain ⟨⟨_, _⟩, ⟨_, _⟩, _, _⟩ := mem_box.1 mem
    rcases state with _ | _ | _ <;>
      simp only [Profile.factor, Profile.α, sub_nonneg, le_div_iff₀ (pow_pos t.q_pos _), div_mul_eq_mul_div, sub_half]
    · positivity
    all_goals
      simp only [Params.q, ← exp_nat_mul, ← exp_add]
      refine div_le_div_of_nonneg_right (exp_le_one_iff.2 ?_) zero_le_two
      rcases hg i with e | e <;> rw [e] <;> push_cast <;> linarith

variable (hg : ∀ i, g i = 1 ∨ g i = 2)

theorem factor_averaging (t : Params) : (averaging d hg).factor t = factors g (alphas g t) t.q ∅ := by
  ext i (_ | _ | _) <;> norm_num [averaging, Profile.factor, Profile.α, factors, alphas, alpha]

/-- The columns of a corner have depths between `D` and `2 D`, and `q ^ (2 D) ≤ e² < 8`. -/
theorem moment_averaging_le (n : ℕ) : (averaging d hg).moment (Icc (4 * d) (8 * d)) n ≤ 40 * d * (8 * d) ^ n := by
  have pos : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  have count : (#(Icc (4 * d) (8 * d)) : ℝ) ≤ 5 * d := by
    have := NeZero.pos d
    exact_mod_cast (by rw [Nat.card_Icc]; omega)
  refine (sum_le_card_nsmul _ _ ((8 * d : ℝ) ^ n * 8) fun k mem => ?_).trans ?_
  · have deep : (k : ℝ) ≤ 8 * d := by exact_mod_cast (mem_Icc.1 mem).2
    have power : exp (2 * radius d) ^ k ≤ 8 := by
      rw [← exp_nat_mul]
      refine (exp_le_exp.2 ?_).trans (show exp 2 ≤ 8 by numerical)
      rw [radius, mul_one_div, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      linarith
    exact mul_le_mul (by gcongr) power (pow_pos (exp_pos _) k).le (by positivity)
  · rw [nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right count (by positivity)).trans_eq (by ring)

/-! ## The bound -/

variable [Fintype κ] [DecidableEq κ] {A : (ι → Bool) → MonomialMatrix ι κ K}

theorem Admissible.banded (hA : Admissible g (4 * d) F A) (b : ι → Bool) {r s : ℕ} (le : r ≤ s) :
    Banded g (r + 4 * d) (Icc (4 * d) (8 * d)) (corner g r s (A b)) := by
  refine ⟨(hA.triangular b).block _ _, fun t' t ne => ?_, fun t' t ne => mem_Icc.2 ?_⟩
  all_goals
    obtain ⟨row : s ≤ degree g t'.1, column : degree g t.1 ≤ r, ne⟩ := block_ne_zero.1 ne
    have := hA.band b t' t ne
    omega

/-- The right side of Lemma 11.2 for the graded piece `β(r, r + m)`. -/
def errors (g : ι → ℕ) (m : ℕ) (A : MonomialMatrix ι κ K) (r : ℕ) (i j : ι) : Quantity ι := fun S =>
  kappa (corner g r (r + m + 1) A) i j S + tau (corner g r (r + m + 1) A) i j S + tau (corner g r (r + m) A) i j S

namespace Admissible
variable (hA : Admissible g (4 * d) F A) (m : ℕ)
include hA

theorem errors_nonneg (b : ι → Bool) (r : ℕ) (S : Set (ι → Bool)) : 0 ≤ errors g m (A b) r i j S :=
  add_nonneg (add_nonneg ((hA.triangular b).block _ _).kappa_nonneg tau_nonneg) tau_nonneg

/-- Lemma 11.2, summed over the states and the degrees. -/
theorem abs_effect_le (central : Central d t) (hi : i ∈ F) (hj : j ∈ F) (ne : i ≠ j) :
    |effect g (alphas g t) t.q (fun b => pieceSeries g m t.q (A b)) {i, j}| ≤
      36 * (unif (ι → Bool)).ex fun b => (averaging d hg).series (errors g m (A b) · i j) t := by
  have q_pos := t.q_pos
  have mean_nonneg (r : ℕ) (ρ : Restriction ι) :=
    (unif (ι → Bool)).ex_nonneg _ fun b => hA.errors_nonneg (i := i) (j := j) m b r (subcube ρ)
  have weighted := Projections.abs_effect_le
    (factor_averaging (d := d) hg t ▸ (averaging d hg).factor_nonneg t central.mem) ne
    (h := fun b => pieceSeries g m t.q (A b))
    (H := fun ρ => ∑ r ∈ range (Fintype.card ι * 2 + 1),
      t.q ^ (r + 4 * d) * (unif _).ex fun b => errors g m (A b) r i j (subcube ρ))
    (fun ρ => sum_nonneg fun r _ => mul_nonneg (by positivity) (mean_nonneg r ρ)) fun ρ free_i free_j => by
      simp only [pieceSeries, Cube.coeff_sum, Cube.coeff_const_mul]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => ?_)
      rw [abs_mul, abs_of_pos (by positivity)]
      exact mul_le_mul (pow_le_pow_right₀ central.one_le_q (Nat.le_add_right _ _))
        (hA.abs_coeff_piece_le (averaging d hg).weight_pos hi hj ne free_i free_j r (r + m)) (abs_nonneg _) (by positivity)
  have large (l : ι) := (central.le_alphas (hg l)).trans (le_abs_self _)
  rw [abs_mul, abs_mul] at weighted
  rw [← inv_mul_le_iff₀ (by norm_num), show (36 : ℝ)⁻¹ = 1 / 6 * (1 / 6) by norm_num, mul_assoc]
  refine le_trans (by gcongr <;> exact large _) (weighted.trans_eq ?_)
  simp only [restrictionSum_sum, restrictionSum_const_mul]
  simp only [Averaging.series, Profile.gen, factor_averaging, restrictionSum, Law.ex_sum, Law.ex_const_mul]
  rfl

variable [Infinite K]

/-- Proposition 10.5 for the corners. -/
theorem total_errors_le (b : ι → Bool) : (averaging d hg).total (errors g m (A b)) ≤ Fintype.card κ * (32000 * d ^ 3) := by
  have banded (m r : ℕ) (_ : r < (averaging d hg).N) := hA.banded b (Nat.le_add_right r m)
  have kappas := (averaging d hg).total_kappa_le (banded (m + 1))
  have sigmas := (averaging d hg).total_sigma_le (banded (m + 1))
  have taus := (averaging d hg).total_tau_le (banded (m + 1))
  have taus' := (averaging d hg).total_tau_le (banded m)
  have scale (a : ℝ) : a / radius d ^ 2 = a * (8 * d) ^ 2 := by rw [radius, one_div, inv_pow, div_inv_eq_mul]
  rw [show (averaging d hg).box.radius 0 = radius d from rfl, scale] at sigmas
  rw [show (averaging d hg).box.radius 1 = radius d from rfl, scale] at taus taus'
  rw [show (averaging d hg).box.radius 2 = 1 / 2 from rfl, one_div, inv_pow, div_inv_eq_mul] at kappas
  calc _ = (averaging d hg).total (fun r => kappa (corner g r (r + (m + 1)) (A b))) +
        (averaging d hg).total (fun r => tau (corner g r (r + (m + 1)) (A b))) +
        (averaging d hg).total (fun r => tau (corner g r (r + m) (A b))) := by
        simp only [Averaging.total, ← Averaging.mean_add, ← sum_add_distrib]
        rfl
    _ ≤ Fintype.card κ * (4 * (averaging d hg).moment (Icc (4 * d) (8 * d)) 2 +
        (8 * (8 * d) ^ 2 + 8 * 1) * (averaging d hg).moment (Icc (4 * d) (8 * d)) 0) := by linarith
    _ ≤ Fintype.card κ * (4 * (40 * d * (8 * d) ^ 2) + (8 * (8 * d) ^ 2 + 32 * d ^ 2) * (40 * d * (8 * d) ^ 0)) := by
        have : 0 ≤ (averaging d hg).moment (Icc (4 * d) (8 * d)) 0 :=
          sum_nonneg fun k _ => mul_nonneg (by positivity) (pow_pos (exp_pos _) k).le
        gcongr _ * (4 * ?_ + (_ + ?_ * ?_) * ?_)
        exacts [moment_averaging_le hg 2, by norm_num, one_le_pow₀ (Nat.one_le_cast.2 (NeZero.pos d)),
          moment_averaging_le hg 0]
    _ = _ := by ring

end Admissible

variable (d) in
/-- The effects `e` of the pairs in `F` have absolute values that add up to at most `B`, on average over the parameters. -/
abbrev LevelTwoLE (F : Finset ι) (e : Params → Finset ι → ℝ) (B : ℝ) : Prop :=
  AverageLE d (fun t => ∑ s ∈ F.powersetCard 2, |e t s|) B

theorem LevelTwoLE.sub {e e' : Params → Finset ι → ℝ} {B : ℝ} (h : LevelTwoLE d F e B) (h' : LevelTwoLE d F e' B) :
    LevelTwoLE d F (fun t s => e t s - e' t s) (2 * B) :=
  (AverageLE.add h h').mono (fun _ _ => (sum_le_sum fun _ _ => abs_sub _ _).trans_eq sum_add_distrib) (two_mul B).ge

theorem LevelTwoLE.sum {n : ℕ} {e : ℕ → Params → Finset ι → ℝ} {B : ℝ} (h : ∀ k, LevelTwoLE d F (e k) B) :
    LevelTwoLE d F (fun t s => ∑ k ∈ range n, e k t s) (n * B) :=
  (AverageLE.sum (range n) fun k _ => h k).mono (fun _ _ => (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _).trans_eq sum_comm)
    (by rw [card_range])

/-- The bound for one graded piece. It is the total `32000 d³` of the errors, times `1 / α² ≤ 36`, and halved for
unordered pairs. -/
def Ξ₀ (d : ℕ) : ℝ := 576000 * d ^ 3

include hg in
/-- **Lemma 11.4.** -/
theorem Admissible.levelTwoLE [Infinite K] (hA : Admissible g (4 * d) F A) (m : ℕ) :
    LevelTwoLE d F (fun t => effect g (alphas g t) t.q fun b => pieceSeries g m t.q (A b)) (Fintype.card κ * Ξ₀ d) := by
  have nonneg {t : Params} (mem : t ∈ box d) {h : ℕ → Quantity ι} (le : ∀ r S, 0 ≤ h r S) :
      0 ≤ (averaging d hg).series h t :=
    sum_nonneg fun r _ => Profile.gen_nonneg _ ((averaging d hg).factor_nonneg t mem) (le r)
  have total (b : ι → Bool) := AverageLE.of_mean ((averaging d hg).continuous_series _)
    (fun t mem => nonneg mem fun r S => sum_nonneg fun i _ => sum_nonneg fun j _ => hA.errors_nonneg m b r S)
    (hA.total_errors_le hg m b)
  refine ((AverageLE.ex total).const_mul (c := 18) (by norm_num)).mono (fun t central => ?_) (le_of_eq (by rw [Ξ₀]; ring))
  refine (sum_pairs_le (Φ := fun i j => 18 * (unif _).ex fun b => (averaging d hg).series (errors g m (A b) · i j) t)
    (fun i j => mul_nonneg (by norm_num) (Law.ex_nonneg _ _ fun b => nonneg central.mem (hA.errors_nonneg m b)))
    fun i hi j hj ne => (hA.abs_effect_le hg m central hi hj ne).trans_eq (by ring)).trans_eq ?_
  simp only [← mul_sum, ← Law.ex_sum, Averaging.series, Profile.gen_sum, sum_comm (s := range _)]

end Forrelation.Projections
