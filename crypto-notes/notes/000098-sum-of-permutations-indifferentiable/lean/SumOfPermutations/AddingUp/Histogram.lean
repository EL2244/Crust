import SumOfPermutations.AddingUp.Process
import SumOfPermutations.Closeness
import Shared.Probability.Matrix.Azuma
import Shared.LinearAlgebra.Numerical

/-!
# The expected histogram stays flat (Lemma 11.1)

This is the proof of the matrix Azuma inequality, with the potential `2 tr (cosh (l A_D) - 1)`. It is nonnegative and
vanishes at an unused key, so its sum over the keys bounds the worst key at no cost. That is why the ideal cipher needs no
factor `√2`.
-/

noncomputable section
namespace SumOfPermutations
open Finset
open Real (exp log cosh)
variable {Γ : Graph} {K : Type} {P : Params Γ} {j : ℕ}

namespace Timed

/-- `2 tr (cosh (l A_D) - 1)`. -/
def unevenness (l : ℝ) (s : Timed Γ) : ℝ := ∑ v, 2 * (cosh (l * (Γ.isHermitian_matrix s.view.D).eigenvalues v) - 1)

theorem unevenness_eq (l : ℝ) (s : Timed Γ) : s.unevenness l =
    (cfc (fun x => exp (l * x)) (Γ.matrix s.view.D)).trace + (cfc (fun x => exp (-l * x)) (Γ.matrix s.view.D)).trace - 4 * Γ.L := by
  have term (x : ℝ) : 2 * (cosh x - 1) = exp x + exp (-x) - 2 := by rw [Real.cosh_eq]; ring
  simp only [unevenness, term, (Γ.isHermitian_matrix s.view.D).trace_cfc, RCLike.ofReal_real_eq_id, id, neg_mul, sum_sub_distrib,
    sum_add_distrib, Γ.sum_V fun _ => 2, Fintype.expect_const]
  ring

private theorem term_nonneg (x : ℝ) : 0 ≤ 2 * (cosh x - 1) := by linarith [Real.one_le_cosh x]

theorem unevenness_nonneg (l : ℝ) (s : Timed Γ) : 0 ≤ s.unevenness l := sum_nonneg fun _ _ => term_nonneg _

theorem unevenness_empty (P : Params Γ) (l : ℝ) : (empty : Timed Γ).unevenness l = 0 := by
  simp [unevenness, (Γ.isHermitian_matrix empty.view.D).eigenvalues_eq_zero_iff.2 (View.matrix_D_empty P)]

theorem exp_Λ_le (l : ℝ) (hl : 0 ≤ l) (s : Timed Γ) : exp (l * s.view.Λ) ≤ s.unevenness l + 2 := by
  have symmetric := Γ.isHermitian_matrix s.view.D
  obtain ⟨v, top⟩ := symmetric.exists_abs_eigenvalues_eq_opNorm
  have term : _ ≤ s.unevenness l := single_le_sum (fun u _ => term_nonneg (l * symmetric.eigenvalues u)) (mem_univ v)
  have larger := Real.exp_abs_le (l * symmetric.eigenvalues v)
  rw [abs_mul, abs_of_nonneg hl, top] at larger
  exact larger.trans (by linarith [Real.cosh_eq (l * symmetric.eigenvalues v)])

theorem Reached.ex_unevenness_le {s : Timed Γ} (hs : s.Reached j) (hj : j + 1 < P.q) (c : Query Γ) (l : ℝ) :
    (s.next c).ex (unevenness l) + 4 * Γ.L ≤ exp ((1.1 / Γ.L) ^ 2 * l ^ 2 / 2) * (s.unevenness l + 4 * Γ.L) := by
  have trace (l : ℝ) := Law.ex_sum_exp_add_le (μ := s.view.posterior) (Γ.isHermitian_matrix s.view.D)
    (fun π => (Γ.isHermitian_matrix (s.view.after π c).D).sub (Γ.isHermitian_matrix s.view.D))
    (fun u v => by simp only [Matrix.sub_apply, Law.ex_sub, Law.ex_const, hs.valid.ex_matrix_D_after, sub_self])
    (fun π hπ => hs.valid.opNorm_step_le (P := P) (by have := hs.size_le; omega) (hs.valid.mem_support.1 hπ) c) l
  have plus := trace l
  have minus := trace (-l)
  simp only [add_sub_cancel, neg_sq] at plus minus
  simp only [Timed.next, Law.ex_bind, Law.ex_map, unevenness_eq, after, Law.ex_sub, Law.ex_add, Law.ex_const]
  linarith

end Timed

variable [Fintype K] [Nonempty K]

namespace Position
variable (C : Position Γ K)

/-- The largest `Λ` of any key. -/
def Λ : ℝ := univ.sup' univ_nonempty fun k => (C.state k).view.Λ

theorem le_Λ (k : K) : (C.state k).view.Λ ≤ C.Λ := le_sup' (fun k => (C.state k).view.Λ) (mem_univ k)

theorem Λ_nonneg : 0 ≤ C.Λ := (Matrix.opNorm_nonneg _).trans (C.le_Λ (Classical.arbitrary K))

/-- The bound of Proposition 11.3 on the distance between the weights, for all keys at once. -/
def ε (P : Params Γ) : ℝ := 1.4 * √P.σ * C.Λ + 1.3 * P.δ

theorem ε_nonneg (P : Params Γ) : 0 ≤ C.ε P := by
  have := C.Λ_nonneg
  have := P.δ_pos
  rw [ε]
  positivity

theorem le_ε {k : K} (hs : (C.state k).Early P) (good : (C.state k).Good P) : (C.state k).view.ε ≤ C.ε P :=
  (hs.view.ε_le good.1).trans (add_le_add (mul_le_mul_of_nonneg_left (C.le_Λ k) (by positivity)) le_rfl)

end Position

/-- `ε̄`, the typical distance between the real and the simulated weights. -/
def Params.ε (P : Params Γ) : ℝ := 2 * (P.σ * √(Γ.n / Γ.L)) + 1.3 * P.δ

namespace Distinguisher
variable [DecidableEq K] (D : Distinguisher Γ K)

theorem ex_exp_Λ_le (hj : j < P.q) {l : ℝ} (hl : 0 ≤ l) :
    ((D.stage j).ex fun C => exp (l * C.Λ)) ≤ exp (P.q * (1.1 / Γ.L) ^ 2 * l ^ 2 / 2) * (4 * Γ.L) := by
  have large := Γ.L_ge P.n_ge
  have grow := D.ex_total_le_pow hj.le (by linarith) (Real.one_le_exp (by positivity)) (Timed.unevenness_nonneg l)
    (Timed.unevenness_empty P l) fun i hi s hs c => hs.ex_unevenness_le (P := P) (by omega) c l
  refine le_trans ?_ (grow.trans (mul_le_mul_of_nonneg_right ?_ (by linarith)))
  · rw [← (D.stage j).ex_const (4 * Γ.L), ← Law.ex_add]
    refine Law.ex_mono _ fun C => ?_
    obtain ⟨k, -, worst⟩ := exists_mem_eq_sup' univ_nonempty fun k => (C.state k).view.Λ
    rw [Position.Λ, worst]
    linarith [(C.state k).exp_Λ_le l hl, C.le_total (Timed.unevenness_nonneg l) k]
  · rw [← Real.exp_nat_mul, mul_assoc, mul_div_assoc (P.q : ℝ)]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hj.le) (by positivity))

/-- **Lemma 11.1,** for the worst key. -/
theorem rms_Λ_le (hj : j < P.q) : rms (D.stage j) (·.Λ) ≤ 1.4 * √P.σ * √(Γ.n / Γ.L) := by
  have hL := Γ.L_pos
  have hσ := P.σ_pos
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = P.q * (1.1 / Γ.L) ^ 2 := ⟨_, rfl⟩
  have value : v = 1.21 * (P.σ / Γ.L) := by rw [hv, Params.σ]; ring
  have pos : 0 < v := by rw [value]; positivity
  have tail {t : ℝ} (ht : 0 ≤ t) : (D.stage j).pr (t ≤ ·.Λ) ≤ 4 * Γ.L * exp (-(t ^ 2 / (2 * v))) := by
    have moment := D.ex_exp_Λ_le hj (div_nonneg ht pos.le)
    rw [← Real.exp_log (by linarith : 0 < 4 * Γ.L), ← Real.exp_add] at moment ⊢
    refine (Law.pr_ge_le_of_ex_exp_le (div_nonneg ht pos.le) moment t).trans_eq (congrArg exp ?_)
    rw [← hv]
    field_simp
    ring
  have mean := Law.ex_le_one_add_log_of_tail (μ := D.stage j) (Y := fun C => C.Λ ^ 2 / (2 * v)) (by linarith : 0 < 4 * Γ.L)
    fun C _ => (tail C.Λ_nonneg).trans' (Law.pr_mono _ fun C' le =>
      le_of_pow_le_pow_left₀ two_ne_zero C'.Λ_nonneg ((div_le_div_iff_of_pos_right (by linarith)).1 le))
  have dimension : 1 + log (4 * Γ.L) ≤ 0.77 * Γ.n := by
    have bits : log Γ.N = Γ.n * log 2 := (div_mul_cancel₀ _ Real.log_two_pos.ne').symm
    rw [show 4 * Γ.L = 2 * (2 * Γ.L) by ring, Real.log_mul two_ne_zero (by linarith), Real.log_mul two_ne_zero hL.ne']
    linarith [Real.log_le_log hL (Γ.L_le_d.trans Γ.d_le_N), Real.log_two_lt_d9, P.n_ge,
      mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (by linarith [P.n_ge] : 0 ≤ Γ.n)]
  have mean := mean.trans dimension
  have hn : 0 ≤ Γ.n / Γ.L := div_nonneg (by linarith [P.n_ge]) hL.le
  rw [Law.ex_div_const, div_le_iff₀ (by linarith)] at mean
  refine rms_le (by positivity) (mean.trans ?_)
  rw [mul_pow, mul_pow, Real.sq_sqrt hσ.le, Real.sq_sqrt hn, value]
  linarith [mul_nonneg hσ.le hn, mul_div_left_comm P.σ Γ.n Γ.L]

/-- (12.6) -/
theorem rms_ε_le (hj : j < P.q) : rms (D.stage j) (·.ε P) ≤ P.ε := by
  refine (rms_le_mul_add (g := (·.Λ)) (a := 1.4 * √P.σ) (c := 1.3 * P.δ) (by positivity) (by linarith [P.δ_pos])
    fun C _ => ?_).trans (add_le_add ((mul_le_mul_of_nonneg_left (D.rms_Λ_le hj) (by positivity)).trans ?_) le_rfl)
  · rw [abs_of_nonneg (C.ε_nonneg P), abs_of_nonneg C.Λ_nonneg, Position.ε]
  · linarith [congrArg (· * √(Γ.n / Γ.L)) (Real.sq_sqrt P.σ_pos.le), mul_nonneg P.σ_pos.le (Real.sqrt_nonneg (Γ.n / Γ.L))]

end Distinguisher
end SumOfPermutations
