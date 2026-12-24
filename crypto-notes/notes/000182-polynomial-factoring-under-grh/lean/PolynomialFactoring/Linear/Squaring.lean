import PolynomialFactoring.Linear.Inverse
import PolynomialFactoring.Linear.Twists

/-!
# Squaring a density (Lemma 14.6)

Let `A` be an invariant subset of the quadric, of density `δ`. Its indicator minus `δ` is orthogonal to the invariant
phases, so by the inverse theorem it has a tiny `U³` norm. Hence `A` keeps its density in any smaller quadric, and for
some shift `t` the set `A ∩ (A - t)` has density `δ²` there, unless a new bilinear form has appeared.
-/

noncomputable section

namespace PolynomialFactoring.Coloring

open BigOperators Classical ComplexConjugate Finset

variable {Ω V B C : Type} [Fintype Ω] [Fintype V] [AddCommGroup V] [Coding Ω V] [Coding Ω B] [Coding Ω C]
  (ℓ : ℕ) [Fact ℓ.Prime] (M : Coloring Ω)

local notation "K" => slack Ω
local notation "N" => (Fintype.card V : ℝ)
local notation "ε" => size Ω ^ (-1 / 100 : ℝ)
local notation "τ" => size Ω ^ (-1 / 80 : ℝ)

include M in
theorem error_le : K ^ 9 * τ ≤ ε := by
  rw [slack_pow, ← Real.rpow_add M.size_pos]
  exact Real.rpow_le_rpow_of_exponent_le M.one_lt_size.le (by norm_num)

include M in
theorem excess_le : ε ≤ 0.1 := by
  have small : K * ε ≤ 1 := by
    rw [slack, ← Real.rpow_add M.size_pos]
    exact Real.rpow_le_one_of_one_le_of_nonpos M.one_lt_size.le (by norm_num)
  linarith [mul_le_mul_of_nonneg_right M.le_slack (Real.rpow_nonneg M.size_pos.le (-1 / 100))]

variable (V) in
/-- The quadric has an invariant subset of rank one and density at most `δ`. -/
def HasSparseSet (b : B) (δ : ℝ) : Prop :=
  ∃ A ⊆ M.quadric V ℓ b, M.Invariant b (· ∈ A) ∧ (∃ x ∈ A, M.rk x b = 1) ∧ #A ≤ δ * #(M.quadric V ℓ b)

variable {ℓ M} {b : B} {c : C} {δ δ' : ℝ}

theorem HasSparseSet.mono (h : M.HasSparseSet V ℓ b δ) (le : δ ≤ δ') : M.HasSparseSet V ℓ b δ' :=
  let ⟨A, inside, hA, generic, sparse⟩ := h
  ⟨A, inside, hA, generic, sparse.trans (mul_le_mul_of_nonneg_right le (Nat.cast_nonneg _))⟩

variable [M.Hides V] [M.Short 260 B] [M.Short 260 C]

/-- No invariant set has an intermediate size. -/
theorem HasSparseSet.one_le (h : M.HasSparseSet V ℓ b δ) : 1 ≤ K ^ 2 * δ := by
  obtain ⟨A, inside, hA, ⟨x, hx, generic⟩, sparse⟩ := h
  refine le_of_mul_le_mul_right ?_ (Nat.cast_pos.2 (card_pos.2 ⟨x, inside hx⟩))
  rw [one_mul, mul_assoc]
  exact ((Nat.cast_le.2 (card_le_univ _)).trans (hA.dense hx generic)).trans
    (mul_le_mul_of_nonneg_left sparse (sq_nonneg _))

/-- The count of rounds needs only that the factor `1 + ε` is at most `1.1`. -/
theorem HasSparseSet.round_up (h : M.HasSparseSet V ℓ b ((1 + ε) * δ)) : M.HasSparseSet V ℓ b (1.1 * δ) := by
  have := Real.rpow_pos_of_pos M.size_pos (-1 / 100)
  have pos : 0 < δ := pos_of_mul_pos_right
    (pos_of_mul_pos_right (one_pos.trans_le h.one_le) (sq_nonneg _)) (by linarith)
  exact h.mono (mul_le_mul_of_nonneg_right (by linarith [M.excess_le]) pos.le)

variable [Module (ZMod ℓ) V]

/-- An invariant set whose density in the quadric is close to `δ` has rank one there. -/
theorem Invariant.hasSparseSet {S : Finset V} (hS : M.Invariant c (· ∈ S)) (large : 1 ≤ K ^ 4 * δ)
    (close : ‖𝔼 x, ind (M.quadric V ℓ c) x * (ind S x - δ)‖ ≤ K ^ 2 * τ) : M.HasSparseSet V ℓ c ((1 + ε) * δ) := by
  have K0 := M.slack_pos
  have N0 : 0 < N := Nat.cast_pos.2 Fintype.card_pos
  have both (x : V) : ind (M.quadric V ℓ c) x * ind S x = ind (M.quadric V ℓ c ∩ S) x := by
    by_cases h : x ∈ S <;> simp [ind, h]
  simp only [mul_sub, both, expect_sub_distrib, ← expect_mul, mean_ind, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at close
  rw [div_mul_eq_mul_div, ← sub_div, abs_div, abs_of_pos N0, div_le_iff₀ N0, abs_le] at close
  have dense : N ≤ K ^ 7 * (δ * #(M.quadric V ℓ c)) :=
    (M.dense_quadric V ℓ c).trans ((le_mul_of_one_le_left (by positivity) large).trans_eq (by ring))
  have nonneg : 0 ≤ δ * #(M.quadric V ℓ c) := (pos_of_mul_pos_right (N0.trans_le dense) (by positivity)).le
  have error : K ^ 2 * τ * N ≤ ε * (δ * #(M.quadric V ℓ c)) :=
    calc _ ≤ K ^ 2 * τ * (K ^ 7 * (δ * #(M.quadric V ℓ c))) :=
          mul_le_mul_of_nonneg_left dense (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg M.size_pos.le _))
      _ = K ^ 9 * τ * (δ * #(M.quadric V ℓ c)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right M.error_le nonneg
  refine ⟨M.quadric V ℓ c ∩ S, inter_subset_left, by invariant, M.exists_generic_of_dense c (c := 8) ?_,
    by linarith [close.2]⟩
  rw [pow_succ, mul_assoc]
  refine dense.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  linarith [close.1, mul_le_mul_of_nonneg_right M.excess_le nonneg,
    mul_le_mul_of_nonneg_right M.le_slack (Nat.cast_nonneg (α := ℝ) #(M.quadric V ℓ c ∩ S))]

variable (deep : 2 * rounds Ω ≤ M.depth)
include deep

/-- An invariant subset of the quadric is spread evenly over it, as far as the `U³` norm can tell. -/
theorem HasSparseSet.exists_uniform (h : M.HasSparseSet V ℓ b δ) : ∃ (A : Finset V) (d : ℝ), M.Invariant b (· ∈ A) ∧
    0 ≤ d ∧ d ≤ δ ∧ d ≤ 1 ∧ 1 ≤ K ^ 2 * d ∧ U3 (fun x => ind A x - d * ind (M.quadric V ℓ b) x) ≤ τ ^ 8 := by
  obtain ⟨A, inside, hA, generic, sparse⟩ := h
  have K0 := M.slack_pos
  have pos : (0 : ℝ) < #(M.quadric V ℓ b) := Nat.cast_pos.2 (card_pos.2 ⟨0, mem_level.2 fun _ _ => rfl⟩)
  obtain ⟨d, nonneg, density⟩ : ∃ d : ℝ, 0 ≤ d ∧ #A = d * #(M.quadric V ℓ b) :=
    ⟨_, by positivity, (div_mul_cancel₀ _ pos.ne').symm⟩
  have le_one : d ≤ 1 :=
    le_of_mul_le_mul_right (by rw [← density, one_mul]; exact Nat.cast_le.2 (card_le_card inside)) pos
  refine ⟨A, d, hA, nonneg, le_of_mul_le_mul_right (density ▸ sparse) pos, le_one,
    HasSparseSet.one_le (ℓ := ℓ) ⟨A, inside, hA, generic, density.le⟩, ?_⟩
  have outside (x) (h : x ∉ M.quadric V ℓ b) : ind A x - d * ind (M.quadric V ℓ b) x = 0 := by
    simp [ind, h, mt (@inside x) h]
  by_contra! large
  replace large : (#{x | x ∈ M.core V b} : ℝ) ^ 4 ≤
      size Ω ^ (1 / 10 : ℝ) * (N ^ 4 * U3 fun x => ind A x - d * ind (M.quadric V ℓ b) x) := by
    have one : size Ω ^ (1 / 10 : ℝ) * τ ^ 8 = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul M.size_pos.le, ← Real.rpow_add M.size_pos]
      norm_num
    rw [mul_left_comm]
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.2 (card_le_univ _)) 4).trans
      (le_mul_of_one_le_right (by positivity)
        (one.ge.trans (mul_le_mul_of_nonneg_left large.le (Real.rpow_nonneg M.size_pos.le _))))
  obtain ⟨χ, phase, correlates⟩ := inverse_theorem ℓ (b := b) deep (by unfold ind; invariant) (fun x => by
    have : ind A x - d * ind (M.quadric V ℓ b) x =
        ((if x ∈ A then 1 else 0) - if x ∈ M.quadric V ℓ b then d else 0 : ℝ) := by unfold ind; split_ifs <;> simp
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
    split_ifs <;> constructor <;> linarith) (fun x h => outside x (mt mem_core_of_mem_quadric h)) large
  refine correlates (Eq.trans (b := 𝔼 x, (ind A x - d * ind (M.quadric V ℓ b) x)) (expect_congr rfl fun x _ => ?_) ?_)
  · by_cases h : x ∈ M.quadric V ℓ b
    · rw [mem_quadric.1 h χ phase, map_one, mul_one]
    · rw [outside x h, zero_mul]
  · rw [expect_sub_distrib, ← mul_expect, mean_ind, mean_ind, density, mul_div_assoc, Complex.ofReal_mul, sub_self]

/-- **Lemma 14.6(a).** Whatever is fixed, the density hardly grows. -/
theorem HasSparseSet.finer (h : M.HasSparseSet V ℓ b δ) (finer : M.Determines c b) :
    M.HasSparseSet V ℓ c ((1 + ε) * δ) := by
  obtain ⟨A, d, hA, nonneg, le, -, large, uniform⟩ := h.exists_uniform deep
  have n0 := M.size_pos
  have K0 := M.slack_pos
  have K1 := M.one_lt_slack.le
  refine ((hA.mono finer).hasSparseSet (δ := d)
    (large.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ K1 (by omega)) nonneg)) ?_).mono (by gcongr)
  have := norm_mean_quadric_le fun χ (h : M.IsInvariantPhase ℓ c χ) =>
    h.1.elim fun _ phase => phase.norm_mean_le (by positivity) uniform
  refine le_trans (le_of_eq_of_le (congrArg _ (expect_congr rfl fun x _ => ?_)) this)
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ K1))
  by_cases hx : x ∈ M.quadric V ℓ c
  · simp only [ind, finer.quadric_subset hx, ite_true, mul_one]
  · simp only [ind, hx, ite_false, zero_mul]

omit deep in
variable (M ℓ) in
/-- For some shift `t`, the product of `f` and the shifted `g` correlates with no phase whose polar form is old. -/
theorem exists_shift (b : B) {f g : V → ℂ} (bounded : ∀ x, ‖g x‖ ≤ 1) (uniform : U3 f ≤ τ ^ 8) :
    ∃ t ∈ M.quadric V ℓ b, ∀ (β : V →+ V →+ ZMod ℓ), M.IsForm b β → M.Vanishes b (β.flip - β) →
      ∃ (χ : V → ℂ) (β' : V →+ V →+ ZMod ℓ), IsPhase χ β' ∧ M.onCore b β' = M.onCore b β ∧
        U2 (fun x => g (x + t) * (χ x * f x)) ≤ (K * τ) ^ 4 := by
  have K0 := M.slack_pos
  have N0 : 0 < N := Nat.cast_pos.2 Fintype.card_pos
  have n0 := M.size_pos
  let S := {r ∈ M.forms V ℓ b | ∃ (χ : V → ℂ) (β : V →+ V →+ ZMod ℓ), IsPhase χ β ∧ M.onCore b β = r}
  choose! χ β phase polar using fun r (h : r ∈ S) => (mem_filter.1 h).2
  let error (t : V) := ∑ r ∈ S, U2 fun x => g (x + t) * (χ r x * f x)
  have nonneg (t : V) : 0 ≤ error t := sum_nonneg fun _ _ => U2_nonneg _
  have mean : 𝔼 t, error t ≤ K * τ ^ 4 := by
    rw [expect_sum_comm]
    refine (sum_le_card_nsmul _ _ (τ ^ 4) fun r h =>
      le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_).trans ?_
    · exact (mean_U2_shift_mul_le bounded _).trans (by rwa [(phase r h).U3_mul, ← pow_mul])
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right ((Nat.cast_le.2 (card_filter_le _ _)).trans (M.card_forms_le V ℓ b))
        (by positivity)
  obtain ⟨t, ht, least⟩ := exists_min_image (M.quadric V ℓ b) error ⟨0, mem_level.2 fun _ _ => rfl⟩
  have small : error t ≤ (K * τ) ^ 4 := by
    rw [Fintype.expect_eq_sum_div_card, div_le_iff₀ N0] at mean
    have sum := (card_nsmul_le_sum _ _ _ least).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun t _ _ => nonneg t)
    refine le_of_mul_le_mul_left ?_ N0
    calc _ ≤ K ^ 3 * #(M.quadric V ℓ b) * error t := mul_le_mul_of_nonneg_right (M.dense_quadric V ℓ b) (nonneg t)
      _ ≤ K ^ 3 * (K * τ ^ 4 * N) := by
        rw [mul_assoc, ← nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_left (sum.trans mean) (by positivity)
      _ = _ := by ring
  refine ⟨t, ht, fun α form symmetric => ?_⟩
  obtain ⟨α', symmetric, agree⟩ := exists_symmetric symmetric
  obtain ⟨θ, hθ⟩ := exists_phase α' symmetric
  have mem : M.onCore b α ∈ S := mem_filter.2 ⟨form.mem_forms, θ, _, hθ, onCore_eq_iff.2 agree⟩
  exact ⟨_, _, phase _ mem, polar _ mem,
    (single_le_sum (f := fun r => U2 fun x => g (x + t) * (χ r x * f x)) (fun _ _ => U2_nonneg _) mem).trans small⟩

variable (C) in
/-- **Lemma 14.6(b).** Fixing some vector squares the density, if it brings no new form. -/
theorem HasSparseSet.square (h : M.HasSparseSet V ℓ b δ) : ∃ t : V, ∀ c : C, M.Determines c (t, b) →
    (∀ γ : V →+ V →+ ZMod ℓ, ¬ M.IsNewForm b c γ) → M.HasSparseSet V ℓ c ((1 + ε) * δ ^ 2) := by
  obtain ⟨A, d, hA, nonneg, le, le_one, large, uniform⟩ := h.exists_uniform deep
  have K0 := M.slack_pos
  have n0 := M.size_pos
  set f : V → ℂ := fun x => ind A x - d * ind (M.quadric V ℓ b) x with hf
  obtain ⟨t, ht, good⟩ := M.exists_shift ℓ b (g := ind A) (fun x => by unfold ind; split_ifs <;> simp) uniform
  refine ⟨t, fun c finer old => ?_⟩
  -- There are two errors. For the first, each new phase is an old one times a character, and `t` was chosen to suit.
  have first :
      ‖𝔼 x, ind (M.quadric V ℓ c) x * ((if x ∈ M.core V c then 1 else 0) * (ind A (x + t) * f x))‖ ≤ K * τ := by
    refine norm_mean_quadric_le fun θ hθ => ?_
    obtain ⟨γ, new⟩ := hθ.1
    obtain ⟨α, form, agree⟩ : ∃ α, M.IsForm b α ∧ M.onCore c α = M.onCore c γ := by
      by_contra! none
      exact old γ ⟨hθ.isForm new, none⟩
    rw [onCore_eq_iff] at agree
    obtain ⟨χ, β, phase, polar, small⟩ := good α form <| (form.flip.sub form).vanishes_of_finer finer.snd
      fun x hx y hy => by simp [agree x hx y hy, agree y hy x hx, new.symmetric x y]
    obtain ⟨ξ, differ⟩ := phase.exists_char new (G := M.core V c) fun x hx y hy =>
      (onCore_eq_iff.1 polar x (finer.snd.core_le hx) y (finer.snd.core_le hy)).trans (agree x hx y hy)
    rw [← U2_char_mul norm_one ξ] at small
    refine le_of_eq_of_le (congrArg _ (expect_congr rfl fun x _ => ?_))
      (norm_mean_subgroup_le ℓ (M.core V c) (by positivity) small)
    split_ifs with hx
    · rw [differ x hx]; ring
    · simp
  -- The second is small for every `t`.
  have second : ‖𝔼 x, ind (M.quadric V ℓ c) x * f (x + t)‖ ≤ τ :=
    norm_mean_quadric_le fun _ ⟨⟨_, phase⟩, _⟩ => phase.norm_mean_le (by positivity) ((U3_shift t f).trans_le uniform)
  refine (Invariant.hasSparseSet (S := {x ∈ A | x + t ∈ A}) (δ := d ^ 2) (by invariant)
    (by simpa [mul_pow, ← pow_mul] using one_le_pow₀ (n := 2) large) ?_).mono (by gcongr)
  -- The last display in the proof of Lemma 14.6.
  have split : 𝔼 x, ind (M.quadric V ℓ c) x * (ind {x ∈ A | x + t ∈ A} x - (d ^ 2 : ℝ)) =
      (𝔼 x, ind (M.quadric V ℓ c) x * ((if x ∈ M.core V c then 1 else 0) * (ind A (x + t) * f x))) +
        d * 𝔼 x, ind (M.quadric V ℓ c) x * f (x + t) := by
    rw [mul_expect, ← expect_add_distrib]
    refine expect_congr rfl fun x _ => ?_
    by_cases hx : x ∈ M.quadric V ℓ c
    · by_cases h : x ∈ A <;> by_cases k : x + t ∈ A <;>
        simp only [hf, ind, hx, mem_core_of_mem_quadric hx, finer.snd.quadric_subset hx, add_mem_quadric finer ht hx,
          mem_filter, h, k, ite_true, ite_false, and_true, and_false, Complex.ofReal_pow] <;> ring
    · simp [ind, hx]
  rw [split]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg nonneg]
  have pos : 0 < τ := by positivity
  nlinarith [(mul_le_of_le_one_left (norm_nonneg _) le_one).trans second, M.le_slack,
    mul_le_mul_of_nonneg_right M.le_slack (mul_pos K0 pos).le, mul_le_mul_of_nonneg_right M.le_slack pos.le]

end PolynomialFactoring.Coloring
