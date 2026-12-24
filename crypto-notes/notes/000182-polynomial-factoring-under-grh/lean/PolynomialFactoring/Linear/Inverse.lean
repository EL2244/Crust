import PolynomialFactoring.Linear.Linearity
import PolynomialFactoring.Linear.Quadric
import PolynomialFactoring.Mixing.Eigenvectors

/-!
# The inverse theorem (Proposition 14.5)

An invariant function with a large `U³` norm correlates with an *invariant* quadratic phase.

The invariance is Lemma 14.4. It follows from the bound on multiplicities (Proposition 11.4): a phase that correlates
with an invariant function is an eigenvector, with a large eigenvalue, of the invariant matrix built from the twisted
shifts of that function.
-/

noncomputable section

namespace PolynomialFactoring.Coloring

open BigOperators Classical ComplexConjugate Finset

variable {Ω V B : Type} [Fintype Ω] [Fintype V] [AddCommGroup V] [Coding Ω V] [Coding Ω B] {ℓ : ℕ} [Fact ℓ.Prime]
  {M : Coloring Ω} [M.Hides V] {b : B} {f χ : V → ℂ} {β : V →+ V →+ ZMod ℓ}

local notation "K" => slack Ω
local notation "N" => (Fintype.card V : ℝ)
local notation "ν" => grain Ω
local notation "L" => grain Ω ^ 7

variable (M V) in
include M in
theorem slack_mul_grain_lt_card (c j : ℕ) (hc : c < 1000 := by omega) (hj : j < 60 := by omega) :
    K ^ c * ν ^ j < N := by
  have K0 := M.slack_pos
  refine lt_of_mul_lt_mul_left ?_ K0.le
  calc K * (K ^ c * ν ^ j) = K ^ (c + 1) * ν ^ j := by ring
    _ < ν * ν ^ j := mul_lt_mul_of_pos_right
      (by linarith [M.mul_slack_pow_lt_grain (c + 1), pow_pos K0 (c + 1)]) (pow_pos M.grain_pos j)
    _ ≤ ν ^ 60 := pow_succ' ν j ▸ pow_le_pow_right₀ (by linarith [M.le_grain]) hj
    _ ≤ _ := size_eq Ω ▸ M.le_card V

omit [M.Hides V] [Coding Ω V] in
variable (M) in
include M in
/-- A large mean over the whole space is a large mean over any subgroup that supports the function. -/
theorem card_sq_le_of_mean (G : AddSubgroup V) {c : ℕ} {h : V → ℂ} (large : 1 ≤ K ^ c * L * ‖𝔼 x, h x‖ ^ 2)
    (hc : c ≤ 1000 := by omega) : (#{x | x ∈ G} : ℝ) ^ 2 ≤ size Ω ^ (1 / 4 : ℝ) * ‖∑ x, h x‖ ^ 2 := by
  have N0 : 0 < N := Nat.cast_pos.2 Fintype.card_pos
  have := M.grain_pos
  rw [Fintype.expect_eq_sum_div_card, norm_div, Complex.norm_natCast, div_pow, ← mul_div_assoc,
    one_le_div (by positivity)] at large
  rw [show (1 / 4 : ℝ) = (15 : ℕ) / 60 by norm_num, ← grain_pow]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.2 (card_le_univ _)) 2).trans
    (large.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)))
  calc K ^ c * L ≤ ν * L := mul_le_mul_of_nonneg_right (M.slack_pow_le_grain c) (by positivity)
    _ ≤ _ := pow_succ' ν 7 ▸ pow_le_pow_right₀ (by linarith [M.le_grain]) (by omega)

variable (deep : 2 * rounds Ω ≤ M.depth) (hf : M.Invariant b f) (bounded : ∀ x, ‖f x‖ ≤ 1)
include deep hf bounded

/-- **Lemma 14.4.** A phase that correlates with an invariant function is invariant if its polar form is. Both
statements are about an invariant subgroup `G` that supports the function, and the square of the mean over `G` is at
least `n ^ (-1/4)`. -/
theorem invariant_of_correlation [M.Short 210 B] (phase : IsPhase χ β) {G : AddSubgroup V} (hG : M.Invariant b (· ∈ G))
    (support : ∀ x ∉ G, f x = 0) {g : V → V → ZMod ℓ} (hg : M.Invariant b fun p : V × V => g p.1 p.2)
    (agree : ∀ t ∈ G, ∀ x ∈ G, β t x = g t x)
    (large : (#{x | x ∈ G} : ℝ) ^ 2 ≤ size Ω ^ (1 / 4 : ℝ) * ‖∑ x, f x * conj (χ x)‖ ^ 2) :
    M.Invariant b fun x => if x ∈ G then χ x else 0 := by
  let h (x : V) := f x * conj (χ x)
  let v (x : V) := if x ∈ G then χ x else 0
  let shifts (t x : V) : ℂ := if t ∈ G ∧ x ∈ G then f (x + t) * conj (ψ (g t x)) else 0
  have factors (t x : V) : shifts t x = v t * v x * h (x + t) := by
    by_cases ht : t ∈ G <;> by_cases hx : x ∈ G <;> simp [shifts, v, h, ht, hx]
    rw [← agree t ht x hx, phase.add, map_mul, map_mul]
    linear_combination -f (x + t) * conj (ψ (β t x)) * (χ t * conj (χ t) * phase.mul_conj x + phase.mul_conj t)
  have total (t : V) : v t * ∑ x, v x * conj (v x) * h (x + t) = v t * ∑ x, h x := by
    by_cases ht : t ∈ G
    swap; · simp [v, ht]
    refine congrArg _ (Fintype.sum_equiv (Equiv.addRight t) _ _ fun x => ?_)
    by_cases hx : x ∈ G
    · simp [v, hx, phase.mul_conj]
    · simp [h, support (x + t) fun k => hx (by simpa using sub_mem k ht)]
  have inner (t : V) : ∑ y, conj (shifts t y) * v y = conj (v t * ∑ x, h x) := by
    rw [← total, mul_sum, map_sum]
    exact sum_congr rfl fun y _ => by simp only [factors, map_mul, Complex.conj_conj]; ring
  refine invariant_of_eigenvector deep (f := shifts) (v := v) (μ := ‖∑ x, h x‖ ^ 2) (by unfold shifts; invariant)
    (fun x => ?_) ?_ (le_trans ?_ large)
  · rw [Complex.ofReal_pow, ← Complex.conj_mul', mul_assoc, mul_comm _ (v x), ← total, mul_sum, mul_sum]
    exact sum_congr rfl fun t _ => by rw [inner, factors, map_mul, add_comm]; ring
  · have pos : (0 : ℝ) < #{x | x ∈ G} := Nat.cast_pos.2 (card_pos.2 ⟨0, by simp⟩)
    exact pos_of_mul_pos_right ((pow_pos pos 2).trans_le large) (Real.rpow_nonneg M.size_pos.le _)
  calc _ ≤ ∑ t : V, ∑ x : V, (if t ∈ G then (1 : ℝ) else 0) * if x ∈ G then 1 else 0 :=
        sum_le_sum fun t _ => sum_le_sum fun x _ => by
          by_cases ht : t ∈ G <;> by_cases hx : x ∈ G <;> simp [shifts, ht, hx, bounded]
    _ = _ := by rw [← sum_mul_sum, sum_boole, sq]

variable [Module (ZMod ℓ) V] [M.Short 250 B]

variable (ℓ) in
/-- The derivatives along a generic type correlate with an invariant family of functionals. -/
theorem exists_family_of_U3 (large : 1 < L * U3 f) : ∃ (t₀ : V) (ξ : V → V →+ ZMod ℓ), M.rk t₀ b = 1 ∧
    (M.Invariant b fun p : V × V => ξ p.1 p.2) ∧ ∀ t ∈ M.tp t₀ b, 1 ≤ K * L * weight f t (ξ t) := by
  have K0 := M.slack_pos
  have N0 : 0 < N := Nat.cast_pos.2 Fintype.card_pos
  have := M.grain_pos
  obtain ⟨t₀, heavy, generic⟩ := M.exists_generic_of_card b (S := {t : V | 1 ≤ K * L * U2 (Δ t f)}) <| by
    refine lt_of_mul_lt_mul_left (a := K * L) (lt_of_lt_of_le (b := N) ?_ ?_) (by positivity)
    · linarith [M.slack_mul_grain_lt_card V 2 7]
    have (t : V) : K * L * U2 (Δ t f) ≤ 1 + K * L * if 1 ≤ K * L * U2 (Δ t f) then 1 else 0 := by
      have : U2 (Δ t f) ≤ 1 := expect_le univ_nonempty fun s _ =>
        pow_le_one₀ (norm_nonneg _) (norm_mean_le (norm_Δ_le (norm_Δ_le bounded t) s))
      have := mul_le_mul_of_nonneg_left this (show 0 ≤ K * L by positivity)
      split_ifs <;> linarith
    have mean := expect_le_expect (s := univ) fun t _ => this t
    rw [expect_add_distrib, Fintype.expect_const, ← mul_expect, ← mul_expect, ← U3, Fintype.expect_eq_sum_div_card,
      sum_boole, ← mul_div_assoc] at mean
    rw [← one_le_div N0]
    linarith [M.le_slack, mul_lt_mul_of_pos_left large K0]
  obtain ⟨θ, correlates⟩ := exists_char (norm_Δ_le bounded t₀)
  obtain ⟨ω, hω⟩ := exists_functional ℓ θ
  simp only [hω] at correlates
  have heavy : 1 ≤ K * L * weight f t₀ ω :=
    (mem_filter.1 heavy).2.trans (mul_le_mul_of_nonneg_left correlates (by positivity))
  have named := invariant_of_correlation (b := (t₀, b)) deep (by unfold Δ; invariant) (norm_Δ_le bounded t₀)
    (.functional ω) (G := ⊤) (.const _ _ _ True) (by simp) (g := fun _ _ => 0) (.const _ _ _ 0) (fun _ _ _ _ => rfl)
    (M.card_sq_le_of_mean ⊤ (c := 1) (by rwa [pow_one]))
  obtain ⟨F, hF, self⟩ := Invariant.exists_family (M := M) (b := (t₀, b)) (f := ω) fun x y same =>
    ZMod.injective_stdAddChar (by simpa using named same)
  have family : M.Invariant b fun t : V =>
      (∀ x y, F (t, b) (x + y) = F (t, b) x + F (t, b) y) ∧ 1 ≤ K * L * weight f t (F (t, b)) := by
    simp only [weight, Fintype.expect_eq_sum_div_card, Δ]
    invariant
  have conjugate (t) (ht : t ∈ M.tp t₀ b) := (family (mem_tp.1 ht)).mp (by simpa [self] using heavy)
  refine ⟨t₀, fun t => if ht : t ∈ M.tp t₀ b then .mk' _ (conjugate t ht).1 else 0, generic, ?_, fun t ht => ?_⟩
  · exact Invariant.congr (f := fun p : V × V => if p.1 ∈ M.tp t₀ b then F (p.1, b) p.2 else 0) (by invariant)
      fun p => by beta_reduce; split_ifs <;> rfl
  · beta_reduce
    rw [dite_eq_left ht]
    exact (conjugate t ht).2

omit [Module (ZMod ℓ) V] deep hf in
variable (M) in
/-- The graph of such a family has about `n³` additive quadruples, so it has one of rank three. -/
theorem exists_quadruple_of_correlation (b : B) {T : Finset V} {ξ : V → V →+ ZMod ℓ}
    (mean : 1 ≤ K ^ 3 * L * 𝔼 t, if t ∈ T then weight f t (ξ t) else 0) :
    ∃ g γ t t', Grows T ξ g γ t ∧ Grows T ξ g γ t' ∧ 2 < M.rk (g, t, t') b := by
  have K0 := M.slack_pos
  have N0 : 0 < N := Nat.cast_pos.2 Fintype.card_pos
  have := M.grain_pos
  have quadruples := many_quadruples bounded T ξ
  generalize (𝔼 t, if t ∈ T then weight f t (ξ t) else 0) = m at mean quadruples
  have many : K * size Ω ^ 2 < m ^ 4 * N ^ 3 := by
    refine lt_of_mul_lt_mul_left (a := (K ^ 3 * L) ^ 4) ?_ (by positivity)
    calc _ ≤ (K ^ 3 * L) ^ 4 * (K * (K * N) ^ 2) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ M.size_pos.le (M.le_card V) 2) K0.le) (by positivity)
      _ = K ^ 15 * ν ^ 28 * N ^ 2 := by ring
      _ < N * N ^ 2 := mul_lt_mul_of_pos_right (M.slack_mul_grain_lt_card V 15 28) (by positivity)
      _ ≤ (K ^ 3 * L * m) ^ 4 * (N * N ^ 2) := le_mul_of_one_le_left (by positivity) (one_le_pow₀ mean)
      _ = _ := by ring
  obtain ⟨⟨g, t, t'⟩, mem, three⟩ := M.exists_lt_rk b (many.trans_le quadruples)
  obtain ⟨γ, h, h'⟩ := (mem_filter.1 mem).2
  exact ⟨g, γ, t, t', h, h', three⟩

variable (support : ∀ x ∉ M.core V b, f x = 0)
include support

variable (ℓ) in
/-- Step 1: the derivatives correlate with an invariant bilinear form, and so with any form that agrees with it on the
core. -/
theorem exists_form_of_U3 (large : 1 < L * U3 f) : ∃ β : V →+ V →+ ZMod ℓ, M.IsForm b β ∧
    ∀ β' : V →+ V →+ ZMod ℓ, M.onCore b β' = M.onCore b β → 1 ≤ K ^ 3 * L * 𝔼 t, weight f t (β' t) := by
  have K0 := M.slack_pos
  have N0 : 0 < N := Nat.cast_pos.2 Fintype.card_pos
  have := M.grain_pos
  obtain ⟨t₀, ξ, generic, hξ, heavy⟩ := exists_family_of_U3 ℓ deep hf bounded large
  have mean : 1 ≤ K ^ 3 * L * 𝔼 t, if t ∈ M.tp t₀ b then weight f t (ξ t) else 0 := by
    rw [Fintype.expect_eq_sum_div_card, ← sum_filter, filter_mem_eq_inter, univ_inter, ← mul_div_assoc, one_le_div N0,
      show K ^ 3 * L = K ^ 2 * (K * L) by ring, mul_assoc, mul_sum]
    exact ((invariant_tp t₀ b).dense (M.self_mem_tp t₀ b) generic).trans
      (mul_le_mul_of_nonneg_left (by simpa using sum_le_sum heavy) (sq_nonneg _))
  obtain ⟨g, γ, t, t', h, h', three⟩ := M.exists_quadruple_of_correlation bounded b mean
  obtain ⟨β, form, linear⟩ := exists_form_of_quadruple hξ deep h h' three
  -- The type lies in the core, since other derivatives of `f` are zero.
  have inside (s) (hs : s ∈ M.tp t₀ b) : s ∈ M.core V b := by
    by_contra outside
    have (x : V) : Δ s f x = 0 := by
      by_cases hx : x ∈ M.core V b
      · simp [Δ, support (x + s) fun k => outside (by simpa using sub_mem k hx)]
      · simp [Δ, support x hx]
    exact (heavy s hs).not_gt (by simp [weight, this])
  -- The functional `ξ s - β s` does not depend on `s`, so it is invariant, so it is zero.
  have constant (s) (hs : s ∈ M.tp t₀ b) (x) (hx : x ∈ M.core V b) : ξ s x - β s x = (ξ t - β t) x := by
    have := linear s hs x hx
    simp only [map_sub, AddMonoidHom.sub_apply] at this ⊢
    linear_combination this
  have zero : ∀ x ∈ M.core V b, (ξ t - β t) x = 0 := by
    obtain ⟨F, hF, e⟩ := form
    refine Invariant.eq_zero_on_core (f := fun x => epsilon fun r => ∃ s ∈ M.tp t₀ b, ξ s x - F s x = r)
      (by invariant) _ fun x hx => ?_
    obtain ⟨s, hs, value⟩ := epsilon_spec (p := fun r => ∃ s ∈ M.tp t₀ b, ξ s x - F s x = r) ⟨_, t, h.1, rfl⟩
    rw [← value, ← constant s hs x hx, e s (inside s hs) x hx]
  refine ⟨β, form, fun β' agree =>
    mean.trans (mul_le_mul_of_nonneg_left (expect_le_expect fun s _ => ?_) (by positivity))⟩
  split_ifs with hs
  swap; · exact sq_nonneg _
  refine (congrArg (‖·‖ ^ 2) (expect_congr rfl fun x _ => ?_)).le
  by_cases hx : x ∈ M.core V b
  · rw [onCore_eq_iff.1 agree s (inside s hs) x hx, sub_eq_zero.1 ((constant s hs x hx).trans (zero x hx))]
  · simp [Δ, support x hx]

variable (ℓ) in
/-- **The inverse theorem.** An invariant function on the core correlates with an invariant phase if the eighth power of
its `U³` norm is at least `n ^ (-1/10)`. Here `N ^ 4 * U3 f` is the sum over all cubes, and the paper's norm divides it
by the number of cubes in the core. -/
theorem inverse_theorem (large : (#{x | x ∈ M.core V b} : ℝ) ^ 4 ≤ size Ω ^ (1 / 10 : ℝ) * (N ^ 4 * U3 f)) :
    ∃ χ, M.IsInvariantPhase ℓ b χ ∧ 𝔼 x, f x * conj (χ x) ≠ 0 := by
  have K0 := M.slack_pos
  have N0 : 0 < N := Nat.cast_pos.2 Fintype.card_pos
  have := M.grain_pos
  replace large : 1 < L * U3 f := by
    rw [show (1 / 10 : ℝ) = (6 : ℕ) / 60 by norm_num, ← grain_pow] at large
    have one : 1 ≤ K ^ 4 * (ν ^ 6 * U3 f) := le_of_mul_le_mul_left (a := N ^ 4) (by
      linarith [pow_le_pow_left₀ N0.le (M.dense_core V b) 4, mul_le_mul_of_nonneg_left large (pow_pos K0 4).le])
      (by positivity)
    have pos : 0 < ν ^ 6 * U3 f := pos_of_mul_pos_right (one_pos.trans_le one) (by positivity)
    linarith [mul_lt_mul_of_pos_right (M.mul_slack_pow_lt_grain 4) pos]
  obtain ⟨β, form, heavy⟩ := exists_form_of_U3 ℓ deep hf bounded support large
  -- Step 2: the form is symmetric on the core.
  have symmetric : M.Vanishes b (β.flip - β) := by
    refine (form.flip.sub form).vanishes (lt_of_le_of_lt (b := K ^ 2 * (K ^ 3 * L) ^ 4)
      (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) (by linarith [M.slack_mul_grain_lt_card V 14 28]))
    calc _ ≤ (K ^ 3 * L * 𝔼 t, weight f t (β t)) ^ 4 * (β.flip - β).ker.index :=
          le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ (heavy β rfl))
      _ ≤ _ := by
        rw [mul_pow, mul_assoc]
        exact mul_le_of_le_one_right (by positivity) (nearly_symmetric bounded β)
  -- Step 3: a phase with this polar form correlates with `f`.
  obtain ⟨β', symmetric, agree⟩ := exists_symmetric symmetric
  obtain ⟨χ, phase, correlates⟩ := exists_correlating_phase bounded β' symmetric
  have correlates : 1 ≤ K ^ 3 * L * ‖𝔼 x, f x * conj (χ x)‖ ^ 2 :=
    (heavy β' (onCore_eq_iff.2 agree)).trans (mul_le_mul_of_nonneg_left correlates (by positivity))
  -- By Lemma 14.4, the phase is invariant.
  obtain ⟨g, hg, e⟩ := form
  refine ⟨χ, ⟨⟨_, phase⟩, _, invariant_of_correlation deep hf bounded phase (invariant_core b) support hg
    (fun x hx y hy => (agree x hx y hy).trans (e x hx y hy)) (M.card_sq_le_of_mean _ correlates),
    fun x hx => (ite_eq_left hx).symm⟩, fun zero => ?_⟩
  exact correlates.not_gt (by simp [zero])

end PolynomialFactoring.Coloring
