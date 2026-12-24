import PolynomialFactoring.Mixing.Squaring
import PolynomialFactoring.Mixing.Flat

/-!
# No projection of intermediate dimension (Steps 2 and 3 of Proposition 11.4)

An invariant projection of dimension at least `n ^ (1/3)` is quasirandom once it is rescaled, so it has a correlated
quadruple of rank three. If the dimension is also at most `n ^ (2/3)`, it has none. In place of the spectral argument of
the paper's Step 2, the bound on the average over pairs is applied directly to the first pair, which is generic.
-/

noncomputable section

namespace PolynomialFactoring.Coloring

open Classical Finset

variable {Ω : Type} [Fintype Ω] {M : Coloring Ω} {E : Ω → Ω → ℝ} {d e : ℝ}

local notation "ν" => grain Ω
local notation "K" => slack Ω

/-- A quadruple of rank three has a small fourfold sum, because the last two entries range over a matching. -/
theorem fourfold_sq_le (flat : IsFlat E d e) (hE : M.Invariant () fun p : Ω × Ω => E p.1 p.2) {p q : Ω × Ω}
    (two : M.rank p = 2) (one : M.rk q p = 1) (third : M.Determines (p, q.2) q.1) (fourth : M.Determines (p, q.1) q.2) :
    fourfold E p q ^ 2 * size Ω ^ 2 ≤ K ^ 2 * d * (d ^ 4 + size Ω * e ^ 4) := by
  have := M.slack_pos
  have := M.size_pos
  have : 0 ≤ d := (flat.diagonal_nonneg p.1).trans (flat.diagonal_le p.1)
  have sums : M.Invariant () fun i : (Ω × Ω) × Ω × Ω => fourfold E i.1 i.2 := by
    simp only [fourfold]
    invariant
  have energy : M.Invariant () fun p : Ω × Ω => ∑ q, fourfold E p q ^ 2 := by invariant
  have markov := (energy.markov (S := univ) (by invariant) (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    (mem_univ p)).trans (mul_le_mul_of_nonneg_left flat.sum_fourfold_sq_le M.slack_pos.le)
  have large := (invariant_tp (M := M) q p).pow_rk_le (M.self_mem_tp q p)
  have latin : M.Invariant p fun q : Ω × Ω => M.Determines (p, q.2) q.1 ∧ M.Determines (p, q.1) q.2 := by invariant
  have matching := flat.sum_matching_sq_le p (T := M.tp q p) ?first ?second
  case first =>
    rintro ⟨u, v⟩ h ⟨_, v'⟩ h' ⟨⟩
    exact congrArg (u, ·) (((latin (mem_tp.1 h)).mp ⟨third, fourth⟩).2.eq (by
      rearrange (mem_tp.1 h).symm.trans (mem_tp.1 h')))
  case second =>
    rintro ⟨u, v⟩ h ⟨u', _⟩ h' ⟨⟩
    exact congrArg (·, v) (((latin (mem_tp.1 h)).mp ⟨third, fourth⟩).1.eq (by
      rearrange (mem_tp.1 h).symm.trans (mem_tp.1 h')))
  have constant : M.Invariant p fun q : Ω × Ω => fourfold E p q := by invariant
  rw [← sum_congr rfl fun q' (h : q' ∈ M.tp q p) => constant (mem_tp.1 h), sum_const, nsmul_eq_mul] at matching
  rw [show M.rk p () = 2 from two] at markov
  rw [one] at large
  have cancel : fourfold E p q ^ 2 * #(M.tp q p) ≤ (∑ q, fourfold E p q ^ 2) * d :=
    le_of_mul_le_mul_right (by linarith only [matching]) (Nat.cast_pos.2 (card_pos.2 ⟨q, M.self_mem_tp q p⟩))
  refine le_of_mul_le_mul_right ?_ M.size_pos
  linarith only [mul_le_mul_of_nonneg_left large (by positivity : 0 ≤ fourfold E p q ^ 2 * size Ω ^ 2),
    mul_le_mul_of_nonneg_left cancel (by positivity : 0 ≤ K * size Ω ^ 2),
    mul_le_mul_of_nonneg_left markov (by positivity : 0 ≤ K * d)]

variable (Ω d e) in
/-- What is known of the diagonal entry `d` and the largest other entry `e` of a projection whose dimension `n * d` is
between about `n ^ (1/3)` and `n ^ (2/3)`. -/
structure IsIntermediate : Prop where
  pos : 0 < e
  nonneg : 0 ≤ d
  le_one : d ≤ 1
  /-- The upper bound on the dimension. -/
  upper : grain Ω ^ 19 * d ≤ 1
  /-- The squares in a row add up to `d`, and the diagonal gives at most half of that. -/
  off : d ≤ 2 * grain Ω ^ 60 * e ^ 2
  /-- So the lower bound on the dimension is one on `e`. -/
  lower : 1 ≤ 2 * grain Ω ^ 100 * e ^ 2

/-- On a class, the diagonal of an invariant projection is constant, so the trace gives its size. -/
theorem exists_isIntermediate {o : Ω} (one : M.rank o = 1) (hE : M.Invariant () fun p : Ω × Ω => E p.1 p.2)
    (gram : ∀ x y, ∑ i, E x i * E y i = E x y) (support : ∀ x y, x ∉ M.tp o () → E x y = 0)
    (lower : ν ^ 20 ≤ ∑ x, E x x) (upper : ∑ x, E x x ≤ ν ^ 40) :
    ∃ d e y u, IsFlat E d e ∧ IsIntermediate Ω d e ∧ y ≠ u ∧ |E y u| = e := by
  have pos := pow_pos M.grain_pos
  have diagonal : M.Invariant () fun x => E x x := by invariant
  obtain ⟨⟨y₀, u₀⟩, -, largest⟩ := exists_max_image univ (fun p : Ω × Ω => if p.1 = p.2 then 0 else |E p.1 p.2|)
    ⟨(o, o), mem_univ _⟩
  obtain ⟨d, hd⟩ : ∃ d, E o o = d := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, (if y₀ = u₀ then 0 else |E y₀ u₀|) = e := ⟨_, rfl⟩
  have nonneg : 0 ≤ d := hd ▸ gram o o ▸ sum_nonneg fun _ _ => mul_self_nonneg _
  have flat : IsFlat E d e :=
    ⟨gram, fun x => by rw [diagonal.eq_ite (fun x => support x x) x, hd]; split_ifs; exacts [le_rfl, nonneg],
      fun x y ne => ((ite_eq_right ne).symm.trans_le (largest (x, y) (mem_univ _))).trans_eq he⟩
  rw [diagonal.sum_eq_card_mul fun x => support x x, hd] at upper lower
  have above : ν ^ 19 * d ≤ 1 := le_of_mul_le_mul_right
    (by linarith only [upper, mul_le_mul_of_nonneg_right (grain_pow_le_card_tp one) nonneg]) (pos 40)
  have below : 1 ≤ ν ^ 40 * d := le_of_mul_le_mul_right
    (by linarith only [lower, mul_le_mul_of_nonneg_right ((card_le_size (M.tp o ())).trans_eq (size_eq Ω)) nonneg])
    (pos 20)
  have half : d ≤ 1 / 2 := by linarith only [above, mul_le_mul_of_nonneg_right (M.mul_grain_pow_le 0 19) nonneg]
  have off := flat.diagonal_le_off hd half
  rw [size_eq] at off
  have scale : 1 ≤ 2 * ν ^ 100 * e ^ 2 := by linarith only [below, mul_le_mul_of_nonneg_left off (pos 40).le]
  have nonzero : e ≠ 0 := by rintro rfl; linarith only [scale]
  have distinct : y₀ ≠ u₀ := fun h => nonzero (he.symm.trans (ite_eq_left h))
  rw [ite_eq_right distinct] at he
  exact ⟨d, e, y₀, u₀, flat,
    ⟨((abs_nonneg _).trans_eq he).lt_of_ne' nonzero, nonneg, by linarith only [half], above, off, scale⟩, distinct, he⟩

/-- Because the dimension is not too small, the rescaled matrix is quasirandom. -/
theorem IsIntermediate.quasirandom (h : IsIntermediate Ω d e) (flat : IsFlat E d e)
    (hE : M.Invariant () fun p : Ω × Ω => E p.1 p.2) : M.Quasirandom (rescaled E e) where
  invariant := by
    simp only [rescaled]
    invariant
  abs_le x y := by
    unfold rescaled
    split_ifs with same
    · simp
    · rw [abs_div, abs_of_pos h.pos, div_le_one h.pos]
      exact flat.off_le x y same
  abs_comm x y := congrArg _ (if_congr eq_comm rfl (by rw [flat.symm]))
  norm_le f bounded := by
    refine le_of_mul_le_mul_right ((flat.norm_rescaled_le h.pos h.le_one bounded).trans ?_) (pow_pos h.pos 2)
    rw [size_eq]
    linarith only [mul_le_mul_of_nonneg_left h.lower (pow_pos M.grain_pos 60).le, pow_pos M.grain_pos 60,
      mul_le_mul_of_nonneg_right (M.mul_grain_pow_le 160 161) (sq_nonneg e)]

variable (M) in
include M in
/-- The arithmetic of the next theorem. `T` is a fourfold sum of the projection, and `S` is that of the rescaled
matrix, which comes to about `n ^ (5/6)` or less. -/
private theorem bias_small {S T : ℝ} (h : IsIntermediate Ω d e)
    (hT : T ^ 2 * size Ω ^ 2 ≤ K ^ 2 * d * (d ^ 4 + size Ω * e ^ 4))
    (hS : S * e ^ 4 ≤ |T| + 4 * (d * e * (d * e))) : S ≤ ν ^ 57 := by
  obtain ⟨pos, nonneg, -, upper, off, scale⟩ := h
  rw [size_eq] at hT
  have := M.grain_pos
  have absorb (i j : ℕ) {x : ℝ} (hx : 0 ≤ x) (h : i < j) : 0 ≤ ν ^ i * x ∧ 1000 * ν ^ i * x ≤ ν ^ j * x :=
    ⟨by positivity, mul_le_mul_of_nonneg_right (M.mul_grain_pow_le i j) hx⟩
  have square : d ^ 2 ≤ 2 * ν ^ 41 * e ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_left off nonneg,
      mul_le_mul_of_nonneg_left upper (by positivity : 0 ≤ 2 * ν ^ 41 * e ^ 2)]
  have fifth : d * (d ^ 4 + ν ^ 60 * e ^ 4) ≤ ν ^ 223 * e ^ 8 := by
    have cube := mul_le_mul square (pow_le_pow_left₀ nonneg off 3) (by positivity) (by positivity)
    have linear := mul_le_mul_of_nonneg_left (mul_le_mul off scale zero_le_one (by positivity))
      (by positivity : 0 ≤ ν ^ 60 * e ^ 4)
    obtain ⟨h₁, h₂⟩ := absorb 221 223 (pow_pos pos 8).le (by omega)
    obtain ⟨-, h₃⟩ := absorb 220 223 (pow_pos pos 8).le (by omega)
    linarith only [cube, linear, h₁, h₂, h₃]
  have root : |T| ≤ ν ^ 52 * e ^ 4 := by
    refine abs_le_of_sq_le_sq (le_of_mul_le_mul_right ?_ (pow_pos this 120)) (by positivity)
    linarith only [hT, mul_le_mul (M.slack_pow_le_grain 2) fifth (by positivity) this.le]
  obtain ⟨h₁, h₂⟩ := absorb 52 57 (pow_pos pos 4).le (by omega)
  obtain ⟨-, h₃⟩ := absorb 41 57 (pow_pos pos 4).le (by omega)
  exact le_of_mul_le_mul_right (by linarith only [hS, root, mul_le_mul_of_nonneg_left square (sq_nonneg e), h₁, h₂, h₃])
    (pow_pos pos 4)

/-- Because the dimension is not too large, no quadruple of rank three is correlated. -/
theorem IsIntermediate.not_correlated (h : IsIntermediate Ω d e) (flat : IsFlat E d e)
    (hE : M.Invariant () fun p : Ω × Ω => E p.1 p.2) {u₁ u₂ u₃ u₄ : Ω} (three : 3 ≤ M.rank ((u₁, u₂), u₃, u₄)) :
    ¬ Correlated (rescaled E e) (u₁, u₂) (u₃, u₄) := by
  intro correlated
  obtain ⟨_, _, _, _⟩ := (h.quasirandom flat hE).determines_fourth (M.one_lt_of_correlated correlated)
  have two : M.rank (u₁, u₂) = 2 := by
    ranks only [three, M.rk_point_le u₃ (u₁, u₂), M.rk_point_le u₁ u₂, M.rk_point_le u₂ ()]
  have first : u₁ ≠ u₂ := by rintro rfl; ranks only [two, M.rk_point_le u₁ ()]
  have second : u₃ ≠ u₄ := by rintro rfl; ranks only [three, M.rk_point_le u₃ (), M.rk_point_le u₁ u₃]
  have small := fourfold_sq_le flat hE (q := (u₃, u₄)) two (by ranks only [two, three, M.rk_point_le u₃ (u₁, u₂)])
    (by determined) (by determined)
  exact LT.lt.not_ge correlated
    (M.abs_mean_le 3 57 rfl (M.bias_small h small (flat.fourfold_rescaled_le h.pos first second)))

/-- An invariant projection on a class of points has dimension less than `n ^ (1/3)` or more than `n ^ (2/3)`. -/
theorem trace_gap (deep : 2 * rounds Ω ≤ M.depth + 10) {o : Ω} (one : M.rank o = 1)
    (hE : M.Invariant () fun p : Ω × Ω => E p.1 p.2) (gram : ∀ x y, ∑ i, E x i * E y i = E x y)
    (support : ∀ x y, x ∉ M.tp o () → E x y = 0) (upper : ∑ x, E x x ≤ ν ^ 40) : ∑ x, E x x < ν ^ 20 := by
  refine lt_of_not_ge fun lower => ?_
  obtain ⟨d, e, y, u, flat, h, distinct, largest⟩ := exists_isIntermediate one hE gram support lower upper
  -- The largest entry belongs to two distinct points of the class, and these are independent.
  have inside {x x' : Ω} (entry : |E x x'| = e) : M.Same (o, ()) (x, ()) :=
    mem_tp.1 (by_contra fun outside => h.pos.ne' (by rw [← entry, support x x' outside, abs_zero]))
  have first := (inside largest).rk_eq.symm.trans one
  have second := ((inside largest).symm.trans (inside (flat.symm y u ▸ largest))).rk_eq_one first distinct
  obtain ⟨⟨_, _⟩, ⟨_, _⟩, correlated, three⟩ := (h.quasirandom flat hE).exists_correlated deep (y₀ := y) (u₀ := u)
    (by ranks only [first, second])
    (by rw [rescaled, ite_eq_right distinct, abs_div, largest, abs_of_pos h.pos, div_self h.pos.ne'])
  exact h.not_correlated flat hE three correlated

end PolynomialFactoring.Coloring
