import Tanner.Twists.Classes

/-!
# The link: points and lines in the plane

The left `U`-cosets inside one left `H`-coset form the incidence graph of the points and the nonvertical lines of `F²`.
An edge `(s, x, y)` is a point `(x, y)` with the line of slope `s` through it. Two points lie on at most one line, so a
function of the point and a function of the line have correlation at most `1 / √q`. Deleting a fraction `θ` of the edges
at each vertex raises this bound to `λ = (1 / √q + θ) / (1 - θ)`.
-/

noncomputable section

namespace Tanner.Twists
open Finset Classical

variable {F : Type} [Field F] {θ : ℝ}

/-- The sum of this quantity over the values of two functions is `2 ⟨a, b⟩ - l (‖a‖² + ‖b‖²)`. -/
def surplus (l a b : ℝ) : ℝ := 2 * (a * b) - l * (a * a + b * b)

/-- Turn the line about the point. -/
def turn (e : F × F × F) (t : F) : F × F × F := (e.1 + t, e.2)

/-- Slide the point along the line. -/
def slide (e : F × F × F) (t : F) : F × F × F := (e.1, e.2.1 + t, e.2.2 + e.1 * t)

theorem equivalence_turn : Equivalence (Along (turn (F := F))) :=
  equivalence_along (fun _ => by simp [turn]) fun _ _ _ => by simp [turn, add_assoc]

theorem equivalence_slide : Equivalence (Along (slide (F := F))) :=
  equivalence_along (fun _ => by simp [slide]) fun _ _ _ => by simp [slide, add_assoc, mul_add]

variable [Fintype F]

/-- A line is determined by its heights over two different places. -/
theorem sum_over_lines {x x' : F} (ne : x ≠ x') (α β : F → ℝ) :
    ∑ L : F × F, α (L.2 + L.1 * x) * β (L.2 + L.1 * x') = (∑ y, α y) * ∑ y, β y := by
  have injective : Function.Injective fun L : F × F => (L.2 + L.1 * x, L.2 + L.1 * x') := fun L L' h => by
    obtain ⟨first, second⟩ := Prod.mk.inj h
    have slope : L.1 = L'.1 := mul_right_cancel₀ (sub_ne_zero.2 ne) (by linear_combination first - second)
    exact Prod.ext slope (by linear_combination first - x * slope)
  rw [sum_mul_sum, ← Fintype.sum_prod_type fun p : F × F => α p.1 * β p.2]
  exact Fintype.sum_bijective _ (Finite.injective_iff_bijective.1 injective) _ _ fun _ => rfl

/-- The values of a function of mean zero at two points of a random line are negatively correlated. -/
theorem sum_sq_over_lines (α : F → F → ℝ) (mean : ∑ x, ∑ y, α x y = 0) :
    ∑ L : F × F, ((∑ x, α x (L.2 + L.1 * x)) ^ 2 - ∑ x, α x (L.2 + L.1 * x) ^ 2) ≤ 0 := by
  have pairs : ∀ g : F → ℝ, (∑ x, g x) ^ 2 - ∑ x, g x ^ 2 = ∑ x, ∑ x' ∈ univ.erase x, g x * g x' := fun g => by
    simp only [sum_erase_eq_sub (mem_univ _), sum_sub_distrib, pow_two, sum_mul_sum]
  calc _ = ∑ x, ∑ x' ∈ univ.erase x, (∑ y, α x y) * ∑ y, α x' y := by
        simp only [pairs]
        refine sum_comm.trans (sum_congr rfl fun x _ => sum_comm.trans (sum_congr rfl fun x' ne => ?_))
        exact sum_over_lines (ne_of_mem_erase ne).symm (α x) (α x')
    _ ≤ 0 := by
        rw [← pairs fun x => ∑ y, α x y, mean]
        linarith [sum_nonneg fun x (_ : x ∈ univ) => sq_nonneg (∑ y, α x y)]

/-- **The incidence graph has second singular value `√q`.** -/
theorem whole_link {A B : F × F × F → ℝ} (hA : A ∈ constantOn (Along turn)) (hB : B ∈ constantOn (Along slide))
    (mean : ∑ e, A e = 0) : ∑ e, surplus (√(Fintype.card F))⁻¹ (A e) (B e) ≤ 0 := by
  have positive : (0 : ℝ) < Fintype.card F := Nat.cast_pos.2 Fintype.card_pos
  have root := Real.sqrt_pos.2 positive
  have square := Real.mul_self_sqrt positive.le
  generalize √(Fintype.card F) = ρ at root square
  obtain ⟨α, hα⟩ : ∃ α : F → F → ℝ, ∀ e, A e = α e.2.1 e.2.2 :=
    ⟨fun x y => A (0, x, y), fun e => hA _ _ ⟨-e.1, by simp [turn]⟩⟩
  -- Sum over the lines, and over the points on each.
  let byLines : (F × F) × F ≃ F × F × F :=
    ⟨fun p => (p.1.1, p.2, p.1.2 + p.1.1 * p.2), fun e => ((e.1, e.2.2 - e.1 * e.2.1), e.2.1), fun _ => by simp,
      fun _ => by simp⟩
  have oneLine : ∀ (a : F → ℝ) (b : ℝ), ρ * ∑ x, surplus ρ⁻¹ (a x) b ≤ (∑ x, a x) ^ 2 - ∑ x, a x ^ 2 := fun a b => by
    simp only [surplus, sum_sub_distrib, ← mul_sum, sum_add_distrib]
    rw [mul_sub, mul_inv_cancel_left₀ root.ne', ← sum_mul, sum_const, card_univ, nsmul_eq_mul, ← square]
    simp only [pow_two]
    linarith [mul_self_nonneg (∑ x, a x - ρ * b)]
  have mean : ∑ x, ∑ y, α x y = 0 := by
    simp only [hα, Fintype.sum_prod_type, sum_const, card_univ, nsmul_eq_mul] at mean
    exact (mul_eq_zero.1 mean).resolve_left positive.ne'
  refine le_of_mul_le_mul_left ?_ root
  rw [← byLines.sum_comp, Fintype.sum_prod_type, mul_sum, mul_zero]
  refine (sum_le_sum fun L _ => ?_).trans (sum_sq_over_lines α mean)
  have constant : ∀ x, B (byLines (L, x)) = B (L.1, 0, L.2) := fun x => (hB _ _ ⟨x, by simp [slide, byLines]⟩).symm
  simp only [constant, hα]
  exact oneLine _ _

variable (F) in
/-- The paper's `λ`. -/
def linkBound (θ : ℝ) : ℝ := ((√(Fintype.card F))⁻¹ + θ) / (1 - θ)

omit [Field F] in
theorem linkBound_nonneg (h₀ : 0 ≤ θ) (h₁ : θ < 1) : 0 ≤ linkBound F θ :=
  div_nonneg (by positivity) (by linarith)

omit [Field F] in
theorem linkBound_le (hq : 256 ≤ Fintype.card F) (hθ : θ ≤ 1 / 100) : linkBound F θ ≤ 1 / 8 := by
  have root : 16 ≤ √(Fintype.card F) := Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast hq)
  have := inv_anti₀ (by norm_num) root
  rw [linkBound, div_le_iff₀ (by linarith)]
  linarith

/-- **The link of a saturated set.** On a set `S` of edges that nearly fills every vertex that it meets, a function of
the point and a function of the line have correlation at most `λ`, after a constant is subtracted from both. -/
theorem link_correlation (h₀ : 0 ≤ θ) (h₁ : θ < 1) {S : Set (F × F × F)} (nonempty : S.Nonempty)
    (points : NearlyFills (Along turn) θ S) (lines : NearlyFills (Along slide) θ S) {a b : F × F × F → ℝ}
    (ha : ∀ e ∈ S, ∀ e' ∈ S, Along turn e e' → a e = a e') (hb : ∀ e ∈ S, ∀ e' ∈ S, Along slide e e' → b e = b e') :
    ∃ c, ∑ e with e ∈ S, surplus (linkBound F θ) (a e - c) (b e - c) ≤ 0 := by
  -- Extend both functions to all edges, where the bound for the whole link applies.
  obtain ⟨c, mean⟩ := exists_sum_extend_eq_zero equivalence_turn nonempty a
  have whole := whole_link (extend_mem equivalence_turn S _) (extend_mem equivalence_slide S fun e => b e - c) mean
  have outsideA := points.sum_outside_le equivalence_turn fun e => a e - c
  have outsideB := lines.sum_outside_le equivalence_slide fun e => b e - c
  have onA : ∀ e ∈ S, extend (Along turn) S (fun e => a e - c) e = a e - c := fun _ =>
    extend_of_mem equivalence_turn fun e he e' he' h => by rw [ha e he e' he' h]
  have onB : ∀ e ∈ S, extend (Along slide) S (fun e => b e - c) e = b e - c := fun _ =>
    extend_of_mem equivalence_slide fun e he e' he' h => by rw [hb e he e' he' h]
  generalize extend (Along turn) S (fun e => a e - c) = A at whole outsideA onA
  generalize extend (Along slide) S (fun e => b e - c) = B at whole outsideB onB
  have nonneg := linkBound_nonneg (F := F) h₀ h₁
  rw [show (√(Fintype.card F))⁻¹ = linkBound F θ * (1 - θ) - θ by
    rw [linkBound, div_mul_cancel₀ _ (sub_pos.2 h₁).ne', add_sub_cancel_right]] at whole
  generalize linkBound F θ = l at whole nonneg
  -- The edges outside S contribute little.
  have pointwise : ∀ e, (if e ∈ S then surplus l (a e - c) (b e - c) else 0) ≤ surplus (l * (1 - θ) - θ) (A e) (B e) +
      (1 + l) * ((1 - ind S e) * A e ^ 2 - θ * A e ^ 2 + ((1 - ind S e) * B e ^ 2 - θ * B e ^ 2)) := fun e => by
    simp only [surplus, ind, Set.indicator_apply]
    split_ifs with he
    · rw [onA e he, onB e he]
      exact le_of_eq (by ring)
    · linarith [sq_nonneg (A e + B e)]
  refine ⟨c, (sum_filter _ _).trans_le ((sum_le_sum fun e _ => pointwise e).trans ?_)⟩
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
  exact add_nonpos whole (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))

end Tanner.Twists
