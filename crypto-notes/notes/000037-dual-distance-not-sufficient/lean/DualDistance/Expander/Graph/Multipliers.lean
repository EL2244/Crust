import DualDistance.Expander.Graph.Size
import DualDistance.Interpolation
import Shared.Algebra.Codes.ReedSolomon

/-!
# The multipliers on the sites

Proposition 6.1(a) and (b). Over the subfield `F` with `r²` elements, the neighbours of a hub form a plane. A scalar
from `F` commutes with `τ²` and is raised to the power `r` when it passes `τ`, so `τ X` splits as `J(X) + J'(X)`, and
Proposition 4.2 applies. It gives functions that take any values over one position and have degree less than `16 r`
along every line of these planes. We take for `𝓜` all functions of such low degree, where the paper takes the span of
the ones it has found.
-/

noncomputable section
namespace DualDistance.Skew
open Finset LinearCode Site

variable (F K : Type) {r : ℕ} [Field F] [Field K] [Fintype K] [hK : QuarticField K r] [Algebra F K] (m : ℕ)

/-- The functions on the sites that have degree less than `16 r` along every line over `F` around a hub. -/
def multipliers : LinearCode F (Site K m) where
  carrier := {β | ∀ (g : Site K m) (θ t : K), (fun c : F => β (g * move θ (c • t))) ∈ reedSolomon (id : F → F) (16 * r)}
  zero_mem' _ _ _ := Submodule.zero_mem _
  add_mem' h h' g θ t := Submodule.add_mem _ (h g θ t) (h' g θ t)
  smul_mem' c _ h g θ t := Submodule.smul_mem _ c (h g θ t)

/-- The part of `τ X` that acts on the powers of `τ` with the parity `e`. -/
def part (e : ℕ) : Block K →+ Mat m K where
  toFun X := .of fun p p' => if p'.1 % 2 = e then term K m 1 X p p' else 0
  map_zero' := by ext; simp
  map_add' X X' := by
    ext p p'
    simp only [map_add, Matrix.of_apply, Matrix.add_apply]
    split_ifs <;> simp

variable {F K m}

theorem part_apply (e : ℕ) (X : Block K) (p p' : Index m) :
    part K m e X p p' = if p'.1 % 2 = e then term K m 1 X p p' else 0 := rfl

theorem part_add_part (X : Block K) : part K m 0 X + part K m 1 X = term K m 1 X := by
  ext p p'
  rcases Nat.mod_two_eq_zero_or_one p'.1 with h | h <;> simp [part_apply, h]

/-- Each part changes the parity of the degree. -/
theorem part_mul_part (e e' : ℕ) (X X' : Block K) (p p' : Index m) :
    (part K m e X * part K m e' X') p p' =
      if (p'.1 + 1) % 2 = e ∧ p'.1 % 2 = e' then (term K m 1 X * term K m 1 X') p p' else 0 := by
  rw [Matrix.mul_apply, Matrix.mul_apply, ← sum_const_zero (s := (univ : Finset (Index m))), ← sum_ite_irrel]
  refine sum_congr rfl fun l _ => ?_
  rw [part_apply, part_apply, term_apply 1 X' l]
  split_ifs <;> first | omega | simp

theorem part_mul_part_self (e : ℕ) (X X' : Block K) : part K m e X * part K m e X' = 0 := by
  ext p p'
  rw [part_mul_part, ite_eq_right (by omega), Matrix.zero_apply]

variable [Fintype F] [hF : SquareField F r]

/-- One part is linear over `F`, and the other raises scalars to the power `r`. -/
theorem part_smul (e : ℕ) (c : F) (X : Block K) : part K m e (c • X) = c ^ r ^ e • part K m e X := by
  ext p p'
  simp only [part_apply, term_apply, Matrix.smul_apply, smul_ite, smul_zero]
  refine if_ctx_congr Iff.rfl (fun parity => if_congr Iff.rfl ?_ rfl) fun _ => rfl
  rw [twist_apply, twist_apply, smul_pow]
  congr 1
  rw [← Nat.div_add_mod p'.1 2, pow_add, pow_mul c, pow_mul r, SquareField.pow_sq_pow, parity]

variable (F K m) in
/-- The two parts of `τ X` have the form that Proposition 4.2 requires. -/
def steps : Steps F r (Block K) (Mat m K) where
  J := part K m 0
  J' := part K m 1
  J_smul c X := by rw [part_smul, pow_zero, pow_one]
  J'_smul c X := by rw [part_smul, pow_one]
  J_mul_J := part_mul_part_self 0
  J'_mul_J' := part_mul_part_self 1

theorem part_mul_part_rankOne (e e' : ℕ) (θ t : K) :
    part K m e (t • rankOne r θ) * part K m e' (t • rankOne r θ) = 0 := by
  ext p p'
  rw [part_mul_part, term_rankOne_mul_self, Matrix.zero_apply, ite_self]

theorem isDirection (θ : K) {t : K} (ht : t ≠ 0) : (steps F K m).IsDirection (t • rankOne r θ) :=
  ⟨fun zero => ht (by simpa [rankOne] using congrFun₂ zero 0 1), part_mul_part_rankOne 0 1 θ t⟩

/-- In the direction `t X_θ`, the matrices `σ` are moves, and do not depend on `w`. -/
theorem σ_eq_move (θ t : K) (c w : F) : (steps F K m).σ (t • rankOne r θ) c w = mat (move θ (c • t)) := by
  rw [Steps.σ, ← Steps.J_smul, ← Steps.J'_smul, mat_move, a_mul_b_mul_a, smul_assoc, ← part_add_part]
  simp only [steps, part_mul_part_rankOne, smul_zero, add_zero, add_assoc]

omit hK in
theorem finrank_eq_of_card {V : Type} [AddCommGroup V] [Module F V] [Finite V] {d : ℕ} (h : Nat.card V = (r ^ 2) ^ d) :
    Module.finrank F V = d := by
  rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card, ← hF.card_eq] at h
  exact Nat.pow_right_injective Fintype.one_lt_card h

variable [NeZero m]

/-- **Proposition 6.1(b).** The multipliers take all possible values on the sites over any one position. -/
theorem exists_multiplier (hr : 16 ≤ r) (X : Block K) (φ : Site K m → F) :
    ∃ β ∈ multipliers F K m, ∀ g, position g = X → β g = φ g := by
  obtain ⟨f, values, light⟩ := (steps F K m).interpolate (Function.extend mat φ 0)
  refine ⟨fun g => f (mat g) (position g - X), fun g θ t => ?_, fun g hg => ?_⟩
  · obtain rfl | ht := eq_or_ne t 0
    · simpa using eval_mem_reedSolomon (α := (id : F → F)) (k := 16 * r) (p := .C (f (mat g) (position g - X)))
        (by rw [Polynomial.natDegree_C]; omega)
    obtain ⟨P, degree, hP⟩ := Curve.exists_polynomial (c := r * (15 * (r + 1)))
      (f := fun c : F => f (mat (g * move θ (c • t))) (position (g * move θ (c • t)) - X)) <| by
        have := light (mat g) (position g - X) _ (isDirection θ ht)
        simp only [finrank_eq_of_card (F := F) (d := 8) ((card_block (K := K)).trans (by ring)), σ_eq_move] at this
        simp only [map_mul, position_mul_move, add_sub_right_comm, smul_assoc]
        exact Filtration.mono _ this (by push_cast; linarith)
    rw [Nat.mul_div_cancel_left _ (by omega)] at degree
    simpa only [hP, id] using eval_mem_reedSolomon (α := (id : F → F)) (by omega : P.natDegree < 16 * r)
  · simp only [hg, sub_self, values, mat_injective.extend_apply]

omit [Fintype F] hF [NeZero m] in
/-- A multiplier that vanishes at `16 r` points of a line vanishes on the line. -/
theorem eq_zero_on_line {β : Site K m → F} (hβ : β ∈ multipliers F K m) {Z : Finset F} (side : #Z = 16 * r)
    {g : Site K m} {θ t₀ t : K} (zero : ∀ c ∈ Z, β (g * move θ (t₀ + c • t)) = 0) (c : F) :
    β (g * move θ (t₀ + c • t)) = 0 := by
  simp only [move_add, ← mul_assoc] at zero ⊢
  exact congrFun (eq_zero_of_mem_reedSolomon Function.injective_id (hβ (g * move θ t₀) θ t) side.ge zero) c

omit [Fintype F] hF [NeZero m] in
/-- A multiplier that vanishes on a grid of side `16 r` vanishes on the plane. -/
theorem eq_zero_on_plane {β : Site K m → F} (hβ : β ∈ multipliers F K m) {Z : Finset F} (side : #Z = 16 * r)
    (g : Site K m) (θ t t' : K) (zero : ∀ c ∈ Z, ∀ c' ∈ Z, β (g * move θ (c • t + c' • t')) = 0) (c c' : F) :
    β (g * move θ (c • t + c' • t')) = 0 := by
  rw [add_comm]
  refine eq_zero_on_line hβ side (fun c hc => ?_) c
  rw [add_comm]
  exact eq_zero_on_line hβ side (zero c hc) c'

/-- **Proposition 6.1(a).** Around any hub, the multipliers span at most `256 r²` dimensions. -/
theorem dimOn_multipliers_le (hr : 16 ≤ r) (v : Hub K m) :
    dimOn (multipliers F K m) ((graph K m).sites v) ≤ 256 * r ^ 2 := by
  obtain ⟨g, θ, rfl⟩ := exists_hub_eq v
  have room : 16 * r ≤ #(univ : Finset F) := by rw [card_univ, hF.card_eq, sq]; exact Nat.mul_le_mul_right r hr
  obtain ⟨Z, -, side⟩ := exists_subset_card_eq room
  have plane : Module.finrank F K = 2 := finrank_eq_of_card (by rw [Nat.card_eq_fintype_card, hK.card_eq, ← pow_mul])
  have axes := Module.finBasisOfFinrankEq F K plane
  let point (c : F × F) : Site K m := g * move θ (c.1 • axes 0 + c.2 • axes 1)
  calc dimOn (multipliers F K m) ((graph K m).sites (hub g θ))
      ≤ #((Z ×ˢ Z).image point) := by
        rw [sites_hub]
        refine dimOn_le_card fun β hβ zero => forall_mem_image.2 fun t _ => ?_
        rw [← axes.sum_repr t, Fin.sum_univ_two]
        exact eq_zero_on_plane hβ side g θ (axes 0) (axes 1)
          (fun c hc c' hc' => zero (point (c, c')) (mem_image_of_mem point (mem_product.2 ⟨hc, hc'⟩))) _ _
    _ ≤ #(Z ×ˢ Z) := card_image_le
    _ = 256 * r ^ 2 := by rw [card_product, side]; ring

end DualDistance.Skew
