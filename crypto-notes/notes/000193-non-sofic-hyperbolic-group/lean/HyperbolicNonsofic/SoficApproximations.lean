import HyperbolicNonsofic.CentralExtension.Relations
import HyperbolicNonsofic.CoverCount
import HyperbolicNonsofic.SoficApproximations.Pairs

/-!
# Section 7: finite quotients and sofic approximations

If permutations nearly satisfy the relations (4.1), and the one that plays `ζ` moves nearly every point, then they give
an approximate cover with nearly all its lamps out. Section 6 says that there is no such thing. Both a finite quotient
in which `ζ` survives and a sofic approximation would supply such permutations.
-/

namespace HyperbolicNonsofic

open Equiv Finset

variable {I : Finset K}

/-- Proposition 7.1 with the permutations applied in the order of the edges, as in the paper. -/
theorem many_fixed_points (hI : IsHalf I) {W : Type} [Fintype W] [DecidableEq W] [Nonempty W] (τ : Perm W)
    (σ : Edge → Perm W) (involution : 200 * disagree (τ ^ 2) 1 ≤ Fintype.card W)
    (central : ∀ e, 200 * disagree (τ * σ e) (σ e * τ) ≤ Fintype.card W)
    (triangle : ∀ g, 200 * disagree (σ (edge g 2) * σ (edge g 1) * σ (edge g 0)) (τ ^ (φ I g).val) ≤ Fintype.card W) :
    Fintype.card W < 200 * #{w | τ w = w} := by
  by_contra few_fixed
  -- Step 1: nearly all the points fall into pairs, which are the sheets of the cover.
  obtain ⟨J, _, _, P, unpaired⟩ := exists_pairing τ
  have size := P.card_unpaired
  -- Step 2: each edge permutes the sheets and crosses some of them.
  choose p β close using fun e => P.exists_movePairs (σ e)
  -- Step 3: over each triangle, at most 5/99 of the lifts fail to close or have their lamp on.
  let errors := openLifts p ∪ lampsOn I p β
  have each (g : G) : 99 * #{j | (g, j) ∈ errors} ≤ 5 * Fintype.card J := by
    have bound := P.card_errors_le (σ <| edge g ·) (p <| edge g ·) (β <| edge g ·) (φ I g)
    rw [filter_congr (q := fun j => (g, j) ∈ errors) fun j _ => by rw [mem_union, mem_openLifts, mem_lampsOn],
      Fin.sum_univ_three] at bound
    have edges (e) : 200 * P.defect (σ e) (movePairs (p e) (β e)) ≤ 3 * Fintype.card W := by
      linarith [close e, central e]
    linarith [edges (edge g 0), edges (edge g 1), edges (edge g 2), triangle g]
  have few_errors : 99 * #errors ≤ 5 * Fintype.card (G × J) :=
    calc 99 * #errors = ∑ g, 99 * #{j | (g, j) ∈ errors} := by rw [card_lifts_eq_sum, mul_sum]
      _ ≤ ∑ _g : G, 5 * Fintype.card J := sum_le_sum fun g _ => each g
      _ = _ := by simp [mul_left_comm]
  -- That is fewer errors than Theorem 6.1 allows.
  have : Nonempty J := Fintype.card_pos_iff.1 (by have := Fintype.card_pos (α := W); omega)
  have : #(openLifts p) ≤ #errors := card_le_card subset_union_left
  have : #(lampsOn I p β) ≤ #errors := card_le_card subset_union_right
  linarith [many_errors hI p β, Fintype.card_pos (α := G × J)]

/-- **Proposition 7.1.** Inverting the permutations reverses the order of the products. -/
theorem approximate_actions : ApproximateActions := fun I hI W _ _ _ τ σ involution central triangle => by
  rw [filter_congr (q := fun w => τ⁻¹ w = w) fun w _ => by rw [Perm.inv_eq_iff_eq, eq_comm]]
  refine many_fixed_points hI τ⁻¹ (fun e => (σ e)⁻¹) ?_ (fun e => ?_) fun g => ?_
  · rwa [inv_pow, ← inv_one, disagree_inv]
  · rw [← mul_inv_rev, ← mul_inv_rev, disagree_inv, disagree_comm]; exact central e
  · rw [mul_assoc, ← mul_inv_rev, ← mul_inv_rev, inv_pow, disagree_inv]; exact triangle g

variable {Γ : Type} [Group Γ] {γ : Edge → Γ} {z : Γ}

/-- **Theorem 1.1(a)**, for any group in which the relations hold. A finite quotient acts on itself, satisfying the
relations exactly. So `z` has a fixed point there, and is trivial. -/
theorem Relations.mem_of_finiteIndex (hI : IsHalf I) (h : Relations I γ z) (H : Subgroup Γ) (finite : H.FiniteIndex) :
    z ∈ H := by
  classical
  let W := Γ ⧸ H.normalCore
  have := Fintype.ofFinite W
  let σ : Γ →* Perm W := (MulAction.toPermHom W W).comp (QuotientGroup.mk' _)
  have exactly {a b : Perm W} (e : a = b) : 200 * disagree a b ≤ Fintype.card W := by simp [e, disagree]
  have fixed := approximate_actions I hI W (σ z) (σ <| γ ·)
    (exactly (by rw [← map_pow, h.involution, map_one]))
    (fun e => exactly (by rw [← map_mul, h.central, map_mul]))
    (fun g => exactly (by rw [← map_mul, ← map_mul, h.triangle, map_pow]))
  obtain ⟨w, hw⟩ : Finset.Nonempty {w | σ z w = w} := card_pos.1 (by omega)
  have : (z : W) * w = w := (mem_filter.1 hw).2
  exact H.normalCore_le ((QuotientGroup.eq_one_iff z).1 (mul_eq_right.1 this))

private theorem three_steps {W : Type} [Fintype W] [DecidableEq W] {a b c d : Perm W} {n : ℕ}
    (h₁ : 600 * disagree a b ≤ n) (h₂ : 600 * disagree b c ≤ n) (h₃ : 600 * disagree c d ≤ n) :
    200 * disagree a d ≤ n := by
  linarith [disagree_triangle a b d, disagree_triangle b c d]

/-- **Theorem 1.1(b)**, for any group in which the relations hold and `z` is not trivial. Each relation follows from at
most three equations of the multiplication table, so a sofic approximation to within 1/600 satisfies it to within
1/200. -/
theorem Relations.not_sofic (hI : IsHalf I) (h : Relations I γ z) (hz : z ≠ 1) : ¬ Sofic Γ := fun sofic => by
  classical
  obtain ⟨F, one, zeta, edges, products⟩ : ∃ F : Finset Γ,
      1 ∈ F ∧ z ∈ F ∧ (∀ g i, γ (edge g i) ∈ F) ∧ ∀ g, γ (edge g 0) * γ (edge g 1) ∈ F :=
    ⟨{1, z} ∪ univ.image (fun x : G × Fin 3 => γ (edge x.1 x.2)) ∪ univ.image fun g => γ (edge g 0) * γ (edge g 1),
      by simp, by simp, fun g i => mem_union_left _ (mem_union_right _ (mem_image.2 ⟨(g, i), mem_univ _, rfl⟩)),
      fun g => mem_union_right _ (mem_image.2 ⟨g, mem_univ _, rfl⟩)⟩
  obtain ⟨n, σ, pos, multiplicative, free⟩ := sofic F (1 / 600) (by norm_num)
  have : Nonempty (Fin n) := ⟨⟨0, pos⟩⟩
  have small {k : ℕ} (hk : (k : ℝ) ≤ 1 / 600 * n) : 600 * k ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin, ← Nat.cast_le (α := ℝ)]; push_cast; linarith
  have mul {a b c} (ha : a ∈ F) (hb : b ∈ F) (e : a * b = c) :
      600 * disagree (σ a * σ b) (σ c) ≤ Fintype.card (Fin n) := e ▸ small (multiplicative a ha b hb)
  have same {a b : Perm (Fin n)} (e : a = b) : 600 * disagree a b ≤ Fintype.card (Fin n) := by simp [e, disagree]
  have unit : 600 * disagree (σ 1) 1 ≤ Fintype.card (Fin n) := by
    rw [← disagree_mul_left _ _ (σ 1), mul_one]; exact mul one one (mul_one 1)
  refine absurd (approximate_actions I hI (Fin n) (σ z) (σ <| γ ·) ?_ ?_ fun g => ?_)
    (by have := small (free z zeta hz); omega)
  · exact three_steps (same (sq _)) (mul zeta zeta (sq z ▸ h.involution)) unit
  · rintro ⟨i, ⟨g⟩⟩
    refine three_steps (mul zeta (edges g i) (h.central _)) ?_ (same rfl)
    rw [disagree_comm]
    exact mul (edges g i) zeta rfl
  · have first := mul (edges g 0) (edges g 1) rfl
    rw [← disagree_mul_right _ _ (σ (γ (edge g 2)))] at first
    have second := mul (products g) (edges g 2) (h.triangle g)
    have third : 600 * disagree (σ (z ^ (φ I g).val)) (σ z ^ (φ I g).val) ≤ Fintype.card (Fin n) := by
      have := (φ I g).val_lt
      interval_cases (φ I g).val
      · simpa only [pow_zero] using unit
      · exact same (by rw [pow_one, pow_one])
    exact three_steps first second third

end HyperbolicNonsofic
