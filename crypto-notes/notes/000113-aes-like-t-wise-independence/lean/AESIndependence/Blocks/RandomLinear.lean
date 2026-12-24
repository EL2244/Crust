import AESIndependence.Blocks.Escape
import AESIndependence.Blocks.Flips

/-!
# A random linear map spreads a block out

Let the block `w` consist of two smaller blocks, and conjugate a group of shears by a random invertible linear map of
`w`. If the target or the source of the shears is one of the smaller blocks, it becomes a random subspace of `w`. A
character escapes only if a given form vanishes on that subspace, or a given vector lies in it.
-/

noncomputable section
namespace AESIndependence
open Equiv Module
open Fintype (card)

variable {V W X Y Z K : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [AddCommGroup W] [AddCommGroup X]
  [Fintype X] [AddCommGroup Y] [AddCommGroup Z] [Fintype Z] [Field K]

/-- A random invertible linear map sends a given vector to a uniform one, zero apart. -/
theorem ex_linear_apply {u : V} (hu : u ≠ 0) (F : V → ℝ) :
    ((unif (linearGroup V)).ex fun g => F (g.1 u)) = (∑ v, F v - F 0) / (card V - 1) := by
  classical
  have : Nontrivial V := ⟨u, 0, hu⟩
  have same (v : V) (hv : v ∈ Finset.univ.erase 0) :
      ((unif (linearGroup V)).ex fun g => F (g.1 v)) = (unif (linearGroup V)).ex fun g => F (g.1 u) := by
    obtain ⟨h, linear, rfl⟩ := exists_linear_apply_eq hu (Finset.ne_of_mem_erase hv)
    exact ex_unif_comp (law_mul_right (⟨h, linear⟩ : linearGroup V)) fun g => F (g.1 u)
  have total : ∑ v, ((unif (linearGroup V)).ex fun g => F (g.1 v)) = ∑ v, F v := by
    simp only [← Law.ex_sum, Equiv.sum_comp _ F, Law.ex_const]
  have zero (g : linearGroup V) : g.1 0 = 0 := map_zero (AddMonoidHom.mk' g.1 g.2)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0), Finset.sum_congr rfl same, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, nsmul_eq_mul,
    Nat.cast_pred Fintype.card_pos] at total
  simp only [zero, Law.ex_const] at total
  rw [eq_div_iff (sub_pos.2 (Nat.one_lt_cast.2 Fintype.one_lt_card)).ne']
  linarith

section
variable [Module (ZMod 2) X] [Module (ZMod 2) Z]

theorem pr_snd_eq_zero {u : X × Z} (hu : u ≠ 0) :
    ((unif (linearGroup (X × Z))).pr fun g => (g.1 u).2 = 0) = (card X - 1) / (card X * card Z - 1) := by
  classical
  rw [Law.pr_eq, ex_linear_apply hu fun v => if v.2 = 0 then 1 else 0, Fintype.sum_prod_type]
  simp

theorem pr_vanishes_on_fst {χ : Character (X × Z)} (hχ : χ ≠ 0) :
    ((unif (linearGroup (X × Z))).pr fun g => ∀ a, χ (g.1 (a, 0)) = 0) = (card Z - 1) / (card X * card Z - 1) := by
  classical
  obtain ⟨u, hu⟩ : ∃ u, χ u ≠ 0 := not_forall.1 fun h => hχ (AddMonoidHom.ext h)
  have : Nontrivial (X × Z) := ⟨u, 0, fun h => hu (by rw [h, map_zero])⟩
  have large : (card X * card Z - 1 : ℝ) ≠ 0 := by
    rw [← Nat.cast_mul, ← Fintype.card_prod]
    exact (sub_pos.2 (Nat.one_lt_cast.2 Fintype.one_lt_card)).ne'
  -- The signs of `χ` on a subspace add up to its size if `χ` vanishes there, and otherwise to zero.
  have signs (g : linearGroup (X × Z)) :
      (card X : ℝ) * (if ∀ a, χ (g.1 (a, 0)) = 0 then 1 else 0) = ∑ a, bitSign (χ (g.1 (a, 0))) := by
    refine .trans ?_ (sum_character (χ.comp ((AddMonoidHom.mk' g.1 g.2).comp (.inl X Z)))).symm
    by_cases h : ∀ a, χ (g.1 (a, 0)) = 0
    · rw [ite_eq_left h, ite_eq_left (AddMonoidHom.ext h), mul_one]
    · rw [ite_eq_right h, ite_eq_right fun e => h (DFunLike.congr_fun e), mul_zero]
  have mean (a : X) (ha : a ∈ Finset.univ.erase 0) :
      ((unif (linearGroup (X × Z))).ex fun g => bitSign (χ (g.1 (a, 0)))) = -1 / (card X * card Z - 1) := by
    rw [ex_linear_apply (fun h => Finset.ne_of_mem_erase ha (congrArg Prod.fst h)) fun v => bitSign (χ v),
      sum_character, ite_eq_right hχ]
    simp
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 (Fintype.card_ne_zero (α := X))) ?_
  have zero (g : linearGroup (X × Z)) : g.1 (0, 0) = 0 := map_zero (AddMonoidHom.mk' g.1 g.2)
  rw [Law.pr_eq, ← Law.ex_const_mul, Law.ex_congr _ signs, Law.ex_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ 0),
    Finset.sum_congr rfl mean, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    nsmul_eq_mul, Nat.cast_pred Fintype.card_pos]
  simp only [zero, map_zero, bitSign_zero, Law.ex_const]
  field_simp
  ring

/-- Every linear map is a sum of maps of rank one. -/
private theorem exists_rank_one [Module (ZMod 2) W] {P : Type} (χ : Character (P → W)) (A : X →+ W) (f : P → X)
    (h : (χ fun v => A (f v)) ≠ 0) : ∃ (φ : Dual (ZMod 2) X) (u : W), (χ fun v => φ (f v) • u) ≠ 0 := by
  by_contra! none
  let b := finBasis (ZMod 2) X
  have split : (fun v => A (f v)) = ∑ i, fun v => b.coord i (f v) • A (b i) := funext fun v => by
    rw [Finset.sum_apply]
    exact (congrArg A (b.sum_repr (f v)).symm).trans
      ((map_sum A _ _).trans (Finset.sum_congr rfl fun _ _ => ZMod.map_smul A _ _))
  exact h (by rw [split, map_sum, Finset.sum_eq_zero fun _ _ => none _ _])

end

private theorem mem_map_iff {G H : Type} [Group G] [Group H] (U : Subgroup G) (φ : G →* H) (h : H) :
    h ∈ U.map φ ↔ ∃ g : U, φ g = h := by simp

/-- A random linear map of `w` spreads out a source inside `w`. -/
theorem spreads_source {y : Block V Y} {w : Block V (X × Z)} (h : y.Disjoint w) :
    Spreads (affineShears y (w.comp .snd)) ((linearGroup (X × Z)).map w.act)
      ((card X - 1) / (card X * card Z - 1)) := by
  let _ := y.module; let _ := (w.comp .fst).module; let _ := (w.comp .snd).module
  refine spreads_shears y (h.comp .snd).ignores_affine (unif (linearGroup (X × Z))) (fun g => w.act g) (mem_map_iff _ _)
    (fun g v a => by simp [Block.act_apply, h.right, add_right_comm]) fun χ ⟨g₀, f, ⟨A, d, e⟩, touched⟩ => ?_
  by_cases constant : (χ fun _ => d) ≠ 0
  · rw [Law.pr_eq_zero _ fun g all => constant (all (fun _ => d) ⟨0, d, by simp⟩)]
    exact div_nonneg (sub_nonneg.2 (Nat.one_le_cast.2 Fintype.card_pos))
      (sub_nonneg.2 (by exact_mod_cast Nat.mul_pos Fintype.card_pos Fintype.card_pos))
  obtain ⟨φ₀, a, seen⟩ := exists_rank_one χ (A.comp ((AddMonoidHom.snd X Z).comp (.mk' g₀.1 g₀.2))) w.proj fun zero =>
    touched <| by
      have sum := congrArg₂ (· + ·) zero (not_not.1 constant)
      simp only [← map_add χ, add_zero] at sum
      refine (congrArg χ (funext fun v => ?_)).trans sum
      exact (e _).trans (congrArg (fun p : X × Z => A p.2 + d) (w.proj_act g₀.1 v))
  -- On the forms of `w`, the character is the evaluation at some vector `u`.
  obtain ⟨u, hu⟩ := Binary.exists_eval (V := X × Z)
    (χ.comp (.mk' (fun φ v => φ (w.proj v) • a) fun _ _ => funext fun _ => add_smul _ _ _))
  rw [← pr_snd_eq_zero (u := u) fun zero => seen ((hu φ₀).trans (by rw [zero, map_zero]))]
  refine Law.pr_mono _ fun g all => ?_
  by_contra nonzero
  obtain ⟨ψ, one⟩ := Projective.exists_dual_eq_one (ZMod 2) nonzero
  have zero := all (fun v => ψ (w.proj v).2 • a) ⟨.mk' (fun z => ψ z • a) (by simp [add_smul]), 0, by simp⟩
  simp only [Block.proj_act] at zero
  exact zero_ne_one
    (zero.symm.trans ((hu (ψ ∘ₗ ((AddMonoidHom.snd X Z).comp (.mk' g.1 g.2)).toZModLinearMap 2)).trans one))

omit [Module (ZMod 2) V] [Fintype V] in
theorem Block.act_add_incl (w : Block V W) {g : Perm W} (linear : g ∈ linearGroup W) (v : V) (u : W) :
    w.act g (v + w.incl u) = w.act g v + w.incl (g u) := by
  simp only [act_apply, map_add, map_sub, proj_incl, mem_linearGroup.1 linear]
  abel

/-- A random linear map of `w` spreads out a target inside `w`. -/
theorem spreads_target {y : Block V K} {w : Block V (X × Z)} (h : y.Disjoint w) :
    Spreads (cubicShears (w.comp .fst) y) ((linearGroup (X × Z)).map w.act) ((card Z - 1) / (card X * card Z - 1)) := by
  let _ := (w.comp .fst).module; let _ := (w.comp .snd).module
  refine Spreads.of_characters (shearFamily w) (unif (linearGroup (X × Z)))
    (fun f : cubicFunctions X y => shearFamily (w.comp .fst) f) (fun g => w.act g.1⁻¹) (fun g f v => g.1 (f.1 v, 0))
    (mem_shears_iff_family (h.comp .fst).symm.ignores_cubic)
    (fun π => (mem_map_iff _ _ π).trans inv_involutive.surjective.exists) (fun g f => Equiv.ext fun v => ?_)
    fun χ ⟨g₀, ⟨f, B, A, d, e⟩, touched⟩ => ?_
  · have ignores := h.symm.ignores_cubic f.1 f.2
    have ignores' : Ignores w fun v => g.1 (f.1 v, 0) := fun v u => congrArg (fun a => g.1 (a, 0)) (ignores v u)
    have same : f.1 (w.act g.1⁻¹ v) = f.1 v := ignores v _
    have undo (p : X × Z) : g.1⁻¹ (g.1 p) = p := g.1.symm_apply_apply p
    rw [Perm.mul_apply, Perm.mul_apply, shearFamily_apply ((h.comp .fst).symm.ignores_cubic f.1 f.2),
      shearFamily_apply ignores', w.act_add_incl ((linearGroup _).inv_mem g.2), same, undo, Block.comp_incl,
      Block.fst_incl]
  obtain ⟨φ, u, seen⟩ := exists_rank_one χ ((AddMonoidHom.mk' g₀.1 g₀.2).comp (.inl X Z)) f touched
  let form : Character (X × Z) := χ.comp (.mk' (fun u v => φ (f v) • u) fun _ _ => funext fun _ => smul_add _ _ _)
  rw [← pr_vanishes_on_fst (χ := form) fun zero => seen (DFunLike.congr_fun zero u)]
  refine Law.pr_mono _ fun g all a => ?_
  let L : X →+ X := .mk' (fun b => φ b • a) (by simp [add_smul])
  refine (congrArg χ (funext fun v => ?_)).trans (all ⟨fun v => L (f v), L.comp B, L.comp A, L d, by simp [e]⟩)
  exact (ZMod.map_smul ((AddMonoidHom.mk' g.1 g.2).comp (.inl X Z)) (φ (f v)) a).symm

end AESIndependence
