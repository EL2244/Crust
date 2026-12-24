import AESIndependence.Rounds.Keyed
import AESIndependence.Word.Extension
import AESIndependence.Word.JucysMurphy
import AESIndependence.Word.ProjectiveLine

/-!
# Inversion as a Jucys–Murphy element

A function on the orderings of the field that shifts and scalings fix is the same thing as a function on the orderings
of the projective line that all Möbius transformations fix. On the line, inversion only exchanges the entries infinity
and zero, and after a key the position of zero is uniform. So inversion between two keys is the mean of the
transpositions of one position with the `q` others.

A function that the Möbius transformations fix cannot depend on just three positions, but it can depend on four, through
the cross-ratio. That makes the largest eigenvalue `1 - 4 / q`.
-/

noncomputable section
namespace AESIndependence.Word
open Equiv Finset
open scoped RealInnerProductSpace

/-- Permutations act on the functions on orderings by changing the values. This is the regular representation. -/
abbrev onValues (X : Type) [Fintype X] [DecidableEq X] := OrthRep.onFunctions (Perm X) (Perm X)

/-- They also act by moving the positions. -/
def onPositions (X : Type) [Fintype X] [DecidableEq X] : OrthRep (Perm X) (EuclideanSpace ℝ (Perm X)) where
  act.toFun g := restrict (· * g)
  act.map_one' := by ext; simp
  act.map_mul' g h := by ext; simp [mul_assoc]
  inner_map_map g f f' := by
    rw [inner_eq_sum, inner_eq_sum]
    exact Equiv.sum_comp (Equiv.mulRight g) fun π => f π * f' π
  finite := inferInstance

@[simp] theorem onPositions_apply {X : Type} [Fintype X] [DecidableEq X] (g π : Perm X)
    (f : EuclideanSpace ℝ (Perm X)) : onPositions X g f π = f (π * g) := rfl

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {φ : EuclideanSpace ℝ (Perm (Option F))}

variable (F) in
/-- The functions with mean zero on the orderings of the line that the Möbius transformations fix. -/
def invariants : Submodule ℝ (EuclideanSpace ℝ (Perm (Option F))) where
  carrier := {φ | (∀ g ∈ (line F).group, ∀ π, φ (g * π) = φ π) ∧ ∑ π, φ π = 0}
  zero_mem' := ⟨fun _ _ _ => rfl, sum_const_zero⟩
  add_mem' h h' := ⟨fun g hg π => by simp [h.1 g hg, h'.1 g hg], by simp [sum_add_distrib, h.2, h'.2]⟩
  smul_mem' c _ h := ⟨fun g hg π => by simp [h.1 g hg], by simp [← mul_sum, h.2]⟩

theorem onPositions_mem (π : Perm (Option F)) (φ) (h : φ ∈ invariants F) : onPositions _ π φ ∈ invariants F :=
  ⟨fun g hg σ => by simp [mul_assoc, h.1 g hg], (Equiv.sum_comp (Equiv.mulRight π) φ.ofLp).trans h.2⟩

/-- No such function depends on three positions only. -/
theorem eq_zero_of_symmetric {o : Option F} {A : Finset (Option F)} (ho : o ∉ A) (large : Fintype.card F ≤ #A + 3)
    (h : φ ∈ invariants F) (symmetric : ∀ i ∈ A, onPositions _ (swap o i) φ = φ) : φ = 0 := by
  have constant (π : Perm (Option F)) : φ π = φ 1 := by
    obtain ⟨g, hg, agree⟩ := exists_agree π (s := (insert o A)ᶜ)
      (by rw [card_compl, card_insert_of_notMem ho, Fintype.card_option]; omega)
    have : onPositions _ (g⁻¹ * π) φ = φ := mem_of_swaps_mem (K := (onPositions _).stabilizer φ) symmetric
      fun x xo xA => Perm.inv_eq_iff_eq.2 (agree x (by simp [xo, xA])).symm
    simpa [h.1 _ (inv_mem hg)] using congrArg (· 1) this
  have total := h.2
  rw [sum_congr rfl fun π _ => constant π] at total
  exact PiLp.ext fun π => (constant π).trans (by simpa using total)

theorem restrict_jucysMurphy (h : φ ∈ invariants F) :
    restrict toLine (jucysMurphy (onPositions _) none (univ.map .some) φ) =
      (Fintype.card F : ℝ) • (onValues F).keyed [inversion F] (restrict toLine φ) := by
  have fixed : (onValues F).Fixed (translations F) (restrict toLine φ) := by
    rintro _ ⟨u, rfl⟩
    exact PiLp.ext fun σ => by simpa using h.1 _ (inv_mem ((line F).shift_mem u)) (toLine σ)
  rw [OrthRep.keyed_single, fixed.avg_eq, OrthRep.avg_translations, smul_inv_smul₀ cast_card_pos.ne', jucysMurphy_apply,
    sum_map]
  refine PiLp.ext fun σ => ?_
  simp only [restrict_apply, WithLp.ofLp_sum, Finset.sum_apply]
  refine Fintype.sum_equiv σ _ _ fun i => ?_
  -- The key `σ i` puts zero in position `i`.
  refine (h.1 _ (mul_mem (line F).flip_mem (inv_mem ((line F).shift_mem (σ i)))) _).symm.trans (congrArg φ.ofLp ?_)
  have := mul_swap_eq_swap_mul (toLine ((addKey (σ i))⁻¹ * σ)) none (some i)
  rw [toLine_none, toLine_some, show ((addKey (σ i))⁻¹ * σ) i = 0 from add_neg_cancel (σ i)] at this
  simpa [lineFlip, mul_assoc] using congrArg (swap none (some 0) * ·) this

/-- On the functions with mean zero that shifts and scalings fix, inversion is at most `1 - 4 / q`. -/
theorem inner_inversion_le {f : EuclideanSpace ℝ (Perm F)} (hT : (onValues F).Fixed (translations F) f)
    (hD : (onValues F).Fixed (scalings F) f) (mean : ∑ σ, f σ = 0) :
    ⟪f, onValues F (inversion F) f⟫ ≤ (1 - 4 / Fintype.card F) * ‖f‖ ^ 2 := by
  have q := cast_card_pos (F := F)
  have moved (g : Perm F) : onValues _ (toLine g) (extendByZero toLine f) = extendByZero toLine (onValues F g f) :=
    map_extendByZero (fun _ _ => PiLp.ext fun _ => by simp) g f
  let φ := (line F).spread (onValues _) (extendByZero toLine f)
  have fixed : (onValues _).Fixed (line F).group φ := (line F).fixed_spread
    (by rintro _ ⟨u, rfl⟩; rw [line_shift, moved, hT _ (addKey_mem u)])
    fun c => by rw [line_torus, moved, hD _ (scale_mem _)]
  have back : restrict toLine φ = f := PiLp.ext fun σ => by
    have away (u : F) : extendByZero toLine f ((line F).flip⁻¹ * (((line F).shift u)⁻¹ * toLine σ)) = 0 :=
      extendByZero_eq_zero f fun τ e => by
        rw [Moebius.flip_inv, ← Moebius.shift_neg] at e
        simpa using congrArg (· none) e
    simp only [φ, Moebius.spread, restrict_apply, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply,
      OrthRep.onFunctions_apply, smul_eq_mul, away, sum_const_zero, add_zero, extendByZero_apply toLine_injective]
  have pairing (w : EuclideanSpace ℝ (Perm (Option F))) (hw : ∀ g ∈ (line F).group, ∀ π, w (g * π) = w π) :
      ⟪φ, w⟫ = (1 + Fintype.card F) * ⟪f, restrict toLine w⟫ := by
    have hw : (onValues _).Fixed (line F).group w := fun g hg => PiLp.ext (hw _ (inv_mem hg))
    rw [(line F).inner_spread (by rintro _ ⟨u, rfl⟩; exact hw _ ((line F).shift_mem u)), hw.inner_map (line F).flip_mem,
      inner_extendByZero]
    ring
  have mem : φ ∈ invariants F := ⟨fun g hg π => by simpa using congrArg (· π) (fixed _ (inv_mem hg)),
    by simpa [inner_eq_sum, mean] using pairing (.toLp 2 fun _ => 1) fun _ _ _ => rfl⟩
  have bound := inner_jucysMurphy_le (onPositions _) onPositions_mem (m := Fintype.card F - 4)
    (fun o A ho large _ => eq_zero_of_symmetric ho (Nat.le_of_lt_succ (mod_cast sub_lt_iff_lt_add.1 large)))
    (univ.map .some) none (by simp) φ mem
  have image : jucysMurphy (onPositions _) none (univ.map .some) φ ∈ invariants F := by
    rw [jucysMurphy_apply]; exact Submodule.sum_mem _ fun _ _ => onPositions_mem _ φ mem
  rw [← real_inner_self_eq_norm_sq, pairing _ image.1, pairing _ mem.1, restrict_jucysMurphy mem, back,
    real_inner_smul_right, OrthRep.keyed_single, ← (OrthRep.isProjection _ _).isSymmetric, hT.avg_eq,
    real_inner_self_eq_norm_sq] at bound
  rw [one_sub_div q.ne', div_mul_eq_mul_div, le_div_iff₀ q]
  exact le_of_mul_le_mul_left (by linarith) (add_pos one_pos q)

/-- Some such function that is not zero depends only on the set of the values in four given positions. -/
theorem exists_function_of_four (hq : 32 ≤ Fintype.card F) {C : Finset (Option F)} (hC : #C = 4) :
    ∃ v ∈ invariants F, v ≠ 0 ∧ ∀ i j, (i ∈ C ↔ j ∈ C) → onPositions _ (swap i j) v = v := by
  let Orbit (X : Finset (Option F)) := ∃ g ∈ (line F).group, C.image g = X
  have moved {g} (hg : g ∈ (line F).group) {X} : Orbit X → Orbit (X.image g) := by
    rintro ⟨h, hh, rfl⟩; exact ⟨g * h, mul_mem hg hh, by rw [image_image, Perm.coe_mul]⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Finset (Option F) → ℝ, ∀ X Y, Φ X = Φ Y ↔ (Orbit X ↔ Orbit Y) := by
    classical
    exact ⟨fun X => if Orbit X then 1 else 0, fun X Y => by by_cases Orbit X <;> by_cases Orbit Y <;> simp [*]⟩
  refine ⟨.toLp 2 fun π => Φ (C.image π) - (∑ σ : Perm _, Φ (C.image σ)) / Fintype.card (Perm (Option F)),
    ⟨fun g hg π => congrArg (· - _) ((hΦ _ _).2 ?_), ?_⟩, fun zero => ?_, fun i j h => PiLp.ext fun π => ?_⟩
  · exact ⟨fun h => by simpa [image_image, Function.comp_def] using moved (inv_mem hg) h,
      fun h => by simpa [image_image] using moved hg h⟩
  · simp [sum_sub_distrib, mul_div_cancel₀]
  · obtain ⟨X, hX, other⟩ := exists_image_ne hq C
    obtain ⟨π, rfl⟩ := Perm.exists_map_finset_eq C X (hC.trans hX.symm)
    obtain ⟨g, hg, same⟩ := ((hΦ _ _).1 (sub_left_inj.1 ((congrArg (· 1) zero).trans (congrArg (· π) zero).symm))).1
      ⟨1, one_mem _, rfl⟩
    exact other g hg (same.trans (map_eq_image π.toEmbedding C).symm)
  · have : C.image (swap i j) = C := eq_of_subset_of_card_le
      (image_subset_iff.2 fun x => (mem_iff_swap_mem h x).1) (card_image_of_injective _ (swap i j).injective).ge
    simp only [onPositions_apply, Perm.coe_mul, ← image_image, this]

/-- The eigenvalue `1 - 4 / q` occurs. -/
theorem exists_slow_function (hq : 32 ≤ Fintype.card F) :
    ∃ f ≠ 0, (onValues F).keyed [inversion F] f = (1 - 4 / Fintype.card F : ℝ) • f := by
  obtain ⟨C, sub, hC⟩ := exists_subset_card_eq (s := (univ : Finset F).map .some) (n := 4) (by simp; omega)
  have rest : #Cᶜ + 3 = Fintype.card F := by rw [card_compl, Fintype.card_option]; omega
  obtain ⟨v, hv, v0, symmetric⟩ := exists_function_of_four hq hC
  obtain ⟨w, hw, w0, eigen⟩ := exists_eigenvector_jucysMurphy (onPositions _) onPositions_mem (C := C) (by omega)
    (fun i hi _ => eq_zero_of_symmetric (by simpa) rest.ge) hv v0 symmetric (o := none) fun h => by simpa using sub h
  refine ⟨restrict toLine w, fun zero => w0 (PiLp.ext fun π => ?_), ?_⟩
  · obtain ⟨g, hg, infinity⟩ := exists_apply_eq_none (π none)
    obtain ⟨σ, hσ⟩ := exists_toLine_eq (π := g * π) infinity
    rw [← hw.1 g hg, ← hσ]
    exact congrArg (· σ) zero
  · have split : jucysMurphy (onPositions _) none univ w = w + jucysMurphy (onPositions _) none (univ.map .some) w := by
      rw [jucysMurphy_apply, jucysMurphy_apply, Fintype.sum_option, sum_map, swap_self]; rfl
    have q := cast_card_pos (F := F)
    have rest : (#Cᶜ : ℝ) + 3 = Fintype.card F := mod_cast rest
    have eigen := congrArg (restrict toLine) eigen
    rw [split, map_add, restrict_jucysMurphy hw, map_smul] at eigen
    refine PiLp.ext fun σ => ?_
    have := congrArg (· σ) eigen
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this ⊢
    field_simp
    linear_combination this + restrict toLine w σ * rest

end AESIndependence.Word
