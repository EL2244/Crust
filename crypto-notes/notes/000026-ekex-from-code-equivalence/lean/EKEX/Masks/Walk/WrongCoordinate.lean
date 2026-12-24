import EKEX.Masks.Walk.Steps

/-! # Reducing at the wrong coordinate is one step of the walk -/

noncomputable section
namespace EKEX.Masks
open Geometry LinearCode
variable {p : ℕ} [Modulus p] {I : Type} [Coordinates I] {Y : Code p (Fin 2 ⊕ I)} {h : ℕ} {c : I → ZMod p}

/-- The vector with the entries `a` and `b` on two new coordinates. -/
def extend (a b : ZMod p) (c : I → ZMod p) : Fin 2 ⊕ I → ZMod p := Sum.elim ![a, b] c

theorem exists_extend (v : Fin 2 ⊕ I → ZMod p) : ∃ a b c, v = extend a b c :=
  ⟨v (.inl 0), v (.inl 1), v ∘ Sum.inr, by ext (j | i); exacts [by fin_cases j <;> rfl, rfl]⟩

theorem extend_dot (a b a' b' : ZMod p) (c c' : I → ZMod p) : extend a b c ⬝ᵥ extend a' b' c' = a * a' + b * b' + c ⬝ᵥ c' := by
  rw [extend, extend, sumElim_dotProduct_sumElim]; simp [dotProduct, Fin.sum_univ_two]

theorem extend_add_smul (a b a' b' t : ZMod p) (c c' : I → ZMod p) :
    extend a b c + t • extend a' b' c' = extend (a + t * a') (b + t * b') (c + t • c') := by
  ext (j | i); exacts [by fin_cases j <;> rfl, rfl]

variable (p) in
/-- The pairs `(c, ι c)`, which an isotropic reduction keeps. -/
def isotropicPairs : Code p (Fin 2) := line ![1, ι]

theorem selfOrthogonal_isotropicPairs : SelfOrthogonal 1 (isotropicPairs p) :=
  ⟨orth_line (by simp [dotProduct, Fin.sum_univ_two, Modulus.ι_mul_ι]), dim_line fun zero => one_ne_zero (congrFun zero 0)⟩

/-- The isotropic reduction at the two new coordinates. -/
abbrev reduced (Y : Code p (Fin 2 ⊕ I)) : Code p I := minor (isotropicPairs p) Y

theorem mem_reduced : c ∈ reduced Y ↔ ∃ a, extend a (a * ι) c ∈ Y := by
  simp [mem_minor, isotropicPairs, mem_line, extend]

/-- The reduction in which the coordinate `o` is mistaken for the first new one. -/
def misreduced (o : I) (Y : Code p (Fin 2 ⊕ I)) : Code p I := reduced (Y.restrict (Equiv.swap (.inl 0) (.inr o)))

theorem mem_misreduced {o : I} : c ∈ misreduced o Y ↔ ∃ a, extend (c o) (a * ι) (c + (a - c o) • Pi.single o 1) ∈ Y := by
  simp only [misreduced, mem_reduced, mem_restrict_equiv, Equiv.symm_swap]
  refine exists_congr fun a => iff_of_eq (congrArg (· ∈ Y) ?_)
  ext (j | i)
  · fin_cases j <;> simp [extend, Equiv.swap_apply_def]
  · by_cases e : i = o <;> simp [extend, Equiv.swap_apply_def, e]

/-- The direction of the step is read off a codeword that the right reduction does not keep. -/
theorem misreduced_eq (orth : Y ≤ Y.dual) {b : ZMod p} {v : I → ZMod p} (mem : extend (1 - ι * b) b v ∈ Y) (o : I) :
    misreduced o Y = step (v + Pi.single o 1) (reduced Y) := by
  have root : (ι : ZMod p) * ι = -1 := Modulus.ι_mul_ι
  have norm := orth mem _ mem
  rw [extend_dot] at norm
  -- the condition of the step says that the codeword is kept by the wrong reduction
  have condition {a : ZMod p} {z : I → ZMod p} (m : extend a (a * ι) z ∈ Y) (α : ZMod p) :
      2 * ((v + Pi.single o 1) ⬝ᵥ z) + α * ((v + Pi.single o 1) ⬝ᵥ (v + Pi.single o 1)) = 2 * (z o + α * v o - a + α * ι * b) := by
    have dot := orth m _ mem
    rw [extend_dot] at dot
    simp only [add_dotProduct, dotProduct_add, single_dotProduct, dotProduct_single, Pi.add_apply, Pi.single_eq_same]
    linear_combination 2 * dot + α * norm - α * b * b * root
  refine Submodule.ext fun c => mem_misreduced.trans ⟨fun ⟨a, m⟩ => ?_, ?_⟩
  · have kept := add_mem m (Y.smul_mem (a - c o) mem)
    rw [extend_add_smul, show a * ι + (a - c o) * b = (c o + (a - c o) * (1 - ι * b)) * ι by
      linear_combination (a - c o) * b * root] at kept
    refine ⟨_, mem_reduced.2 ⟨_, kept⟩, c o - a, ?_, by module⟩
    rw [condition kept]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]
    ring
  · rintro ⟨z, mz, α, zero, rfl⟩
    obtain ⟨a, m⟩ := mem_reduced.1 mz
    replace zero := (mul_eq_zero.1 ((condition m α).symm.trans zero)).resolve_left two_ne_zero
    have sum := add_mem m (Y.smul_mem α mem)
    rw [extend_add_smul] at sum
    refine ⟨z o + α * v o, ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]
    convert sum using 2
    · linear_combination zero
    · linear_combination ι * zero - α * b * root
    · module

/-- An isometry that fixes the isotropic pair and moves the other codewords by multiples of `y`. -/
theorem exists_slide (y : I → ZMod p) : ∃ g : Isom p (Fin 2 ⊕ I), ∀ a b c, g • extend a b c =
    extend (a - (c ⬝ᵥ y + y ⬝ᵥ y / 2 * (a + ι * b))) (b - ι * (c ⬝ᵥ y + y ⬝ᵥ y / 2 * (a + ι * b))) (c + (a + ι * b) • y) := by
  have root : (ι : ZMod p) * ι = -1 := Modulus.ι_mul_ι
  have half : 2 * (y ⬝ᵥ y / 2) = y ⬝ᵥ y := mul_div_cancel₀ _ two_ne_zero
  generalize y ⬝ᵥ y / 2 = n at half
  let f (v : Fin 2 ⊕ I → ZMod p) := v + (v ⬝ᵥ extend 1 ι 0) • extend 0 0 y +
    (-(v ⬝ᵥ extend 0 0 y + n * (v ⬝ᵥ extend 1 ι 0))) • extend 1 ι 0
  have value (a b c) : f (extend a b c) =
      extend (a - (c ⬝ᵥ y + n * (a + ι * b))) (b - ι * (c ⬝ᵥ y + n * (a + ι * b))) (c + (a + ι * b) • y) := by
    simp only [f, extend_dot, extend_add_smul, dotProduct_zero]
    congr 1
    · ring
    · ring
    · module
  refine ⟨.of ⟨⟨f, fun u v => by simp only [f, add_dotProduct]; module⟩, fun t v => by
    simp only [f, smul_dotProduct, smul_eq_mul, RingHom.id_apply]; module⟩ fun u v => ?_, value⟩
  obtain ⟨a, b, c, rfl⟩ := exists_extend u
  obtain ⟨a', b', c', rfl⟩ := exists_extend v
  show f _ ⬝ᵥ f _ = _
  simp only [value, extend_dot, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm y c', ← half]
  linear_combination (c ⬝ᵥ y + n * (a + ι * b)) * (c' ⬝ᵥ y + n * (a' + ι * b')) * root

/-- **One wrong coordinate.** The right and the wrong reduction of a uniform code are a uniform code and one step from it. -/
theorem close_misreduced (even : 2 * h ≤ Fintype.card I) (large : 66 ≤ h) (o : I) :
    Close (tiny + tiny) ((randomCode p (Fin 2 ⊕ I) (h + 1)).map fun Y => (reduced Y, misreduced o Y))
      ((randomCode p I h).bind fun U => law fun x => (U, step x U)) := by
  have root : (ι : ZMod p) * ι = -1 := Modulus.ι_mul_ι
  have fits : 2 * (h + 1) ≤ Fintype.card (Fin 2) + Fintype.card I := by simp; omega
  refine .trans ?_ ((close_minor (H := h + 1) selfOrthogonal_isotropicPairs (by simp) fits (by omega)).bind_left _)
  choose slide value using exists_slide (p := p) (I := I)
  have slid : ((randomCode p (Fin 2 ⊕ I) (h + 1)).map fun Y => (reduced Y, misreduced o Y)) =
      (randomCode p (Fin 2 ⊕ I) (h + 1)).bind fun Y => law fun y => (reduced (slide y • Y), misreduced o (slide y • Y)) :=
    Law.ext' fun φ => by
      simp only [Law.ex_bind, ex_law, Law.ex_map]
      rw [Law.ex_comm]
      exact ((Law.ex_congr _ fun y => ex_randomCode_smul (slide y) fun Y => φ (reduced Y, misreduced o Y)).trans (Law.ex_const _ _)).symm
  rw [slid, Law.map_bind]
  refine (Close.of_bad _ (bad := fun Y : Code p _ => ¬(Y ≤ Y.dual ∧ Projects Y)) fun Y fine => ?_).mono
    ((Law.pr_mono_support _ fun Y m bad onto => bad ⟨((mem_support_randomCode (by simpa using fits)).1 m).1, onto⟩).trans
      (pr_not_projects fits (by simp; omega)))
  obtain ⟨orth, onto⟩ := not_not.1 fine
  obtain ⟨v, mem⟩ := onto ![1, 0]
  have kept (y a c) : slide y • extend a (a * ι) c = extend (a - c ⬝ᵥ y) ((a - c ⬝ᵥ y) * ι) c := by
    rw [value, show a + ι * (a * ι) = 0 by linear_combination a * root]
    congr 1
    · ring
    · ring
    · simp
  have same (y) : reduced (slide y • Y) = reduced Y := Submodule.ext fun c => by
    simp only [mem_reduced]
    exact ⟨fun ⟨a, m⟩ => ⟨a + c ⬝ᵥ y, (smul_mem_smul (g := slide y)).1 (by rwa [kept, add_sub_cancel_right])⟩,
      fun ⟨a, m⟩ => ⟨_, kept y a c ▸ smul_mem_smul.2 m⟩⟩
  rw [← law_comp (law_add_right (v + Pi.single o 1)) fun x => (reduced Y, step x (reduced Y))]
  refine law_congr fun y => ?_
  have moved : slide y • extend 1 0 v ∈ slide y • Y := smul_mem_smul.2 mem
  rw [value] at moved
  rw [misreduced_eq (orth_smul.2 orth) (b := 0 - ι * (v ⬝ᵥ y + y ⬝ᵥ y / 2 * (1 + ι * 0))) (v := y + v) ?_, same, add_assoc]
  convert moved using 2
  · linear_combination (v ⬝ᵥ y + y ⬝ᵥ y / 2) * root
  · simp [add_comm]

end EKEX.Masks
