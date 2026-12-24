import FourierGrowth.Modules.Functors
import Shared.LinearAlgebra.Subspaces
/-!
# The fibres of a graded module (Definition 4.1)

Setting t = 1 forgets the degrees. The result M/(t - 1)M is the direct limit of the parts of `M`, so it is an exact
functor of `M`. The variables act on it as commuting projections, and split it into one fibre M|ₓ for each point `x` of
the cube. The paper regards the fibre as a quotient, and we regard it as a subspace.
-/
noncomputable section
namespace FourierGrowth.GradedModule
open CategoryTheory Filter Module

variable {K : Type} [Field K] {n : ℕ} {j k : ℤ} {S T x : Fin n → Bool} {V : Type} [AddCommGroup V] [Module K V]
variable (M : GradedModule K n) {A B : GradedModule K n}

/-! ## Forgetting the degrees -/

/-- The space M/(t - 1)M. -/
def Ungraded : Type := Module.DirectLimit (fun j : ℤ => M.obj ⟨j⟩) fun j k _ => M.act ⊥ j k

instance : AddCommGroup M.Ungraded := Module.DirectLimit.addCommGroup ..
instance : Module K M.Ungraded := Module.DirectLimit.module ..

/-- The class of a vector of degree `j`. -/
def classOf (j : ℤ) : M.obj ⟨j⟩ →ₗ[K] M.Ungraded := Module.DirectLimit.of K ℤ (fun j : ℤ => M.obj ⟨j⟩) _ j

theorem classOf_act_bot (fits) (v : M.obj ⟨j⟩) : M.classOf k (M.act ⊥ j k fits v) = M.classOf j v :=
  Module.DirectLimit.of_f (G := fun j : ℤ => M.obj ⟨j⟩) (f := fun j k _ => M.act ⊥ j k) (hij := by simpa using fits)

variable {M}

theorem exists_classOf (w : M.Ungraded) : ∃ j v, M.classOf j v = w := Module.DirectLimit.exists_of w

/-- A vector whose class is zero is killed by a power of `t`. -/
theorem exists_act_eq_zero {v : M.obj ⟨j⟩} (zero : M.classOf j v = 0) : ∃ k, ∃ _ : j ≤ k, (M.act ⊥ j k) v = 0 := by
  let t (j k : ℤ) (_ : j ≤ k) := M.act ⊥ j k
  have : DirectedSystem (fun j : ℤ => M.obj ⟨j⟩) (t · · ·) := ⟨by simp [t], by simp [t]⟩
  exact Module.DirectLimit.of.zero_exact (G := fun j : ℤ => M.obj ⟨j⟩) (f := t) zero

/-- Linear maps on the parts that do not notice `t` define a linear map on the classes. -/
def onClasses (f : ∀ j : ℤ, M.obj ⟨j⟩ →ₗ[K] V) (same : ∀ j k fits v, f k (M.act ⊥ j k fits v) = f j v) :
    M.Ungraded →ₗ[K] V :=
  Module.DirectLimit.lift K ℤ (fun j : ℤ => M.obj ⟨j⟩) _ f fun j k _ => same j k _

@[simp] theorem onClasses_classOf (f : ∀ j : ℤ, M.obj ⟨j⟩ →ₗ[K] V) (same) (v : M.obj ⟨j⟩) :
    onClasses f same (M.classOf j v) = f j v :=
  Module.DirectLimit.lift_of ..

/-- The class of a product with a monomial depends only on the variables of the monomial. -/
theorem classOf_act_eq (fits) (v : M.obj ⟨j⟩) :
    M.classOf k (M.act S j k fits v) = M.classOf _ (M.act S j _ le_rfl v) := by
  rw [← M.classOf_act_bot (k := k) (by simpa using fits) (M.act S j _ le_rfl v)]
  simp

variable (M) in
/-- Multiplication by the variables in `S`. -/
def times (S : Fin n → Bool) : M.Ungraded →ₗ[K] M.Ungraded :=
  onClasses (fun j => M.classOf _ ∘ₗ M.act S j _ le_rfl) fun j k _ v => by simpa using classOf_act_eq _ v

@[simp] theorem classOf_act (fits) (v : M.obj ⟨j⟩) : M.classOf k (M.act S j k fits v) = M.times S (M.classOf j v) := by
  rw [times, onClasses_classOf, classOf_act_eq, LinearMap.comp_apply]

@[simp] theorem times_bot (w : M.Ungraded) : M.times ⊥ w = w := by
  obtain ⟨j, v, rfl⟩ := exists_classOf w
  rw [← classOf_act le_rfl, classOf_act_bot]

@[simp] theorem times_times (w : M.Ungraded) : M.times T (M.times S w) = M.times (S ⊔ T) w := by
  obtain ⟨j, v, rfl⟩ := exists_classOf w
  rw [← classOf_act le_rfl, ← classOf_act le_rfl, act_act, classOf_act]

/-- The map that a homomorphism induces on the classes. -/
def ungraded (f : A ⟶ B) : A.Ungraded →ₗ[K] B.Ungraded := onClasses (fun j => B.classOf j ∘ₗ (f.app ⟨j⟩).hom) (by simp)

@[simp] theorem ungraded_classOf (f : A ⟶ B) (v : A.obj ⟨j⟩) :
    ungraded f (A.classOf j v) = B.classOf j (f.app ⟨j⟩ v) :=
  onClasses_classOf ..

@[simp] theorem ungraded_times (f : A ⟶ B) (w : A.Ungraded) : ungraded f (A.times S w) = B.times S (ungraded f w) := by
  obtain ⟨j, v, rfl⟩ := exists_classOf w
  rw [← classOf_act le_rfl, ungraded_classOf, app_act, classOf_act, ungraded_classOf]

theorem exact_ungraded {C : ShortComplex (GradedModule K n)} (exact : C.Exact) :
    Function.Exact (ungraded C.f) (ungraded C.g) := by
  rw [exact_iff] at exact
  refine fun w => ⟨fun zero => ?_, ?_⟩
  · obtain ⟨j, v, rfl⟩ := exists_classOf w
    obtain ⟨k, _, zero⟩ := exists_act_eq_zero ((ungraded_classOf ..).symm.trans zero)
    obtain ⟨a, ha⟩ := (exact k _).1 ((app_act ..).trans zero)
    exact ⟨classOf _ k a, by rw [ungraded_classOf, ha, classOf_act_bot]⟩
  · rintro ⟨a, rfl⟩
    obtain ⟨j, v, rfl⟩ := exists_classOf a
    rw [ungraded_classOf, ungraded_classOf, (exact j).apply_apply_eq_zero, map_zero]

/-- A finitely generated module shows all of M/(t - 1)M in each high degree. -/
theorem IsFinite.bijective_classOf (finite : M.IsFinite) : ∀ᶠ j in atTop, Function.Bijective (M.classOf j) := by
  filter_upwards [finite.bijective_powers] with j powers
  refine ⟨(injective_iff_map_eq_zero _).2 fun v zero => ?_, fun w => ?_⟩
  · obtain ⟨k, le, zero⟩ := exists_act_eq_zero zero
    exact (map_eq_zero_iff _ (powers k le).1).1 zero
  · obtain ⟨k, v, rfl⟩ := exists_classOf w
    obtain ⟨a, ha⟩ := (powers _ (le_max_left j k)).2 (M.act ⊥ k _ (by simp) v)
    exact ⟨a, by simpa using congrArg (M.classOf _) ha⟩

/-! ## The fibre at a point -/

/-- The set of the single variable `i`. -/
def oneVar (i : Fin n) : Fin n → Bool := fun l => l = i

variable (M) in
/-- The projection onto the part where the variable `i` has the value `b`. -/
def select (i : Fin n) (b : Bool) : M.Ungraded →ₗ[K] M.Ungraded :=
  if b then M.times (oneVar i) else .id - M.times (oneVar i)

theorem select_comm (i l : Fin n) (b c : Bool) (w : M.Ungraded) :
    M.select i b (M.select l c w) = M.select l c (M.select i b w) := by
  cases b <;> cases c <;> simp [select, sup_comm, sub_sub_sub_comm w (M.times (oneVar i) w)]

@[simp] theorem select_select (i : Fin n) (b : Bool) (w : M.Ungraded) :
    M.select i b (M.select i b w) = M.select i b w := by
  cases b <;> simp [select]

theorem ungraded_select (f : A ⟶ B) (i b w) : ungraded f (A.select i b w) = B.select i b (ungraded f w) := by
  cases b <;> simp [select]

variable (M) in
/-- The classes on which the variables have the values `x`. -/
def classesAt (x : Fin n → Bool) : Submodule K M.Ungraded where
  carrier := {w | ∀ i, M.select i (x i) w = w}
  zero_mem' := by simp
  add_mem' := by simp_all
  smul_mem' := by simp_all

theorem mem_classesAt {w : M.Ungraded} : w ∈ M.classesAt x ↔ ∀ i, M.select i (x i) w = w := .rfl

theorem ungraded_mem (f : A ⟶ B) (w) (mem : w ∈ A.classesAt x) : ungraded f w ∈ B.classesAt x := fun i => by
  rw [← ungraded_select, mem i]

/-- A class over `x` that has a preimage also has one over `x`: apply all the projections. -/
theorem exists_preimage_at (f : A ⟶ B) {a : A.Ungraded} (mem : ungraded f a ∈ B.classesAt x) :
    ∃ w ∈ A.classesAt x, ungraded f w = ungraded f a := by
  suffices ∀ s : Finset (Fin n), ∃ w, (∀ i ∈ s, A.select i (x i) w = w) ∧ ungraded f w = ungraded f a by
    simpa [mem_classesAt] using this .univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨a, by simp⟩
  | insert l s _ ih =>
    obtain ⟨w, fixed, same⟩ := ih
    exact ⟨A.select l (x l) w, (Finset.forall_mem_insert ..).2 ⟨by simp, fun i hi => by rw [select_comm, fixed i hi]⟩,
      by rw [ungraded_select, same, mem l]⟩

/-- The fibre M|ₓ, as a functor of `M`. -/
def fibre (x : Fin n → Bool) : GradedModule K n ⥤ ModuleCat.{0} K where
  obj M := .of K (M.classesAt x)
  map f := ModuleCat.ofHom ((ungraded f).restrict (ungraded_mem f))
  map_id M := by
    ext ⟨w, _⟩
    obtain ⟨j, v, rfl⟩ := exists_classOf w
    simp
  map_comp f g := by
    ext ⟨w, _⟩
    obtain ⟨j, v, rfl⟩ := exists_classOf w
    simp

instance : (fibre (K := K) x).Additive where
  map_add {A B f g} := ModuleCat.hom_ext <| LinearMap.ext fun ⟨w, _⟩ => Subtype.ext <| by
    change ungraded (f + g) w = ungraded f w + ungraded g w
    obtain ⟨j, v, rfl⟩ := exists_classOf w
    simp

instance : (fibre (K := K) x).PreservesHomology := Functor.preservesHomology_of_map_exact _ fun C exact =>
  (ShortComplex.moduleCat_exact_iff _).2 fun ⟨w, mem⟩ zero => by
    obtain ⟨a, rfl⟩ := (exact_ungraded exact w).1 (congrArg Subtype.val zero)
    obtain ⟨a, ha, same⟩ := exists_preimage_at C.f mem
    exact ⟨⟨a, ha⟩, Subtype.ext same⟩

theorem IsFinite.finiteDimensional_fibre (finite : M.IsFinite) (x : Fin n → Bool) :
    FiniteDimensional K ((fibre x).obj M) := by
  obtain ⟨j, bijective⟩ := finite.bijective_classOf.exists
  have := finite.finiteDimensional j
  have := Module.Finite.of_surjective _ bijective.2
  exact inferInstanceAs (FiniteDimensional K (M.classesAt x))

/-- With no variables, the only fibre is the part of any high degree. -/
theorem IsFinite.finrank_fibre {M : GradedModule K 0} (finite : M.IsFinite) (x : Fin 0 → Bool) :
    ∀ᶠ j : ℤ in atTop, finrank K ((fibre x).obj M) = finrank K (M.obj ⟨j⟩) :=
  finite.bijective_classOf.mono fun _ bijective => LinearEquiv.finrank_eq <|
    LinearEquiv.ofTop (M.classesAt x) (eq_top_iff.2 fun _ _ i => i.elim0) ≪≫ₗ (LinearEquiv.ofBijective _ bijective).symm

/-! ## Twists do not change the fibres -/

section
variable (M) {d : ℤ} (nonneg : 0 ≤ d)

theorem bijective_timesT :
    Function.Bijective (ungraded (A := M.twist (-d)) (B := M) ((timesT K n d nonneg).app M)) := by
  have same (j) (v : M.obj ⟨j + -d⟩) : ungraded (A := M.twist (-d)) (B := M) ((timesT K n d nonneg).app M)
      ((M.twist (-d)).classOf j v) = M.classOf _ v := (ungraded_classOf ..).trans (M.classOf_act_bot _ v)
  refine ⟨(injective_iff_map_eq_zero _).2 fun w zero => ?_, fun w => ?_⟩ <;> obtain ⟨j, v, rfl⟩ := exists_classOf w
  · obtain ⟨k, le, zero⟩ := exists_act_eq_zero ((same j v).symm.trans zero)
    obtain ⟨k, rfl⟩ : ∃ l, l + -d = k := ⟨k + d, by omega⟩
    rw [← (M.twist (-d)).classOf_act_bot (k := k) (by simpa using le)]
    exact (congrArg _ zero).trans (map_zero _)
  · obtain ⟨j, rfl⟩ : ∃ l, l + -d = j := ⟨j + d, by omega⟩
    exact ⟨_, same j v⟩

/-- So `t` is invertible on the fibres. -/
instance isIso_fibre_timesT : IsIso ((fibre x).map ((timesT K n d nonneg).app M)) := by
  refine (ConcreteCategory.isIso_iff_bijective _).2
    ⟨fun _ _ same => Subtype.ext ((M.bijective_timesT nonneg).1 (congrArg Subtype.val same)), fun ⟨w, mem⟩ => ?_⟩
  obtain ⟨a, rfl⟩ := (M.bijective_timesT nonneg).2 w
  obtain ⟨a, ha, same⟩ := exists_preimage_at _ mem
  exact ⟨⟨a, ha⟩, Subtype.ext same⟩

variable {M} in
include nonneg in
/-- How to find the rank of a map M(-d) → M on a fibre: embed the fibre in a space `V`, where the map becomes `g`. -/
theorem finrank_range_fibre (e : M.twist (-d) ⟶ M) (φ : M.Ungraded →ₗ[K] V) (g : V →ₗ[K] V)
    (embeds : ∀ w ∈ M.classesAt x, φ w = 0 → w = 0)
    (becomes : ∀ j (v : M.obj ⟨j + -d⟩), φ (M.classOf j (e.app ⟨j⟩ v)) = g (φ (M.classOf _ v))) :
    finrank K (LinearMap.range ((fibre x).map e).hom) = finrank K (((M.classesAt x).map φ).map g) := by
  let t : M.twist (-d) ⟶ M := (timesT K n d nonneg).app M
  let ψ : (fibre x).obj M →ₗ[K] V := φ.domRestrict (M.classesAt x)
  have injective : Function.Injective ψ := (injective_iff_map_eq_zero _).2 fun w h => Subtype.ext (embeds _ w.2 h)
  have : IsIso ((fibre x).map t) := M.isIso_fibre_timesT nonneg
  have square : ψ ∘ₗ ((fibre x).map e).hom = (g ∘ₗ ψ) ∘ₗ ((fibre x).map t).hom := LinearMap.ext fun ⟨w, _⟩ => by
    change φ (ungraded e w) = g (φ (ungraded t w))
    obtain ⟨j, v, rfl⟩ := exists_classOf w
    rw [ungraded_classOf, ungraded_classOf]
    exact (becomes j v).trans congr(g (φ $((M.classOf_act_bot _ v).symm)))
  rw [← Submodule.finrank_map_of_injective injective, ← LinearMap.range_comp, square,
    LinearMap.range_comp_of_range_eq_top _ (ModuleCat.range_eq_top_of_epi _), LinearMap.range_comp,
    ← LinearMap.range_domRestrict _ φ]
  rfl

end

end FourierGrowth.GradedModule
