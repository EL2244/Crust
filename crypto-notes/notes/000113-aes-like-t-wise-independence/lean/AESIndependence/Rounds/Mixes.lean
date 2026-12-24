import AESIndependence.Angles.Functions
import AESIndependence.Definitions.AESLike

/-!
# Each round key is a projection

Adding a uniform key averages over the translations. So a list of permutations with a key before, between and after them
acts on a representation as `ρ.keyed`, a product of projections and rotations.

The proof climbs from one word to a column and on to the whole state, and each stage has the same form,
`Mixes gs t U α`: on `t`-tuples, these keys shrink by the factor `α` everything that the group `U` averages away.
-/

noncomputable section
namespace AESIndependence
open Equiv
open Subgroup (normalizer)
open scoped RealInnerProductSpace

variable {V W ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ## Permutations of the parts of a state -/

@[simp] theorem layer_apply (g : ι → Perm W) (x : ι → W) (i : ι) : layer g x i = g i (x i) := rfl

/-- `layer` as a homomorphism. -/
def layerHom : (ι → Perm W) →* Perm (ι → W) := ⟨⟨layer, rfl⟩, fun _ _ => rfl⟩

@[simp] theorem layerHom_apply (g : ι → Perm W) : layerHom g = layer g := rfl

theorem layer_mul (g h : ι → Perm W) : layer g * layer h = layer fun i => g i * h i := rfl

theorem layer_inv (g : ι → Perm W) : (layer g)⁻¹ = layer fun i => (g i)⁻¹ := rfl

/-- A permutation of part `i` that leaves the other parts unchanged. -/
def onPart [DecidableEq ι] (i : ι) : Perm W →* Perm (ι → W) where
  toFun g := layer fun j => if j = i then g else 1
  map_one' := by ext; simp
  map_mul' g h := by ext x j; by_cases hj : j = i <;> simp [hj]

theorem onPart_apply [DecidableEq ι] (i : ι) (g : Perm W) (x : ι → W) (j : ι) :
    onPart i g x j = if j = i then g (x j) else x j := by
  by_cases hj : j = i <;> simp [onPart, hj]

variable (ι) in
/-- The group that applies an element of `U` to each part, independently. -/
def each (U : Subgroup (Perm W)) : Subgroup (Perm (ι → W)) := (Subgroup.pi Set.univ fun _ => U).map layerHom

theorem mem_each {U : Subgroup (Perm W)} {π : Perm (ι → W)} :
    π ∈ each ι U ↔ ∃ g : ι → Perm W, (∀ i, g i ∈ U) ∧ layer g = π := by
  simp [each, Subgroup.mem_pi]

theorem layer_mem_each {U : Subgroup (Perm W)} {g : ι → Perm W} (h : ∀ i, g i ∈ U) : layer g ∈ each ι U :=
  mem_each.2 ⟨g, h, rfl⟩

theorem onPart_mem_each [DecidableEq ι] {U : Subgroup (Perm W)} {g : Perm W} (h : g ∈ U) (i : ι) :
    onPart i g ∈ each ι U :=
  layer_mem_each fun j => by split_ifs; exacts [h, U.one_mem]

theorem each_mono {U U' : Subgroup (Perm W)} (h : U ≤ U') : each ι U ≤ each ι U' := fun _ hπ => by
  obtain ⟨g, hg, rfl⟩ := mem_each.1 hπ
  exact layer_mem_each fun i => h (hg i)

/-- The group `g⁻¹ X g`: apply `g`, then an element of `X`, and undo `g`. -/
def after {G : Type} [Group G] (g : G) (X : Subgroup G) : Subgroup G := X.comap (MulAut.conj g).toMonoidHom

theorem mem_after {G : Type} [Group G] {g x : G} {X : Subgroup G} : x ∈ after g X ↔ g * x * g⁻¹ ∈ X := Iff.rfl

theorem OrthRep.map_avg_after {G : Type} [Group G] [Finite G] (ρ : OrthRep G E) (g : G) (X : Subgroup G) (f : E) :
    ρ g (ρ.avg (after g X) f) = ρ.avg X (ρ g f) :=
  (ρ.avg_conj (fun _ => mem_after) f).symm

/-! ## Keys -/

variable [AddCommGroup V]

@[simp] theorem addKey_apply (u x : V) : addKey u x = x + u := rfl

@[simp] theorem addKey_zero : addKey (0 : V) = 1 := by ext; simp

theorem addKey_add (u v : V) : addKey (u + v) = addKey u * addKey v := by ext; simp [add_assoc, add_comm u]

theorem addKey_neg (u : V) : addKey (-u) = (addKey u)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← addKey_add, neg_add_cancel, addKey_zero])

variable (V) in
/-- The group `T` of all key additions. -/
def translations : Subgroup (Perm V) where
  carrier := Set.range addKey
  one_mem' := ⟨0, addKey_zero⟩
  mul_mem' := by rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩; exact ⟨_, addKey_add u v⟩
  inv_mem' := by rintro _ ⟨u, rfl⟩; exact ⟨_, addKey_neg u⟩

theorem addKey_mem (u : V) : addKey u ∈ translations V := ⟨u, rfl⟩

/-- A linear map sends a uniform key to a uniform key. -/
theorem linear_normalizes (L : V ≃+ V) : (L.toEquiv : Perm V) ∈ normalizer (translations V) := by
  have slide (u : V) : (L.toEquiv : Perm V) * addKey u * (L.toEquiv : Perm V)⁻¹ = addKey (L u) :=
    mul_inv_eq_of_eq_mul (Equiv.ext fun x => map_add L x u)
  refine fun x => ⟨by rintro ⟨u, rfl⟩; exact ⟨_, (slide u).symm⟩, fun ⟨u, hu⟩ => ⟨L.symm u, ?_⟩⟩
  rw [← L.apply_symm_apply u, ← slide] at hu
  simpa using hu

variable [Fintype V]

/-- The transition operator of the permutations `gs`, applied from first to last, with independent uniform keys before,
between and after them. For one S-box it is the paper's `A = P S P`. -/
def OrthRep.keyed (ρ : OrthRep (Perm V) E) : List (Perm V) → E →ₗ[ℝ] E
  | [] => ρ.avg (translations V)
  | g :: gs => ρ.keyed gs ∘ₗ ρ g ∘ₗ ρ.avg (translations V)

theorem OrthRep.keyed_nil (ρ : OrthRep (Perm V) E) : ρ.keyed [] = ρ.avg (translations V) := rfl

theorem OrthRep.keyed_cons (ρ : OrthRep (Perm V) E) (g : Perm V) (gs : List (Perm V)) (f : E) :
    ρ.keyed (g :: gs) f = ρ.keyed gs (ρ g (ρ.avg (translations V) f)) := rfl

/-- The functions on `t`-tuples of points of `V`. -/
abbrev TupleSpace (V : Type) (t : ℕ) : Type := EuclideanSpace ℝ (Fin t → V)

/-- Permutations act on the functions on `t`-tuples. -/
def tuples (V : Type) [Fintype V] (t : ℕ) : OrthRep (Perm V) (TupleSpace V t) := .onFunctions (Perm V) (Fin t → V)

omit [AddCommGroup V] in
theorem tuples_apply {t : ℕ} (g : Perm V) (f : TupleSpace V t) (x : Fin t → V) :
    tuples V t g f x = f fun i => g⁻¹ (x i) := rfl

/-- The keys around the permutations `gs` do the work of the group `U`, up to the factor `α`. A function on `t`-tuples
is the sum of a part that `U` fixes and a part that `U` averages to zero. The keys leave it no longer than if they kept
the first part and multiplied the second by `α`. -/
def Mixes (gs : List (Perm V)) (t : ℕ) (U : Subgroup (Perm V)) (α : ℝ) : Prop :=
  ∀ f, ‖(tuples V t).keyed gs f‖ ^ 2 ≤ α ^ 2 * ‖f‖ ^ 2 + (1 - α ^ 2) * ‖(tuples V t).avg U f‖ ^ 2

/-- The super box of a column: S-boxes and the matrix, and after a key S-boxes again. With its three keys it is the
paper's `A M A`. -/
def superBox [AddCommGroup W] (S : ι → Perm W) (M : (ι → W) ≃+ (ι → W)) (S' : ι → Perm W) : List (Perm (ι → W)) :=
  [(M.toEquiv : Perm (ι → W)) * layer S, layer S']

end AESIndependence
