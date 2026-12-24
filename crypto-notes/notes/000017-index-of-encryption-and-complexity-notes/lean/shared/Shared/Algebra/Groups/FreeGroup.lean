import Shared.Algebra.Groups.PresentationDefs
import Shared.Algebra.Groups.Subgroups

/-!
# Words, presentations and braids

The value of a word in a group, and the homomorphisms out of a braid group.
-/

variable {α β G G' : Type*} [Group G] [Group G']

namespace FreeGroup

variable {u v w : List (α × Bool)} {f : α → G}

theorem mk_surjective : Function.Surjective (mk : List (α × Bool) → FreeGroup α) := Quot.exists_rep

theorem mk_cancel (u v : List (α × Bool)) (x : α) (b : Bool) : mk (u ++ (x, b) :: (x, !b) :: v) = mk (u ++ v) :=
  Quot.sound .not

theorem mk_cons (l : α × Bool) (w : List (α × Bool)) : mk (l :: w) = cond l.2 (of l.1) (of l.1)⁻¹ * mk w := by
  obtain ⟨x, _ | _⟩ := l <;> rfl

@[simp] theorem evalWord_nil : evalWord f [] = 1 := rfl

@[simp] theorem evalWord_cons (l : α × Bool) : evalWord f (l :: w) = cond l.2 (f l.1) (f l.1)⁻¹ * evalWord f w := rfl

@[simp] theorem evalWord_append : evalWord f (u ++ v) = evalWord f u * evalWord f v := (lift f).map_mul (mk u) (mk v)

@[simp] theorem evalWord_invRev : evalWord f (invRev w) = (evalWord f w)⁻¹ := (lift f).map_inv (mk w)

theorem lift_mk_eq_evalWord : lift f (mk w) = evalWord f w := rfl

theorem map_lift (φ : G →* G') (g : FreeGroup α) : φ (lift f g) = lift (fun x => φ (f x)) g :=
  lift_unique (φ.comp (lift f)) (by simp)

theorem map_evalWord (φ : G →* G') : φ (evalWord f w) = evalWord (fun x => φ (f x)) w := map_lift φ (mk w)

@[simp] theorem evalWord_of : evalWord of w = mk w := lift_of_apply (mk w)

/-- The subgroup that a family generates consists of the values of words. -/
theorem mem_closure_range_iff {g : G} : g ∈ Subgroup.closure (Set.range f) ↔ ∃ w, evalWord f w = g := by
  rw [← range_lift_eq_closure, MonoidHom.mem_range, mk_surjective.exists]; rfl

theorem lift_map (f : α → β) (h : β → G) (g : FreeGroup α) : lift h (map f g) = lift (h ∘ f) g :=
  lift_unique ((lift h).comp (map f)) (by simp)

end FreeGroup

namespace PresentedGroup

variable {rels : Set (FreeGroup α)} {f : α → G} {x y : FreeGroup α}

@[simp] theorem mk_of (x : α) : mk rels (.of x) = of x := rfl

theorem mk_eq_lift (x : FreeGroup α) : mk rels x = FreeGroup.lift of x := FreeGroup.lift_unique _ mk_of

@[simp] theorem toGroup_mk (h : ∀ r ∈ rels, FreeGroup.lift f r = 1) : toGroup h (mk rels x) = FreeGroup.lift f x := rfl

end PresentedGroup

theorem Group.isFinitelyPresented_iff_presentedGroup : IsFinitelyPresented G ↔
    ∃ (n : ℕ) (rels : Set (FreeGroup (Fin n))), rels.Finite ∧ Nonempty (PresentedGroup rels ≃* G) := by
  refine ⟨fun h => ?_, fun ⟨_, _, h, ⟨e⟩⟩ => have := h.to_subtype; .equiv e⟩
  obtain ⟨n, rels, h, ⟨e⟩⟩ := IsFinitelyPresented.exists_mulEquiv_presentedGroup (G := G)
  exact ⟨n, rels, h, ⟨e.symm⟩⟩

theorem Group.residuallyFinite_iff_exists_normal :
    ResiduallyFinite G ↔ ∀ g : G, g ≠ 1 → ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ g ∉ N :=
  residuallyFinite_iff_exists_finiteIndex.trans <| forall₂_congr fun _ _ =>
    ⟨fun ⟨H, _, h⟩ => ⟨H.normalCore, inferInstance, inferInstance, fun e => h (H.normalCore_le e)⟩,
      fun ⟨N, _, h⟩ => ⟨N, h⟩⟩

namespace BraidGroup

variable {n : ℕ} {i j : Fin (n - 1)}

theorem braid (h : i.val + 1 = j.val) : σ i * σ j * σ i = σ j * σ i * σ j := by
  simpa using PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := relators n) (.inl ⟨i, j, h, rfl⟩)

theorem commute (h : i.val + 1 < j.val) : σ i * σ j = σ j * σ i := by
  simpa using PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := relators n) (.inr ⟨i, j, h, rfl⟩)

/-- The homomorphism given by images of the generators that satisfy Artin's relations. -/
def lift (f : Fin (n - 1) → G) (braid : ∀ i j : Fin (n - 1), i.val + 1 = j.val → f i * f j * f i = f j * f i * f j)
    (commute : ∀ i j : Fin (n - 1), i.val + 1 < j.val → f i * f j = f j * f i) : BraidGroup n →* G :=
  PresentedGroup.toGroup (f := f) <| by
    rintro _ (⟨i, j, h, rfl⟩ | ⟨i, j, h, rfl⟩) <;> simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one]
    exacts [braid i j h, commute i j h]

@[simp] theorem lift_σ (f : Fin (n - 1) → G) (h h') (i : Fin (n - 1)) : lift f h h' (σ i) = f i :=
  PresentedGroup.toGroup.of _

/-- The permutation of the strands: `σ i` exchanges `i` and `i + 1`. -/
def toPerm (n : ℕ) : BraidGroup n →* Equiv.Perm (Fin n) :=
  lift (fun i => Equiv.swap ⟨i, by omega⟩ ⟨i + 1, by omega⟩)
    (fun i j h => Equiv.ext fun x => Fin.val_injective <| by
      simp only [Equiv.Perm.mul_apply, Fin.val_injective.map_swap, ← h]
      simp only [Equiv.swap_apply_def]
      grind)
    fun i j h => Equiv.ext fun x => Fin.val_injective <| by
      simp only [Equiv.Perm.mul_apply, Fin.val_injective.map_swap]
      simp only [Equiv.swap_apply_def]
      grind

@[simp] theorem toPerm_σ (i : Fin (n - 1)) : toPerm n (σ i) = Equiv.swap ⟨i, by omega⟩ ⟨i + 1, by omega⟩ := lift_σ ..

/-- The number of positive crossings minus the number of negative ones. -/
def exponentSum (n : ℕ) : BraidGroup n →* Multiplicative ℤ :=
  lift (fun _ => .ofAdd 1) (fun _ _ _ => rfl) fun _ _ _ => rfl

@[simp] theorem exponentSum_σ (i : Fin (n - 1)) : exponentSum n (σ i) = .ofAdd 1 := lift_σ ..

end BraidGroup
