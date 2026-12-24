import SubgroupMembership.Background.ArtinGroups
import SubgroupMembership.Background.FreeGroups

/-!
# The centre of a right-angled Artin group

The centre is trivial unless some vertex is adjacent to all others. Fix a vertex `v`, and collect its occurrences in `g`
on the left. This writes `g` as a word in the conjugates of `v`, times `g` with `v` erased, and the word depends only on
`g`. If `g` is central and the word is not empty, then the word begins with every conjugate of `v` by another generator.
-/

namespace SubgroupMembership.ArtinGroup

open PresentedGroup (of)
open SemidirectProduct (inl inr)

variable {V : Type} {Γ : SimpleGraph V} {u v : V} {g : ArtinGroup Γ}

/-- Generators that are not adjacent do not commute, as two transpositions show. -/
theorem not_commute (ne : u ≠ v) (far : ¬Γ.Adj u v) : ¬Commute (of u : ArtinGroup Γ) (of v) := fun h => by
  classical
  let f (w : V) : Equiv.Perm (Fin 3) := if w = u then .swap 0 1 else if w = v then .swap 1 2 else 1
  have := h.map <| lift f fun x y adj => by
    have := adj.symm
    unfold f
    split_ifs <;> simp_all
  simp only [lift_of, f, ite_eq_right ne.symm, ite_true] at this
  exact absurd (DFunLike.congr_fun this.eq 0) (by decide)

/-- A group acts by conjugation on the free group that has a letter for each of its elements. -/
def conjLetters (G : Type) [Group G] : G →* MulAut (FreeGroup G) :=
  .mk' (fun g => FreeGroup.freeGroupCongr (MulAut.conj g).toEquiv) fun g h => by
    rw [map_mul]
    exact (FreeGroup.freeGroupCongr_trans _ _).symm

@[simp] theorem conjLetters_apply {G : Type} [Group G] (g : G) (w : FreeGroup G) :
    conjLetters G g w = FreeGroup.map (g * · * g⁻¹) w := rfl

section
variable [DecidableEq V]

/-- Erases the generators in `T`. -/
def erase (T : Finset V) : ArtinGroup Γ →* ArtinGroup Γ :=
  lift (fun w => if w ∈ T then 1 else of w) fun x y adj => by split_ifs <;> simp [commute adj]

/-- Collects the occurrences of `v` on the left. -/
def collect (v : V) : ArtinGroup Γ →* FreeGroup (ArtinGroup Γ) ⋊[conjLetters _] ArtinGroup Γ :=
  have neighbour {w : V} (adj : Γ.Adj v w) :
      Commute (inl (.of (of v)) : FreeGroup (ArtinGroup Γ) ⋊[conjLetters _] ArtinGroup Γ) (inr (of w)) :=
    SemidirectProduct.ext (by simp [← (commute adj).eq]) (by simp)
  lift (fun w => if w = v then inl (.of (of v)) else inr (of w)) fun x y adj => by
    split_ifs with hx hy hy
    exacts [.refl _, neighbour (hx ▸ adj), (neighbour (hy ▸ adj.symm)).symm, (commute adj).map inr]

theorem collect_mul_erase (v : V) (g : ArtinGroup Γ) : FreeGroup.lift id (collect v g).left * erase {v} g = g := by
  let multiply := SemidirectProduct.lift (φ := conjLetters (ArtinGroup Γ)) (FreeGroup.lift id) (.id _) fun g => by ext; simp
  have back : multiply.comp (collect v) = .id _ := PresentedGroup.ext fun w => by
    by_cases h : w = v <;> simp [collect, multiply, h]
  have right : SemidirectProduct.rightHom.comp (collect (Γ := Γ) v) = erase {v} := PresentedGroup.ext fun w => by
    by_cases h : w = v <;> simp [collect, erase, h]
  exact right ▸ DFunLike.congr_fun back g

/-- A central element does not involve a generator that has a non-neighbour. -/
theorem erase_eq_self (central : g ∈ Subgroup.center _) (ne : u ≠ v) (far : ¬Γ.Adj u v) : erase {v} g = g := by
  classical
  suffices (collect v g).left = 1 by simpa [this] using collect_mul_erase v g
  by_contra nontrivial
  obtain ⟨l, t, word⟩ := List.exists_cons_of_ne_nil (mt FreeGroup.toWord_eq_nil_iff.1 nontrivial)
  have begins (c : ArtinGroup Γ) (letter : collect v c = inl (.of c)) : c = l.1 := by
    have := congrArg (fun h => (collect v h).left) (Subgroup.mem_center_iff.1 central c)
    exact head_eq_of_mul_eq (by simpa [letter] using this) word
  refine not_commute ne far (mul_inv_eq_iff_eq_mul.1 ((begins _ ?_).trans (begins _ (by simp [collect])).symm))
  ext <;> simp [collect, ne]

end

/-- The centre is trivial if every vertex has a non-neighbour. -/
theorem center_eq_bot [Fintype V] (far : ∀ v, ∃ u, u ≠ v ∧ ¬Γ.Adj u v) : Subgroup.center (ArtinGroup Γ) = ⊥ := by
  classical
  refine eq_bot_iff.2 fun g central => Subgroup.mem_bot.2 ?_
  have fixed (T : Finset V) : erase T g = g := by
    induction T using Finset.induction_on with
    | empty => exact DFunLike.congr_fun (PresentedGroup.ext (by simp [erase]) : erase (Γ := Γ) ∅ = .id _) g
    | insert v T _ ih =>
      obtain ⟨u, ne, far⟩ := far v
      have : erase (Γ := Γ) (insert v T) = (erase {v}).comp (erase T) := PresentedGroup.ext fun w => by
        by_cases h : w ∈ T <;> simp [erase, h]
      rw [this, MonoidHom.comp_apply, ih, erase_eq_self central ne far]
  have all : erase (Γ := Γ) Finset.univ = 1 := PresentedGroup.ext (by simp [erase])
  rw [← fixed Finset.univ, all, MonoidHom.one_apply]

end SubgroupMembership.ArtinGroup
