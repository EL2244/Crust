import Shared.Algebra.Groups.SemidirectProduct
import TwoRelators.Groups.InfiniteOrder

/-!
# Coordinates in a wreath product

In `N ≀ S`, the group `S` acts on the set `Ω` of coordinates from the left, so conjugation by `s` moves the entry at `s • ω`
to `ω`. The main fact is that a central element of `N`, placed in one coordinate, can be spread over all coordinates by a
product of conjugates, and is then central again.
-/

noncomputable section

namespace TwoRelators

open Function Subgroup SemidirectProduct Classical

variable {G H N S Ω : Type} [Group G] [Group H] [Group N] [Group S] [MulAction S Ω]

/-- The product of the conjugates of `x` by the members of a list. -/
def conjProduct (x : G) (l : List G) : G := (l.map (x ^ᶜ ·)).prod

theorem map_conjProduct (φ : G →* H) (x : G) (l : List G) : φ (conjProduct x l) = conjProduct (φ x) (l.map φ) := by
  simp [conjProduct, map_list_prod, comp_def]

@[simp] theorem one_conjProduct (l : List G) : conjProduct 1 l = 1 := by simp [conjProduct]

@[simp] theorem inl_conj_inr (f : Ω → N) (s : S) : (inl f : WreathProduct N S Ω) ^ᶜ inr s = inl fun ω => f (s • ω) := by
  ext <;> simp [conj, -map_inv]

variable (S) in
/-- The copy of `N` in the coordinate `o`. -/
def coordinate (o : Ω) : N →* WreathProduct N S Ω := inl.comp (MonoidHom.mulSingle (fun _ => N) o)

theorem coordinate_apply (o : Ω) (x : N) : coordinate S o x = inl fun ω => if ω = o then x else 1 :=
  congrArg inl (funext (Pi.mulSingle_apply o x))

theorem coordinate_injective (o : Ω) : Injective (coordinate S o : N → _) := fun x y h => by
  simpa [coordinate_apply] using congrArg (·.left o) h

/-- Different coordinates commute. -/
theorem commute_coordinate {o : Ω} {s : S} (h : s • o ≠ o) (x y : N) :
    Commute (coordinate S o x) (coordinate S o y ^ᶜ inr s) := by
  rw [coordinate_apply, coordinate_apply, inl_conj_inr]
  refine Commute.map (funext fun ω => ?_) inl
  by_cases e : ω = o <;> simp [e, h]

variable {c : N}

theorem coordinate_conj (hc : c ∈ center N) (o : Ω) (g : WreathProduct N S Ω) :
    coordinate S o c ^ᶜ g = inl fun ω => if g.right • ω = o then c else 1 := by
  rw [conj_eq_iff, coordinate_apply]
  ext ω
  · by_cases e : ω = o <;> simp [e, mem_center_iff.1 hc]
  · simp

/-- **Spreading a central element.** If the conjugations by the members of `l` move the coordinate `o` to each coordinate
exactly once, their product has the entry `c` everywhere. So it is central and has infinite order, if `c` does. -/
theorem conjProduct_coordinate (hc : c ∈ center N) (infinite : ¬IsOfFinOrder c) {o : Ω}
    {l : List (WreathProduct N S Ω)} (onto : ∀ ω : Ω, ∃ g ∈ l, g.right • ω = o)
    (once : ∀ ω : Ω, l.Pairwise fun g h => g.right • ω = o → h.right • ω ≠ o) :
    conjProduct (coordinate S o c) l ∈ center _ ∧ ¬IsOfFinOrder (conjProduct (coordinate S o c) l) := by
  have entries : conjProduct (coordinate S o c) l = inl fun ω => if ∃ g ∈ l, g.right • ω = o then c else 1 := by
    clear onto
    induction l with
    | nil => ext <;> simp [conjProduct]
    | cons g l ih =>
      rw [conjProduct, List.map_cons, List.prod_cons, ← conjProduct, ih fun ω => (once ω).of_cons, coordinate_conj hc,
        ← map_mul]
      refine congrArg inl (funext fun ω => ?_)
      by_cases e : g.right • ω = o
      · have : ¬∃ h ∈ l, h.right • ω = o := fun ⟨h, hh, e'⟩ => List.rel_of_pairwise_cons (once ω) hh e e'
        simp [e, this]
      · simp [e]
  simp only [entries, onto, ite_true]
  refine ⟨mem_center_iff.2 fun g => ?_, fun h => infinite ((inl_injective.isOfFinOrder_iff.1 h).apply o)⟩
  ext <;> simp [mem_center_iff.1 hc]

end TwoRelators
