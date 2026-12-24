import AnyHardCode.Advice.Derivation.Claims
import AnyHardCode.Advice.Derivation.Giant.Setting

/-! # Claims about a few points

The line `G.moves g W` says that some symmetry moves the points of `W` as `g` does. It is the paper's literal of an injection.
Such claims can be restricted, composed, divided and extended to further points. -/

noncomputable section
namespace AnyHardCode.Advice.Giant
open Complexity Equiv Finset PermGroups
open scoped Pointwise

variable (G : Giant) {g g' g'' : Perm G.Ω} {W W' W'' : Finset G.Ω}

/-- Some symmetry agrees with `g` on `W`. -/
@[efficient] def moves (g : Perm G.Ω) (W : Finset G.Ω) : Line F2 := claim G.x (G.agreeing g W)

/-! ## The symmetries form a group -/

section
variable {G} {l l' : Perm G.V}

theorem one_mem_agreeing : 1 ∈ G.agreeing 1 W := ⟨1, one_mem _, fun _ _ => rfl⟩

theorem mul_mem_agreeing (agree : ∀ p ∈ W'', p ∈ W' ∧ g' p ∈ W ∧ g (g' p) = g'' p) :
    l ∈ G.agreeing g W → l' ∈ G.agreeing g' W' → l * l' ∈ G.agreeing g'' W''
  | ⟨σ, mem, _⟩, ⟨σ', mem', _⟩ => ⟨σ * σ', mul_mem mem mem', by grind [Perm.mul_apply]⟩

theorem inv_mul_mem_agreeing (agree : ∀ p ∈ W'', p ∈ W' ∧ g'' p ∈ W ∧ g (g'' p) = g' p) :
    l ∈ G.agreeing g W → l' ∈ G.agreeing g' W' → l⁻¹ * l' ∈ G.agreeing g'' W''
  | ⟨σ, mem, _⟩, ⟨σ', mem', _⟩ => ⟨σ⁻¹ * σ', mul_mem (inv_mem mem) mem', fun p _ => Perm.inv_eq_iff_eq.2 (by grind)⟩

theorem agreeing_eq_smul (mem : l ∈ G.agreeing g W) : G.agreeing g W = l • G.agreeing 1 W := Set.ext fun l' =>
  ⟨fun mem' => mem_smul_iff.2 (inv_mul_mem_agreeing (by simp +contextual) mem mem'),
    fun ⟨_, mem', eq⟩ => eq ▸ mul_mem_agreeing (by simp +contextual) mem mem'⟩

theorem isCoset_agreeing : IsCoset (G.agreeing g W) :=
  fun _ ⟨ρ, first, hρ⟩ _ ⟨σ, second, hσ⟩ _ ⟨τ, third, hτ⟩ => ⟨ρ * σ⁻¹ * τ, mul_mem (mul_mem first (inv_mem second)) third,
    fun p mem => smul_eq_of_smul_eq (a := ρ) (b := σ) (c := τ) (hρ p mem) ((hσ p mem).trans (hτ p mem).symm)⟩

end

/-- The identity is a symmetry. -/
@[efficient] def identity (Γ : Line F2) (W : Finset G.Ω) : Γ ⊢ G.moves 1 W := Claim.identity G.x Γ _ one_mem_agreeing

/-- Forgetting some of the points. -/
@[efficient] def widen (agree : ∀ p ∈ W', p ∈ W ∧ g p = g' p) : G.moves g W ⊢ G.moves g' W' :=
  Claim.widen G.x _ _ fun _ => .imp fun _ => .imp_right (by grind)

/-- Applying the second symmetry and then the first. -/
@[efficient] def multiply (agree : ∀ p ∈ W'', p ∈ W' ∧ g' p ∈ W ∧ g (g' p) = g'' p) :
    G.moves g W ⋏ G.moves g' W' ⊢ G.moves g'' W'' :=
  Claim.multiply G.x _ _ _ fun _ mem _ => mul_mem_agreeing agree mem

/-- Applying the second symmetry and undoing the first. -/
@[efficient] def divide (agree : ∀ p ∈ W'', p ∈ W' ∧ g'' p ∈ W ∧ g (g'' p) = g' p) :
    G.moves g W ⋏ G.moves g' W' ⊢ G.moves g'' W'' :=
  Claim.divide G.x _ _ _ fun _ mem _ => inv_mul_mem_agreeing agree mem

/-! ## Extending a symmetry to more points -/

/-- The listed permutations that agree with `g` on `W`. -/
@[efficient] def extensions (g : Perm G.Ω) (W : Finset G.Ω) : Finset (Perm G.Ω) := {φ ∈ G.perms | ∀ p ∈ W, φ p = g p}

variable {G} in
theorem agrees (φ : G.extensions g W) : ∀ p ∈ W, φ.1 p = g p := (mem_filter.1 φ.2).2

/-- The masks `l` for which `l * y` agrees with `g` on `W`. -/
@[efficient] def shifted (y : Perm G.V) (g : Perm G.Ω) (W : Finset G.Ω) : Set (Perm G.V) := (y • (G.agreeing g W)⁻¹)⁻¹

@[simp] theorem mem_shifted {l y : Perm G.V} : l ∈ G.shifted y g W ↔ l * y ∈ G.agreeing g W := by
  simp only [shifted, Set.mem_inv, mem_smul_iff, mul_inv_rev, inv_inv]

/-- Cases on what such a mask does to further points. -/
@[efficient] def extendShifted (y : Perm G.V) (W' : Finset G.Ω) (subset : W ⊆ W') (few : #W' ≤ G.room) :
    claim G.x (G.shifted y g W) ⊢ ⋁ φ : G.extensions g W, claim G.x (G.shifted y φ.1 W') :=
  have coset {g W} : IsCoset (G.shifted y g W) := fun _ ha _ hb _ hc => by
    rw [mem_shifted] at ha hb hc ⊢
    simpa [mul_assoc] using isCoset_agreeing ha hb hc
  Claim.cases G.x _ coset (groupOf (G.shifted y 1 W')) _
    (parts := fun φ l mem => by
      have translate : G.shifted y φ.1 W' = (l * y) • G.shifted y 1 W' := by
        ext
        simp [agreeing_eq_smul (G.mem_shifted.1 mem), mem_smul_iff, mul_assoc]
      exact (coset.eq_smul mem).trans (by rw [translate, groupOf_smul]))
    (union := fun l => by
      simp only [mem_shifted]
      refine ⟨fun ⟨σ, mem, _⟩ => ?_, fun ⟨φ, σ, mem, _⟩ => ⟨σ, mem, by grind [agrees φ]⟩⟩
      obtain ⟨φ, listed, _⟩ := G.exists_mem_perms σ few
      exact ⟨⟨φ, mem_filter.2 ⟨listed, by grind⟩⟩, σ, mem, by grind⟩)

/-- A symmetry does something to the further points too. -/
@[efficient] def extend (W' : Finset G.Ω) (subset : W ⊆ W') (few : #W' ≤ G.room) :
    G.moves g W ⊢ ⋁ φ : G.extensions g W, G.moves φ.1 W' :=
  (G.extendShifted (g := g) 1 W' subset few).cast (by simp [shifted, moves]) (by simp [shifted, moves])

/-! ## The premises -/

open Classical in
/-- The cosets that prescribe the images of at most `t` points. -/
@[efficient] def injections : Finset (Set (Perm G.V)) := (G.perms ×ˢ G.upTo G.degree).image fun p => G.agreeing p.1 p.2

theorem agreeing_congr (same : ∀ p ∈ W, g p = g' p) : G.agreeing g W = G.agreeing g' W := by simp +contextual [agreeing, same]

theorem mem_injections {E : Set (Perm G.V)} : E ∈ G.injections ↔ ∃ g W, #W ≤ G.degree ∧ G.agreeing g W = E := by
  have := G.two_mul_degree_le
  simp only [injections, mem_image, mem_product, mem_upTo, Prod.exists]
  refine ⟨by grind, fun ⟨g, W, few, eq⟩ => ?_⟩
  obtain ⟨φ, listed, same⟩ := G.exists_mem_perms g (W := W) (by omega)
  exact ⟨φ, W, ⟨listed, by omega⟩, (G.agreeing_congr fun p mem => same p (.inl mem)).trans eq⟩

attribute [irreducible] injections

/-- The symmetries are `t`-fold transitive. This is the paper's `All_t`. -/
@[efficient] abbrev transitive : Line F2 := claims G.x G.injections

/-- One of these claims. -/
@[efficient] def premise (g : Perm G.Ω) (W : Finset G.Ω) (few : #W ≤ G.degree) : G.transitive ⊢ G.moves g W :=
  Claim.ofMem G.x _ _ (G.mem_injections.2 ⟨g, W, few, rfl⟩)

/-- All of them, from any claims that include them. -/
@[efficient] def ofClaims (𝓔 : Finset (Set (Perm G.V))) (included : ∀ g W, #W ≤ G.degree → G.agreeing g W ∈ 𝓔) :
    claims G.x 𝓔 ⊢ G.transitive :=
  each fun E => Claim.ofMem G.x 𝓔 E.1 (by grind [G.mem_injections.1 E.2])

end AnyHardCode.Advice.Giant
