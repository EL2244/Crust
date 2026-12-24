import FregeModP.Background.Indicators
/-! # Expanding a product of functions of degree 1 -/
noncomputable section
namespace FregeModP
open Finset Submodule
variable {p : ℕ} {Ω α ι : Type} {event : ι → Ω → Prop} {A : Set ι}

/-- The functions of degree at most 1 in the indicators of the events `A`. -/
def affineIn (p : ℕ) (event : ι → Ω → Prop) (A : Set ι) : Submodule (ZMod p) (Ω → ZMod p) :=
  span (ZMod p) (insert 1 ((fun i => indicator p (event i)) '' A))

theorem one_mem_affineIn : 1 ∈ affineIn p event A := subset_span (Set.mem_insert _ _)

theorem indicator_mem_affineIn {i : ι} (hi : i ∈ A) : indicator p (event i) ∈ affineIn p event A :=
  subset_span (Set.mem_insert_of_mem _ ⟨i, hi, rfl⟩)

/-- A product of k such functions is a combination of conjunctions of at most k events. So if `g` times each of these
lies in a subspace, then so does `g` times the product. -/
theorem mul_prod_mem_of_affineIn {M : Submodule (ZMod p) (Ω → ZMod p)} {S : Finset α} {f : α → Ω → ZMod p}
    {g : Ω → ZMod p} (affine : ∀ a ∈ S, f a ∈ affineIn p event A)
    (terms : ∀ T : Finset ι, (∀ i ∈ T, i ∈ A) → #T ≤ #S → g * indicator p (fun ω => ∀ i ∈ T, event i ω) ∈ M) :
    g * ∏ a ∈ S, f a ∈ M := by
  classical
  induction S using Finset.induction_on generalizing g with
  | empty => exact mem_of_eq (terms ∅ (by simp) le_rfl) (funext fun ω => by simp)
  | insert a S ha ih =>
    rw [forall_mem_insert] at affine
    rw [card_insert_of_notMem ha] at terms
    suffices affineIn p event A ≤ M.comap (LinearMap.mulLeft (ZMod p) (g * ∏ a ∈ S, f a)) from
      mem_of_eq (f := (g * ∏ a ∈ S, f a) * f a) (this affine.1) (by rw [prod_insert ha]; ring)
    refine span_le.2 ?_
    rintro _ (rfl | ⟨i, hi, rfl⟩)
    · exact mem_of_eq (M := M) (ih affine.2 fun T sub few => terms T sub (by omega)) (mul_one _)
    · refine mem_of_eq (M := M) (ih (g := g * indicator p (event i)) affine.2 fun T sub few => ?_) (mul_right_comm ..)
      have term := terms (insert i T) (by simpa using ⟨hi, sub⟩) ((card_insert_le i T).trans (by omega))
      simpa only [forall_mem_insert, indicator_and, mul_assoc] using term

end FregeModP
