import Shared.Quantum.Entropy.Inequalities

/-! # The entropies of the marginals of a state of many systems -/

noncomputable section
namespace Shared.Quantum
open Matrix Finset
open scoped ComplexOrder
variable {α : Type} [Fintype α] [DecidableEq α] {d : α → Type} [∀ a, Fintype (d a)] {ρ : Op (∀ a, d a)}

local notation "S" => vonNeumannEntropy
attribute [local irreducible] vonNeumannEntropy reduce

theorem marginal_eq_reduce (ρ : Op (∀ a, d a)) (X : Finset α) :
    marginal ρ X = reduce (fun x (a : {a // a ∈ X}) => x a) (fun x (a : {a // a ∉ X}) => x a) ρ :=
  (traceRight_eq_reduce _).trans (reduce_submatrix _ _ ρ (Equiv.piEquivPiSubtypeProd (· ∈ X) d).symm)

theorem posSemidef_marginal (h : ρ.PosSemidef) (X : Finset α) : (marginal ρ X).PosSemidef := posSemidef_traceRight (h.submatrix _)

theorem IsDensity.marginal (h : IsDensity ρ) (X : Finset α) : IsDensity (marginal ρ X) := (h.reindex _).traceRight

/-- The part of a basis state that lies in `X`. -/
private def part (X : Finset α) (x : ∀ a, d a) (a : {a // a ∈ X}) : d a := x a

/-- The function `f` tells two basis states apart exactly when they differ on a system in `X`. -/
def ReadsSystems {A : Type} (f : (∀ a, d a) → A) (X : Finset α) : Prop := ∀ x y, f x = f y ↔ ∀ a ∈ X, x a = y a

section
omit [Fintype α] [∀ a, Fintype (d a)]
variable {A B : Type} {f : (∀ a, d a) → A} {g : (∀ a, d a) → B} {X Y : Finset α}

omit [DecidableEq α] in
private theorem readsSystems_part (X : Finset α) : ReadsSystems (part (d := d) X) X := fun x y => by simp [part, funext_iff]

theorem ReadsSystems.pair (hf : ReadsSystems f X) (hg : ReadsSystems g Y) : ReadsSystems (fun x => (f x, g x)) (X ∪ Y) :=
  fun x y => by simp only [Prod.mk.injEq, hf x y, hg x y, mem_union, or_imp, forall_and]

end

/-- A marginal of a marginal. -/
theorem marginal_eq_reduce_marginal (ρ : Op (∀ a, d a)) {X Y : Finset α} (h : X ⊆ Y) :
    marginal ρ X = reduce (fun (y : ∀ a : {a // a ∈ Y}, d a) (a : {a // a ∈ X}) => (y ⟨a, h a.2⟩ : d a))
      (fun y (a : {a : {a // a ∈ Y} // a.1 ∉ X}) => y a) (marginal ρ Y) := by
  rw [marginal_eq_reduce, marginal_eq_reduce, reduce_reduce]
  refine reduce_congr _ (fun x y => ?_) ρ
  simp only [Prod.mk.injEq, funext_iff, Subtype.forall]
  exact ⟨fun e => ⟨fun a _ => e a, fun a ha => e a fun hX => ha (h hX)⟩,
    fun e a ha => if hY : a ∈ Y then e.1 a hY ha else e.2 a hY⟩

variable [∀ a, DecidableEq (d a)]

theorem vonNeumannEntropy_reduce_eq_marginal {A E : Type} [Fintype A] [DecidableEq A] (h : ρ.PosSemidef)
    {f : (∀ a, d a) → A} {g : (∀ a, d a) → E} {K D : Finset α} (hf : ReadsSystems f K) (hg : ReadsSystems g D) (X : Finset α)
    (hX : ∀ a, (a ∈ K ↔ a ∈ X) ∧ (a ∈ D ↔ a ∉ X)) : S (reduce f g ρ) = S (marginal ρ X) := by
  rw [marginal_eq_reduce]
  refine (vonNeumannEntropy_reduce_congr h (fun x y => ?_) fun x y => ?_).symm
  · simp only [hf x y, funext_iff, Subtype.forall, (hX _).1]
  · simp only [hg x y, funext_iff, Subtype.forall, (hX _).2]

theorem vonNeumannEntropy_marginal_univ (h : ρ.PosSemidef) : S (marginal ρ univ) = S ρ := by
  rw [← vonNeumannEntropy_reduce_eq_marginal h (f := fun x => x) (g := fun _ => ()) (K := univ) (D := ∅)
    (fun x y => by simp [funext_iff]) (fun x y => by simp) univ (by simp), reduce_id_eq_self (by simp)]

theorem vonNeumannEntropy_marginal_le (h : IsDensity ρ) (X : Finset α) :
    S (marginal ρ X) ≤ Real.logb 2 (∏ a ∈ X, Fintype.card (d a) : ℕ) := by
  have := vonNeumannEntropy_le_logb_card (h.marginal X)
  rwa [Fintype.card_pi, prod_coe_sort X fun a => Fintype.card (d a)] at this

theorem vonNeumannEntropy_marginal_empty (h : IsDensity ρ) : S (marginal ρ ∅) = 0 :=
  le_antisymm ((vonNeumannEntropy_marginal_le h ∅).trans (by simp)) (vonNeumannEntropy_nonneg (h.marginal ∅))

/-- In a pure state, complementary sets of systems have the same entropy. -/
theorem vonNeumannEntropy_marginal_compl (ψ : Ket (∀ a, d a)) (X : Finset α) :
    S (marginal (ketbra ψ ψ) Xᶜ) = S (marginal (ketbra ψ ψ) X) := by
  rw [← vonNeumannEntropy_reduce_eq_marginal (posSemidef_ketbra ψ) (readsSystems_part X) (readsSystems_part Xᶜ) X (by simp),
    ← vonNeumannEntropy_reduce_eq_marginal (posSemidef_ketbra ψ) (readsSystems_part Xᶜ) (readsSystems_part X) Xᶜ (by simp),
    vonNeumannEntropy_reduce_ketbra]

/-- Strong subadditivity: the entropy is a submodular function of the set of systems. -/
theorem marginal_strong_subadditivity (h : ρ.PosSemidef) (X Y : Finset α) :
    S (marginal ρ (X ∪ Y)) + S (marginal ρ (X ∩ Y)) ≤ S (marginal ρ X) + S (marginal ρ Y) := by
  have a := readsSystems_part (d := d) (X \ Y)
  have b := readsSystems_part (d := d) (Y \ X)
  have c := readsSystems_part (d := d) (X ∩ Y)
  have e := readsSystems_part (d := d) (X ∪ Y)ᶜ
  refine (add_le_add (vonNeumannEntropy_reduce_eq_marginal h (a.pair (b.pair c)) e _ ?_).ge
    (vonNeumannEntropy_reduce_eq_marginal h c (a.pair (b.pair e)) _ ?_).ge).trans
    ((strong_subadditivity h _ _ _ _).trans (add_le_add (vonNeumannEntropy_reduce_eq_marginal h (a.pair c) (b.pair e) _ ?_).le
      (vonNeumannEntropy_reduce_eq_marginal h (b.pair c) (a.pair e) _ ?_).le)) <;>
  exact fun i => by by_cases hX : i ∈ X <;> by_cases hY : i ∈ Y <;> simp [hX, hY]

/-- Weak monotonicity. -/
theorem marginal_weak_monotonicity (h : ρ.PosSemidef) (X Y : Finset α) :
    S (marginal ρ (X \ Y)) + S (marginal ρ (Y \ X)) ≤ S (marginal ρ X) + S (marginal ρ Y) := by
  have a := readsSystems_part (d := d) (X \ Y)
  have b := readsSystems_part (d := d) (Y \ X)
  have c := readsSystems_part (d := d) (X ∩ Y)
  have e := readsSystems_part (d := d) (X ∪ Y)ᶜ
  refine (add_le_add (vonNeumannEntropy_reduce_eq_marginal h a (b.pair (c.pair e)) _ ?_).ge
    (vonNeumannEntropy_reduce_eq_marginal h b (a.pair (c.pair e)) _ ?_).ge).trans
    ((weak_monotonicity h _ _ _ _).trans (add_le_add (vonNeumannEntropy_reduce_eq_marginal h (a.pair c) (b.pair e) _ ?_).le
      (vonNeumannEntropy_reduce_eq_marginal h (b.pair c) (a.pair e) _ ?_).le)) <;>
  exact fun i => by by_cases hX : i ∈ X <;> by_cases hY : i ∈ Y <;> simp [hX, hY]

theorem marginal_subadditivity (h : IsDensity ρ) (X Y : Finset α) :
    S (marginal ρ (X ∪ Y)) ≤ S (marginal ρ X) + S (marginal ρ Y) :=
  (le_add_of_nonneg_right (vonNeumannEntropy_nonneg (h.marginal _))).trans (marginal_strong_subadditivity h.posSemidef X Y)

/-- The inequality of Araki and Lieb. -/
theorem marginal_araki_lieb (h : IsDensity ρ) (X Y : Finset α) :
    S (marginal ρ (X \ Y)) ≤ S (marginal ρ X) + S (marginal ρ Y) :=
  (le_add_of_nonneg_right (vonNeumannEntropy_nonneg (h.marginal _))).trans (marginal_weak_monotonicity h.posSemidef X Y)

theorem vonNeumannEntropy_marginal_le_sum (h : IsDensity ρ) (X : Finset α) : S (marginal ρ X) ≤ ∑ a ∈ X, S (marginal ρ {a}) := by
  induction X using Finset.induction_on with
  | empty => exact (vonNeumannEntropy_marginal_empty h).le
  | insert a X ha ih =>
    rw [sum_insert ha]
    exact (congrArg (fun Y => S (marginal ρ Y)) (insert_eq a X)).le.trans
      ((marginal_subadditivity h {a} X).trans (add_le_add le_rfl ih))

end Shared.Quantum
