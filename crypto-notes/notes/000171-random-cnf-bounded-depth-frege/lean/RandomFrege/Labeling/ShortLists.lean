import RandomFrege.Labeling.Gate
import RandomFrege.Sensitivity.Lists
/-!
# A gate, repairs included, is still a shallow circuit (Section 11.1)

If the inputs of a gate have simple values and small lists, then so has the gate.
-/
namespace RandomFrege
open Finset
variable {κ : Constants} {ι : Type*}

/-- The value is simple and the list is small. -/
structure Tame (Φ : ι → SparseCNF κ) (e : ∀ i, Signal (Φ i)) : Prop where
  value : SimpleFun Φ fun i => (e i).value
  list : Small Φ fun i => (e i).list

/-- The gate has at most `K` inputs, and they are uniformly tame. -/
structure TameInputs (Φ : ι → SparseCNF κ) (g : ∀ i, List (Signal (Φ i))) : Prop where
  fanIn : ∀ i, (g i).length ≤ (Φ i).fanIn
  tame : Tame (fun p : Σ i, Fin (g i).length => Φ p.1) fun p => (g p.1).get p.2

variable {Φ : ι → SparseCNF κ} {g : ∀ i, List (Signal (Φ i))}

/-- A limit quantifies only over sets of constant size. -/
theorem Simple.whenSpared {P : ∀ i, Point (Φ i).Var → Prop} (h : Simple Φ P) (J : ∀ i, Finset (Φ i).Clause) (lo hi : ℕ) :
    Simple Φ fun i x => WhenSpared x (J i) lo hi (P i) := by
  have shape : Simple Φ fun i x => ∃ B, #B ≤ lo * κ.b ∧ ∀ Y, #Y ≤ hi * κ.b → B ⊆ Y → P i x⟪J i, Y⟫ :=
    .exists_set .vars (.const _) (.forall_set .vars (.const _) (.imp .const ((h.reindex _).pop _)))
  exact shape.congr fun i x => exists_congr fun B => and_congr_right fun _ => forall_congr' fun Y => ⟨flip, flip⟩

namespace TameInputs

theorem quasipoly (h : TameInputs Φ g) : Quasipoly Φ fun i => Fintype.card (Fin (g i).length) :=
  Quasipoly.fanIn.mono (by simpa using h.fanIn)

theorem firstTrue (h : TameInputs Φ g) : SimpleFun Φ fun i => firstTrue (g i) :=
  .findIdx (fun _ e x => Signal.value e x) (Quasipoly.fanIn.mono h.fanIn) (h.tame.value.test fun _ b => b = true)

theorem honest (h : TameInputs Φ g) : SimpleFun Φ fun i => honest (g i) :=
  (h.firstTrue.map fun i n => decide (n < (g i).length)).congr fun _ _ => congrFun honest_eq _

theorem stable (h : TameInputs Φ g) : SimpleIn Φ fun i (p : Finset (Φ i).Clause × Bool) x => Stable (g i) κ.r x p.1 p.2 :=
  .and .const <| .and .allViolated <| .forall_set .clauses (.const _) <| .imp .allViolated <|
    .whenSpared (h.honest.eq.at _) _ 1 2

theorem repaired (h : TameInputs Φ g) : SimpleFun Φ fun i => repaired (g i) := by
  have some : Simple Φ fun i x => ∃ J₀, Stable (g i) κ.r x J₀ true :=
    (Simple.exists_set (P := fun i J₀ x => Stable (g i) κ.r x J₀ true) .clauses (.const κ.r)
      (h.stable.at fun p : Σ i, Finset (Φ i).Clause => (p.2, true))).congr fun _ _ =>
        exists_congr fun _ => ⟨fun stable => ⟨stable.1, stable⟩, And.right⟩
  exact .of_bool (some.congr (by simp [RandomFrege.repaired]))

/-- **Equation (11.1).** The long list has about `K` entries, even when it is united over a ball. -/
theorem long_nearby (h : TameInputs Φ g) (s : ℕ) : Long Φ fun i => nearby s (longList (g i)) := by
  let Z (i) (j : Fin (g i).length) := nearby s ((g i).get j).list
  have small := h.tame.list.nearby s
  have longest := Few.sup (X := fun i j x => #(Z i j x)) h.quasipoly small.few
  have inputs : Long Φ fun i x => univ.biUnion (Z i · x) := by
    refine ⟨.biUnion h.quasipoly .const Z small.mem, _, (Few.of_le 2 fun _ _ => le_rfl).mul longest, fun i x => ?_⟩
    rw [← mul_assoc, ← pow_succ]
    exact (card_biUnion_le_card_mul _ _ _ fun j hj => le_sup (f := fun j => #(Z i j x)) hj).trans
      (Nat.mul_le_mul_right _ (by simpa using (h.fanIn i).trans (fanInFor_lt_two_pow _).le))
  refine ((h.firstTrue.small.nearby s).long.union inputs).congr fun i x C => ?_
  simp only [Z, mem_nearby, longList, mem_union, mem_biUnion]
  grind

theorem longList (h : TameInputs Φ g) : Long Φ fun i => longList (g i) := (h.long_nearby 0).congr (by simp [mem_nearby])

/-- **Equation (11.2).** The short list is short. -/
theorem shortList (h : TameInputs Φ g) : Small Φ fun i => shortList (g i) := by
  have U : Small Φ fun i => repairList (g i) := h.honest.small.union (small_firstPredicted h.longList.mem)
  have φ : Small Φ fun i => selectorList (repairs (g i)) :=
    small_selectorList (P := fun i J₀ x => ∃ u, Stable (g i) κ.r x J₀ u)
    (.ex (.const _) (h.stable.at fun p : Σ _ : Σ i, Finset (Φ i).Clause, Bool => (p.1.2, p.2)))
  exact ((U.nearby _).union (small_firstPredicted U.mem)).union (φ.union h.repaired.small)

end TameInputs

/-- A family may be put together from two tame ones. -/
theorem Tame.either {e e₁ e₂ : ∀ i, Signal (Φ i)} (h₁ : Tame Φ e₁) (h₂ : Tame Φ e₂) (cases : ∀ i, e i = e₁ i ∨ e i = e₂ i) :
    Tame Φ e := by
  classical
  have mem : SimpleIn Φ fun i C x => (e i = e₁ i ∧ C ∈ (e₁ i).list x) ∨ (e i = e₂ i ∧ C ∈ (e₂ i).list x) :=
    .or (.and .const h₁.list.mem) (.and .const h₂.list.mem)
  have value : Simple Φ fun i x => (e i = e₁ i ∧ (e₁ i).value x = true) ∨ (e i = e₂ i ∧ (e₂ i).value x = true) :=
    .or (.and .const (h₁.value.test fun _ b => b = true)) (.and .const (h₂.value.test fun _ b => b = true))
  exact ⟨.of_bool (value.congr fun i x => by have := cases i; grind), .clauses,
    Simple.congr mem fun p x => by have := cases p.1; grind,
    (h₁.list.few.add h₂.list.few).mono fun i x => by rcases cases i with eq | eq <;> simp [eq]⟩

end RandomFrege
