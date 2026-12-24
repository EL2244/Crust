import DeterminantPCP.Definitions
import Shared.Probability.Basic
import Shared.Complexity.PolyTime.Calculus.Matrix
import Shared.Complexity.PolyTime.Search.Numbering

/-!
# Explicit distributions

A distribution is explicit if a polynomial-time algorithm writes a list on which it is uniform (Definition 5.1). Images,
products and mixtures of a constant number of explicit distributions are explicit.

As everywhere in the library's calculus of polynomial time, `a` is the input and `e a` is its code.
-/

noncomputable section

namespace DeterminantPCP

open Complexity

theorem Listing.item_mem_support {β : Type} (l : Listing β) (i : Fin (l.last + 1)) : l.item i ∈ l.random.support :=
  mem_support_law.2 ⟨i, rfl⟩

variable {α : Type} {e : α → Tree} {β γ : α → Type} [∀ a, Coded (β a)] [∀ a, Coded (γ a)]

/-- A polynomial-time algorithm maps the input `a` to a list on which `μ a` is uniform. -/
def Explicit (e : α → Tree) (μ : ∀ a, Law (β a)) : Prop :=
  ∃ l : ∀ a, Listing (β a), PTime e l ∧ ∀ a, (l a).random = μ a

namespace Explicit

variable {μ μ' : ∀ a, Law (β a)} {ν : ∀ a, Law (γ a)}

theorem congr (h : Explicit e μ) (same : ∀ a, μ a = μ' a) : Explicit e μ' := funext same ▸ h

theorem map (h : Explicit e μ) {f : ∀ a, β a → γ a} (hf : PTime (ext e β) fun p => f p.1 p.2) :
    Explicit e fun a => (μ a).map (f a) := by
  obtain ⟨l, hl, same⟩ := h
  exact ⟨fun a => ⟨(l a).last, fun i => f a ((l a).item i)⟩, by polytime, fun a => by simp only [← same]; rfl⟩

theorem uniform [∀ a, Finite (β a)] [∀ a, Nonempty (β a)] (h : Listed e β) : Explicit e fun a => unif (β a) := by
  obtain ⟨φ, hφ⟩ := Listed.exists_equiv (ι := fun a => Fin (Nat.card (β a) - 1 + 1)) (by polytime) h fun a => by
    have : 0 < Nat.card (β a) := Nat.card_pos
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]
    omega
  exact ⟨fun a => ⟨Nat.card (β a) - 1, fun i => φ a i⟩, by polytime, fun a => law_bijective (φ a).bijective⟩

theorem prod (h : Explicit e μ) (h' : Explicit e ν) : Explicit e fun a => (μ a).prod (ν a) := by
  obtain ⟨⟨l, hl, same⟩, l', hl', same'⟩ := h, h'
  refine ((uniform (β := fun a => Fin ((l a).last + 1) × Fin ((l' a).last + 1)) (by polytime)).map
    (f := fun a i => ((l a).item i.1, (l' a).item i.2)) (by polytime)).congr fun a => ?_
  rw [← same, ← same']
  exact law_pair _ _

theorem pi {n : ℕ} {μ : ∀ a, Fin n → Law (β a)} (h : ∀ i, Explicit e fun a => μ a i) :
    Explicit e fun a => Law.pi (μ a) := by
  induction n with
  | zero =>
    refine ((uniform (.const Unit)).map (f := fun a _ => (![] : Fin 0 → β a)) (by polytime)).congr fun a => ?_
    rw [Law.map_const, Law.pi_of_isEmpty]
  | succ n ih =>
    refine (((h 0).prod (ih fun i => h i.succ)).map (f := fun a x => (Fin.cons x.1 x.2 : Fin (n + 1) → β a))
      (by polytime)).congr fun a => ?_
    rw [Law.pi_finCons (μ a)]
    rfl

/-- To sample a mixture, sample all its parts and keep one. -/
theorem mixture {n : ℕ} [NeZero n] {μ : ∀ a, Fin n → Law (β a)} (h : ∀ i, Explicit e fun a => μ a i) :
    Explicit e fun a => (unif (Fin n)).bind (μ a) :=
  (((uniform (.const (Fin n))).prod (pi h)).map (f := fun _ x => x.2 x.1) (by polytime)).congr fun a =>
    Law.ext' fun φ => Law.ex_congr _ fun i => Law.ex_pi_apply (μ a) i φ

end Explicit

end DeterminantPCP
