import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
open Finset
namespace SiblingCounting

/-- An adaptive classical strategy with its coins fixed: it asks, reads the answer, and in the end outputs. -/
inductive Strat (Q A O : Type)
  | ask (q : Q) (k : A → Strat Q A O)
  | done (o : O)

namespace Strat
variable {Q A A' O O' : Type}

/-- the questions asked and the output, against the oracle f -/
def run (f : Q → A) : Strat Q A O → List Q × O
  | ask q k => (q :: (run f (k (f q))).1, (run f (k (f q))).2)
  | done o => ([], o)

/-- the same strategy, with each answer computed from the answer of another oracle -/
def map (a : Q → A' → A) (g : O → O') : Strat Q A O → Strat Q A' O'
  | ask q k => ask q fun r => map a g (k (a q r))
  | done o => done (g o)

theorem run_map (a : Q → A' → A) (g : O → O') (f : Q → A') (T : Strat Q A O) :
    (T.map a g).run f = ((T.run fun q => a q (f q)).1, g (T.run fun q => a q (f q)).2) := by
  induction T with
  | ask q k ih => simp only [map, run, ih]
  | done o => rfl

theorem run_congr {f g : Q → A} (T : Strat Q A O) (h : ∀ q ∈ (T.run f).1, g q = f q) :
    T.run g = T.run f := by
  induction T with
  | ask q k ih =>
    have e : g q = f q := h q (by simp [run])
    simp only [run, e, ih (f q) fun p hp => h p (by simp [run, hp])]
  | done o => rfl
end Strat

open Classical in
/-- the number of points of a finite space at which p holds -/
noncomputable def cnt {Ω : Type*} [Fintype Ω] (p : Ω → Prop) : ℕ := (univ.filter p).card

section
variable {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] {p q : Ω → Prop}
lemma cnt_eq (p : Ω → Prop) [DecidablePred p] : cnt p = (univ.filter p).card := by unfold cnt; convert rfl
lemma cnt_mono (h : ∀ x, p x → q x) : cnt p ≤ cnt q := by
  classical exact card_le_card fun x hx => by simp only [mem_filter, mem_univ, true_and] at hx ⊢; exact h x hx
lemma cnt_split (p q : Ω → Prop) : cnt p = cnt (fun x => p x ∧ q x) + cnt fun x => p x ∧ ¬ q x := by
  classical
  rw [cnt_eq, cnt_eq, cnt_eq, ← card_filter_add_card_filter_not (s := univ.filter p) q, filter_filter, filter_filter]
lemma cnt_or (p q : Ω → Prop) : cnt (fun x => p x ∨ q x) ≤ cnt p + cnt q := by
  rw [cnt_split _ p]
  exact Nat.add_le_add (cnt_mono fun _ h => h.2) (cnt_mono fun _ h => h.1.resolve_left h.2)
lemma cnt_prod (p : Ω × Ω' → Prop) : cnt p = ∑ a, cnt fun b => p (a, b) := by
  classical simp only [cnt_eq, card_filter, Fintype.sum_prod_type]
end

variable {U X V : Type*} [Fintype U] [DecidableEq U] [Fintype X]

/-- x is the vector of secrets, view x is what the forger sees, and A its guess (node, value). The vectors on which
the guess is right, at a node where another value gives the same view, are no more than those on which it is wrong. -/
theorem exact_le_collision (view : (U → X) → V) (A : V → U × X) (Win : V → Prop) :
    cnt (fun x : U → X => Win (view x) ∧ (A (view x)).2 = x (A (view x)).1 ∧
        ∃ v, v ≠ x (A (view x)).1 ∧ view (Function.update x (A (view x)).1 v) = view x)
    ≤ cnt fun x : U → X => Win (view x) ∧ (A (view x)).2 ≠ x (A (view x)).1 := by
  classical
  rw [cnt_eq, cnt_eq]
  refine card_le_card_of_surjOn (fun x => Function.update x (A (view x)).1 (A (view x)).2) ?_
  intro x hx
  obtain ⟨w, e, v, hv, hview⟩ := (mem_filter.1 (mem_coe.1 hx)).2
  have back : Function.update (Function.update x (A (view x)).1 v) (A (view x)).1 (A (view x)).2 = x := by
    rw [Function.update_idem, e, Function.update_eq_self]
  refine ⟨Function.update x (A (view x)).1 v, mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩), ?_⟩
  · rw [hview, Function.update_self, e]
    exact ⟨w, hv.symm⟩
  · show Function.update _ _ _ = x
    rw [hview, back]

/-- The factor 2. The event E and the guesses Q are fixed by the view, and each guessed node has a second value
that gives the same view. Then some guess is wrong on at least half of E. -/
theorem half [Nonempty (U × X)] (view : (U → X) → V) (E : (U → X) → Prop) (Q : (U → X) → U × X → Prop)
    (hE : ∀ x y, view y = view x → E x → E y) (hQ : ∀ x y p, view y = view x → Q x p → Q y p)
    (ex : ∀ x, E x → ∃ p, Q x p)
    (sib : ∀ x p, E x → Q x p → ∃ v, v ≠ x p.1 ∧ view (Function.update x p.1 v) = view x) :
    cnt E ≤ 2 * cnt fun x => E x ∧ ∃ p, Q x p ∧ p.2 ≠ x p.1 := by
  let A : V → U × X := fun v => Classical.epsilon fun p => ∃ y, view y = v ∧ Q y p
  have hA : ∀ x, E x → Q x (A (view x)) := fun x hx => by
    obtain ⟨p, hp⟩ := ex x hx
    obtain ⟨y, e, q⟩ := Classical.epsilon_spec (p := fun p => ∃ y, view y = view x ∧ Q y p) ⟨p, x, rfl, hp⟩
    exact hQ y x _ e.symm q
  rw [Nat.two_mul, cnt_split E fun x => (A (view x)).2 = x (A (view x)).1]
  refine Nat.add_le_add (le_trans (cnt_mono fun x h => ?_) ((exact_le_collision view A
    fun v => ∃ y, view y = v ∧ E y).trans (cnt_mono ?_))) (cnt_mono fun x h => ⟨h.1, _, hA x h.1, h.2⟩)
  · exact ⟨⟨x, rfl, h.1⟩, h.2, sib x _ h.1 (hA x h.1)⟩
  · rintro x ⟨⟨y, e, hy⟩, n⟩
    have := hE y x e.symm hy
    exact ⟨this, _, hA x this, n⟩

#print axioms half
end SiblingCounting
