import RefutingSat.Dense.Tests.Layers

/-!
# Trees of equations that absorb a variable (Sections 4.3 and 10.1)

A leaf is one equation `(a, u, u')` with `u` in the state. It absorbs `a` and replaces `u` by `u'`. A larger tree takes
one equation `(a, b, c)`, and absorbs `b` and `c` by smaller trees in the two halves of the state. Each node of the tree
has a layer of its own. Everything about trees is proved for `leaf` and carried over by `join`.
-/

noncomputable section
namespace RefutingSat.Dense
open Complexity Finset

/-- A kind of tree, with nodes `P`, for states indexed by `I`. An element of `T` makes all the choices for one tree. The
arguments below are the layers, the variable to be absorbed, and the state. -/
structure Trees (V J P I T : Type) where
  /-- The leaves meet the state. -/
  Fits : (P → Layer V J) → V → (I → V) → T → Prop
  /-- The final state. -/
  next : (P → Layer V J) → V → (I → V) → T → I → V
  /-- The sum of the right sides. -/
  parity : (P → Layer V J) → V → T → F2

namespace Trees
variable {V J P I T : Type}

/-- A leaf chooses an equation, a place in the state, and which neighbor is to be found there. -/
def leaf (V J : Type) (D : ℕ) : Trees V J Unit (Fin D) (J × Fin D × Bool) where
  Fits H a S t := S t.2.1 = neighbor t.2.2 (H () (a, t.1))
  next H a S t := Function.update S t.2.1 (neighbor (!t.2.2) (H () (a, t.1)))
  parity H a t := (H () (a, t.1)).2.2

/-- The layers of the left subtree. That of the root is `H none`. -/
def left (H : Option (P ⊕ P) → Layer V J) (p : P) : Layer V J := H (some (.inl p))

def right (H : Option (P ⊕ P) → Layer V J) (p : P) : Layer V J := H (some (.inr p))

/-- Two trees under a new root. -/
def join (W : Trees V J P I T) : Trees V J (Option (P ⊕ P)) (I ⊕ I) (J × T × T) where
  Fits H a S t := W.Fits (left H) (H none (a, t.1)).1 (S ∘ .inl) t.2.1 ∧
    W.Fits (right H) (H none (a, t.1)).2.1 (S ∘ .inr) t.2.2
  next H a S t := Sum.elim (W.next (left H) (H none (a, t.1)).1 (S ∘ .inl) t.2.1)
    (W.next (right H) (H none (a, t.1)).2.1 (S ∘ .inr) t.2.2)
  parity H a t := (H none (a, t.1)).2.2 + W.parity (left H) (H none (a, t.1)).1 t.2.1 +
    W.parity (right H) (H none (a, t.1)).2.1 t.2.2

variable [Fintype J] [Fintype T] (W : Trees V J P I T)

theorem sum_indicator_pairs (A B : J → T → Prop) : ∑ t : J × T × T, indicator (A t.1 t.2.1 ∧ B t.1 t.2.2) =
    ∑ j, (∑ t, indicator (A j t)) * ∑ t, indicator (B j t) := by
  simp only [Fintype.sum_prod_type, indicator_and, sum_mul_sum]

/-! ## Every tree can be read backwards -/

/-- The number of trees that absorb `a` and lead from `S` to `S'`. -/
def paths (H : P → Layer V J) (a : V) (S S' : I → V) : ℝ := ∑ t, indicator (W.Fits H a S t ∧ W.next H a S t = S')

/-- As many trees lead from one state to another as lead back. -/
def Reversible : Prop := ∀ H a S S', W.paths H a S S' = W.paths H a S' S

theorem reversible_leaf (D : ℕ) : (leaf V J D).Reversible := by
  intro H a S S'
  have undo (S S' : Fin D → V) (i u u') :
      S i = u ∧ Function.update S i u' = S' → S' i = u' ∧ Function.update S' i u = S := by
    rintro ⟨rfl, rfl⟩
    simp
  simp only [paths, Fintype.sum_prod_type, Fintype.sum_bool]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => (add_comm _ _).trans ?_
  congr 2 <;> exact propext ⟨undo _ _ _ _ _, undo _ _ _ _ _⟩

theorem paths_join (H : Option (P ⊕ P) → Layer V J) (a : V) (S S' : I ⊕ I → V) : W.join.paths H a S S' =
    ∑ j, W.paths (left H) (H none (a, j)).1 (S ∘ .inl) (S' ∘ .inl) *
      W.paths (right H) (H none (a, j)).2.1 (S ∘ .inr) (S' ∘ .inr) := by
  refine Eq.trans (sum_congr rfl fun t _ => congrArg _ (propext ?_)) (sum_indicator_pairs _ _)
  simp only [join, funext_iff, Sum.forall]
  exact and_and_and_comm

theorem Reversible.join {W : Trees V J P I T} (h : W.Reversible) : W.join.Reversible := by
  intro H a S S'
  simp only [paths_join]
  exact sum_congr rfl fun j _ => by rw [h (left H), h (right H)]

/-! ## The mean number of trees -/

/-- The number of trees that absorb `a` from the state `S`. -/
def count (H : P → Layer V J) (a : V) (S : I → V) : ℝ := ∑ t, indicator (W.Fits H a S t)

theorem count_leaf (D : ℕ) (H : Unit → Layer V J) (a : V) (S : Fin D → V) :
    (leaf V J D).count H a S = ∑ j, ∑ i, ∑ third, indicator (S i = neighbor third (H () (a, j))) := by
  simp only [count, Fintype.sum_prod_type, leaf]

theorem count_join (H : Option (P ⊕ P) → Layer V J) (a : V) (S₀ S₁ : I → V) : W.join.count H a (Sum.elim S₀ S₁) =
    ∑ j, W.count (left H) (H none (a, j)).1 S₀ * W.count (right H) (H none (a, j)).2.1 S₁ :=
  sum_indicator_pairs (fun j => W.Fits (left H) (H none (a, j)).1 S₀) fun j => W.Fits (right H) (H none (a, j)).2.1 S₁

variable [Fintype V] [Nonempty V] [Finite I]

theorem ex_halves (φ : (I ⊕ I → V) → ℝ) :
    (unif _).ex φ = (unif (I → V)).ex fun S₀ => (unif (I → V)).ex fun S₁ => φ (Sum.elim S₀ S₁) :=
  (ex_unif_equiv (Equiv.sumArrowEquivProdArrow I I V).symm φ).symm.trans (ex_unif_pair _)

theorem ex_slot_eq (i : I) (u : V) : ((unif (I → V)).ex fun S => indicator (S i = u)) = 1 / Fintype.card V :=
  (pr_unif_comp (law_apply (K := fun _ => V) i) (· = u)).trans (pr_unif_eq u)

/-- Whatever the layers are, a variable has `μ` trees on average over the state. -/
def HasMean (μ : ℝ) : Prop := ∀ H a, ((unif (I → V)).ex fun S => W.count H a S) = μ

theorem hasMean_leaf (D : ℕ) : (leaf V J D).HasMean (Fintype.card J * (2 * D / Fintype.card V)) := by
  intro H a
  simp only [count_leaf, Law.ex_sum, ex_slot_eq, sum_const, card_univ, Fintype.card_fin, Fintype.card_bool,
    nsmul_eq_mul]
  push_cast
  ring

theorem HasMean.join {W : Trees V J P I T} {μ : ℝ} (h : W.HasMean μ) : W.join.HasMean (Fintype.card J * μ ^ 2) := by
  intro H a
  rw [ex_halves]
  simp only [count_join, Law.ex_sum, Law.ex_const_mul, Law.ex_mul_const, h _ _, sum_const, card_univ, nsmul_eq_mul, sq]

end Trees
end RefutingSat.Dense
