import LpnToLwe.Basic.Affine

/-!
# A tape as two stacks of tables

The contents of a tape are too numerous for each to have its own mask. A *table* replaces a node by the `d` nodes that
its key selects, and a stack of `n` words is stored as the product of their tables, applied to a fixed root. It is a sum
of `d ^ n` nodes. A column of the matrix removes one table from one stack and applies one to the other, for a single
pair of nodes. So `d ^ g` columns make one move on a tape of `g` words.
-/

noncomputable section
namespace LpnToLwe.Relation
open Finset Pointwise

variable {G Col V K ι : Type} [AddCommGroup G] {col : Col → G} {m n d g age : ℕ} {x y z x' y' : G}

/-- At most `n` columns, with repetitions, add up to `x - y`. -/
def Leads (col : Col → G) (n : ℕ) (x y : G) : Prop := x - y ∈ n • insert 0 (Set.range col)

namespace Leads

theorem of_eq (h : x = y) : Leads col n x y := by rw [Leads, h, sub_self]; exact Set.zero_mem_nsmul (.inl rfl)

theorem single (c : Col) (h : col c = x - y) : Leads col 1 x y := by rw [Leads, one_nsmul]; exact .inr ⟨c, h⟩

theorem le (h : Leads col m x y) (le : m ≤ n) : Leads col n x y :=
  Set.nsmul_subset_nsmul_right (Set.mem_insert _ _) le h

theorem congr (h : Leads col n x y) (e : x - y = x' - y') : Leads col n x' y' := by rwa [Leads, ← e]

theorem trans (h : Leads col m x y) (h' : Leads col n y z) : Leads col (m + n) x z := by
  rw [Leads, add_nsmul, ← sub_add_sub_cancel x y z]
  exact Set.add_mem_add h h'

theorem sum (s : Finset ι) {x y : ι → G} (h : ∀ i ∈ s, Leads col n (x i) (y i)) :
    Leads col (#s * n) (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  rw [Leads, ← sum_sub_distrib, mul_nsmul', ← sum_const]
  exact Set.finsetSum_mem_finsetSum _ _ _ h

theorem chain (x : ℕ → G) (h : ∀ t < m, Leads col n (x t) (x (t + 1))) : Leads col (m * n) (x 0) (x m) :=
  ((sum (range m) fun t ht => h t (mem_range.1 ht)).le (by rw [card_range])).congr
    (by rw [← sum_sub_distrib, sum_range_sub'])

end Leads

/-- There is a table for each pass and each word. It gives every node a key. -/
abbrev Tables (d : ℕ) (V : Type) : Type := ℕ → V → Fin d × V → Fin d → V

variable (key : Tables d V)

/-- The sum of `f` over the nodes that replace the node `a`. -/
def pull (age : ℕ) (v : V) (f : Fin d × V → G) (a : Fin d × V) : G := ∑ l, f (l, key age v a l)

variable [NeZero d] [Zero V]

/-- The sum of `f` over the nodes of the stack with the words `σ 0, …, σ (n - 1)`, of which the last is on top. The root
is the node 0. -/
def stack (age : ℕ) (σ : ℕ → V) : ℕ → (Fin d × V → G) → G
  | 0, f => f 0
  | n + 1, f => stack age σ n (pull key age (σ n) f)

variable {key} {σ σ' : ℕ → V} {f f' : Fin d × V → G}

theorem stack_sum (s : Finset ι) (f : ι → Fin d × V → G) :
    stack key age σ n (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, stack key age σ n (f i) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => exact (congrArg (stack key age σ n) (funext fun _ => sum_comm)).trans (ih _)

theorem stack_sub : stack key age σ n (fun a => f a - f' a) = stack key age σ n f - stack key age σ n f' := by
  induction n generalizing f f' with
  | zero => rfl
  | succ n ih => exact (congrArg (stack key age σ n) (funext fun _ => sum_sub_distrib _ _)).trans ih

theorem stack_const (c : G) : stack key age σ n (fun _ => c) = d ^ n • c := by
  induction n generalizing c with
  | zero => exact (one_smul _ c).symm
  | succ n ih => exact (ih (∑ _ : Fin d, c)).trans (by simp [pow_succ, mul_smul])

theorem Leads.stack {k : ℕ} (h : ∀ a, Leads col k (f a) (f' a)) :
    Leads col (d ^ n * k) (stack key age σ n f) (stack key age σ n f') := by
  induction n generalizing f f' k with
  | zero => simpa [Relation.stack] using h 0
  | succ n ih => exact (ih fun a => sum univ fun l _ => h (l, key age (σ n) a l)).le (by simp [pow_succ, mul_assoc])

/-- A pass over the tape takes the words `σ` from one stack and puts the words `σ'` on the other. Before the move `j`, a
pair of nodes has the mask `μ j`. -/
theorem Leads.pass (μ : ℕ → Fin d × V → Fin d × V → G)
    (move : ∀ j n, j + n + 1 = g → ∀ a₁ a₂,
      Leads col 1 (pull key age (σ n) (μ j a₁) a₂) (pull key (age + 1) (σ' j) (μ (j + 1) · a₂) a₁)) :
    Leads col (g * d ^ g) (Relation.stack key age σ g (μ 0 0)) (Relation.stack key (age + 1) σ' g (μ g · 0)) := by
  have := chain (col := col) (m := g) (n := d ^ g)
    (fun j => Relation.stack key (age + 1) σ' j fun a₁ => Relation.stack key age σ (g - j) (μ j a₁)) fun j hj => by
      obtain ⟨n, total⟩ : ∃ n, j + n + 1 = g := ⟨g - (j + 1), by omega⟩
      have := Leads.stack (key := key) (age := age + 1) (σ := σ') (n := j) fun a₁ =>
        Leads.stack (key := key) (age := age) (σ := σ) (n := n) (move j n total a₁)
      simp only [show g - j = n + 1 by omega, show g - (j + 1) = n by omega]
      refine (this.trans (of_eq (n := 0) (congrArg _ (funext fun a₁ => stack_sum _ _)))).le ?_
      rw [add_zero, mul_one, ← pow_add]
      exact Nat.pow_le_pow_right (NeZero.pos d) (by omega)
  simpa only [Nat.sub_self, Nat.sub_zero, Relation.stack] using this

end LpnToLwe.Relation
