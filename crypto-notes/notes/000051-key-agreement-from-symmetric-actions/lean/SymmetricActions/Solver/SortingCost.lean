import SymmetricActions.Solver.Sorting
import SymmetricActions.Objects
import Shared.Algebra.Groups.Permutations
import Shared.Complexity.PolyTime.Calculus.Matrix
import Shared.Complexity.PolyTime.Calculus.MoreLists

/-! # The sorting takes time `n ^ O(k)`

So does listing the symmetries that move at most `k` points, since they are products of `k` exchanges. -/

noncomputable section
namespace SymmetricActions.Solver
open Equiv Finset Complexity

/-! ## The symmetries that move few points -/

section
variable {n k : ℕ} {X : Type} [MulAction (Perm (Fin n)) X]

/-- The product of `k` exchanges, some of which may be trivial. -/
def swaps (u v : Fin k → Fin n) : Perm (Fin n) := (List.ofFn fun i => swap (u i) (v i)).prod

theorem exists_swaps (pos : 0 < n) {g : Perm (Fin n)} (small : #g.support ≤ k) : ∃ u v : Fin k → Fin n, swaps u v = g := by
  induction k generalizing g with
  | zero => exact ⟨Fin.elim0, Fin.elim0, (Perm.card_support_eq_zero.1 (Nat.le_zero.1 small)).symm⟩
  | succ k ih =>
    obtain ⟨p, smaller⟩ : ∃ p, #(swap p (g p) * g).support ≤ k := by
      by_cases moves : ∃ p, g p ≠ p
      · exact moves.imp fun p moved => Nat.le_of_lt_succ ((Perm.card_support_swap_mul moved).trans_le small)
      · exact ⟨⟨0, pos⟩, by simp [Perm.support, not_exists_not.1 moves]⟩
    obtain ⟨u, v, eq⟩ := ih smaller
    refine ⟨Fin.cons p u, Fin.cons (g p) v, ?_⟩
    rw [swaps] at eq
    simp only [swaps, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.prod_cons, eq, swap_mul_self_mul]

open Classical in
/-- The symmetries of `x` among these products. -/
def smallSymmetries (n k : ℕ) {X : Type} [MulAction (Perm (Fin n)) X] (x : X) : Finset (Perm (Fin n)) :=
  {g ∈ univ.image (fun w : (Fin k → Fin n) × (Fin k → Fin n) => swaps w.1 w.2) | g • x = x}

end

/-! ## Running times -/

variable {α : Type} {e : α → Tree} {n k : α → ℕ}

@[ptime] theorem ptime_first {β : α → Type} [∀ a, Finite (β a)] [∀ a, Coded (β a)] {P : ∀ a, β a → Prop} (h : Listed e β)
    (hP : PDec (ext e β) fun p => P p.1 p.2) : PTime e fun a => first (P a) := by
  unfold first
  ptime

section
variable {E : ∀ a, Claim (n a)} {T : ∀ a, Finset (Claim (n a))}

@[ptime] theorem ptime_matching (hn : PTime e n) (hE : PTime e E) : PTime e fun a => matching (E a) := by
  unfold matching improve Improves
  ptime

@[ptime] theorem ptime_extensions (hn : PTime e n) (hT : PTime e T) (hE : PTime e E) :
    PTime e fun a => extensions (T a) (E a) := by
  unfold extensions
  ptime

@[ptime] theorem ptime_prune (hn : PTime e n) (hk : PTime e k) (hT : PTime e T) : PTime e fun a => prune (k a) (T a) := by
  unfold prune
  ptime

@[ptime] theorem ptime_refinement (hn : PTime e n) (hk : PTime e k) (hT : PTime e T) :
    PTime e fun a => refinement (k a) (T a) := by
  obtain ⟨b, hb, le⟩ := SmallIf.list hT.card.pbound (.mem hT.sorted)
  exact .iterate_of_invariant (P := fun a s => s ⊆ T a) (f := fun a => prune (k a))
    ⟨b, hb, fun a s sub => le a (sorted s) ⟨by simpa using card_le_card sub, fun _ h => mem_sorted.2 (sub (mem_sorted.1 h))⟩⟩
    (fun a i _ => Function.iterate_le_id_of_le_id (f := prune (k a)) (fun _ => filter_subset _ _) i (T a)) (by ptime) hT.card hT

@[ptime] theorem ptime_mark {m : ∀ a, Mark (n a)} (hE : PTime e E) (hm : PTime e m) : PTime e fun a => mark (E a) (m a) := by
  unfold mark
  ptime

variable {same : ∀ a, Comparison (n a) (k a)} {symmetries : ∀ a, Finset (Perm (Fin (n a)))}
  (hn : PTime e n) (hk : PTime e k) (tuples : Listed e fun a => Fin (k a) → Fin (n a))
  (claims : Listed e fun a => {ρ : Claim (n a) // #ρ ≤ k a}) (hsame : PTime e same)
include hn hk tuples claims hsame

@[ptime] theorem ptime_candidates (hE : PTime e E) : PTime e fun a => candidates (same a) (E a) := by
  unfold candidates table
  ptime

@[ptime] theorem ptime_markFreely (hs : PTime e symmetries) (hE : PTime e E) :
    PTime e fun a => markFreely (same a) (symmetries a) (E a) := by
  unfold markFreely IsFree
  ptime [PDec.bex]

@[ptime] theorem ptime_settle (hs : PTime e symmetries) (hE : PTime e E) :
    PTime e fun a => settle (same a) (symmetries a) (E a) := by
  unfold settle
  ptime

@[ptime] theorem ptime_sort {guessed : ∀ a, List (Mark (n a))} (hs : PTime e symmetries) (hg : PTime e guessed) :
    PTime e fun a => sort (same a) (symmetries a) (guessed a) := by
  have : PTime e fun a =>
      candidates (same a) (follow (same a) (symmetries a) (settle (same a) (symmetries a) univ) (guessed a)) := by
    unfold follow
    ptime
  unfold sort className
  ptime

end

theorem listed_claims (hn : PTime e n) (hk : PTime e k) (few : PBound e fun a => (n a + 1) ^ k a) :
    Listed e fun a => {ρ : Claim (n a) // #ρ ≤ k a} :=
  .card_le ((Listed.fin hn).prod (.fin hn)) hk <| (few.mul few).of_le fun a => by
    rw [← mul_pow, Fintype.card_prod, Fintype.card_fin]
    exact Nat.pow_le_pow_left (by linarith [(n a).zero_le]) _

theorem ptime_smallSymmetries {A : Action} (hA : A.IsEfficient) {x : ∀ a, A.Object (n a)} (hn : PTime e n) (hk : PTime e k)
    (tuples : Listed e fun a => Fin (k a) → Fin (n a)) (hx : PTime e x) :
    PTime e fun a => smallSymmetries (n a) (k a) (x a) := by
  unfold smallSymmetries swaps
  ptime [hA.ptime_smul]

end SymmetricActions.Solver
