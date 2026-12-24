import DepthHierarchy.Arithmetic.Provable.Clauses
import Shared.LinearAlgebra.Growth
/-!
# The lifted ordering principles are uniform families (Section 17.2)

Their clauses are visibly Σᵇ₁. Their literals are built from small numbers in at most ten steps, so a term bounds them.
-/
namespace DepthHierarchy.Arithmetic.Provable
open Shared
variable {M : Type} [Numbers M] {V a x y s t : M} {n : ℕ} {C c : Fin 3 → M}

/-- `x` is built in `n` steps from indices of rows and links and from numbers up to `V`. -/
inductive Built (V a : M) : ℕ → M → Prop
  | old {n : ℕ} {x : M} : x ≤ V → Built V a n x
  | row {n : ℕ} {x : M} : x < rows a → Built V a n x
  | index {n : ℕ} {x : M} : x < a → Built V a n x
  | rows {n : ℕ} : Built V a n (rows a)
  | self {n : ℕ} : Built V a n a
  | zero {n : ℕ} : Built V a n 0
  | half {n : ℕ} {x : M} : Built V a n x → Built V a n (half x)
  | succ {n : ℕ} {x : M} : Built V a n x → Built V a (n + 1) (x + 1)
  | pair {n : ℕ} {x y : M} : Built V a n x → Built V a n y → Built V a (n + 1) (pair x y)
  | literal {n : ℕ} {x : M} {b : Bool} : Built V a n x → Built V a (n + 1) (literal x b)

/-- A bound on all that is built in `n` steps. -/
def builtBound (V a : M) : ℕ → M
  | 0 => V + (rows a + a)
  | n + 1 => 2 * pair (builtBound V a n) (builtBound V a n) + 1

theorem likeTerm_builtBound {m : ℕ} {f g : Operation m} (hf : LikeTerm f) (hg : LikeTerm g) :
    ∀ n, LikeTerm fun M _ v => builtBound (f M v) (g M v) n
  | 0 => hf.add (((((LikeTerm.ofNat 10).mul hg).mul hg).add .one).add hg)
  | n + 1 => ((LikeTerm.ofNat 2).mul ((likeTerm_builtBound hf hg n).pair (likeTerm_builtBound hf hg n))).add .one

namespace Built

theorem le (h : Built V a n x) : x ≤ builtBound V a n := by
  have le_pair (x : M) : x ≤ Provable.pair x x := (le_add_of_nonneg_left zero_le).trans (le_add _ 1)
  have grows : Monotone (builtBound V a) :=
    monotone_nat_of_le_succ fun n => ((le_pair _).trans (le_two_mul _)).trans (le_add _ 1)
  have start (n) : V + (Provable.rows a + a) ≤ builtBound V a n := grows n.zero_le
  have rows_le (n) : Provable.rows a ≤ builtBound V a n := ((le_add _ a).trans (le_add_of_nonneg_left zero_le)).trans (start n)
  have self_le (n) : a ≤ builtBound V a n := ((le_add_of_nonneg_left zero_le).trans (le_add_of_nonneg_left zero_le)).trans (start n)
  induction h with
  | old h => exact (h.trans (le_add _ _)).trans (start _)
  | row h => exact h.le.trans (rows_le _)
  | index h => exact h.le.trans (self_le _)
  | rows => exact rows_le _
  | self => exact self_le _
  | zero => exact zero_le
  | half _ ih => exact (half_le _).trans ih
  | succ _ ih => grw [builtBound, ← le_two_mul, ← le_pair, ih]
  | pair _ _ ih ih' => grw [builtBound, ← le_add, ← le_two_mul, pair_le_pair ih ih']
  | @literal _ x b _ ih =>
    grw [builtBound, ← le_pair, ← ih]
    cases b
    exacts [le_add _ 1, le_rfl]

theorem nil : Built V a n (tuple []) := zero

theorem cons {l : List M} (hx : Built V a n x) (hl : Built V a n (tuple l)) : Built V a (n + 1) (tuple (x :: l)) := hx.pair hl

theorem natCast {k : ℕ} (h : k ≤ n) : Built V a n k := by
  induction k generalizing n with
  | zero => simpa using zero
  | succ k ih =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 (Nat.zero_lt_of_lt h)
    simpa using (ih (Nat.le_of_succ_le_succ h)).succ

theorem digit (j : Fin 3) : Built V a (n + 2) j.val := natCast (by omega)

theorem bit (b : Bool) : Built V a (n + 1) b.toNat := natCast (b.toNat_le.trans (Nat.le_add_left 1 n))

protected theorem cond (hs : Built V a n s) (ht : Built V a n t) (b : Bool) : Built V a n (bif b then s else t) := by
  cases b <;> assumption

protected theorem ite (hs : Built V a n s) (ht : Built V a n t) : Built V a n (if x = y then s else t) := by
  split <;> assumption

theorem entry (hc : ∀ j, c j ≤ V) (j : Fin 3) : Built V a n (c j) := old (hc j)

theorem triple (hx : Built V a n x) (hy : Built V a n y) (hs : Built V a n s) : ∀ j, Built V a n (![x, y, s] j)
  | 0 => hx
  | 1 => hy
  | 2 => hs

end Built

/-- Shows that a code is `Built`, following the way in which it is written. -/
local macro "is_built" : tactic => `(tactic|
  (simp only [unitClause, precedes, partner, matched, color, value, holds, Chain.table, varChain, clauseChain]
   repeat' with_reducible first
    | apply Built.cons | apply Built.nil | apply Built.triple | apply Built.literal | apply Built.pair | apply Built.succ
    | apply Built.half | apply Built.ite | apply Built.cond | apply Built.digit | apply Built.bit
    | apply Built.zero | apply Built.self | apply Built.rows
    | (apply Built.row; assumption) | (apply Built.index; assumption) | (apply Built.old; assumption)
    | (apply Built.entry; assumption)))

theorem OrderingClause.built (h : OrderingClause a C) (k : Fin 3) : Built 0 a 10 (C k) := by
  obtain ⟨x, hx, rfl | ⟨y, hy, z, hz, rfl⟩ | rfl | ⟨j, hj, rfl⟩ | rfl⟩ := h <;> is_built

theorem LiftClause.built {η : Family} (h : LiftClause η a C) (k : Fin 3) : Built (η.bound a) a 10 (C k) := by
  obtain ⟨r, hr, w, hw, u, -, w', -, -, rfl⟩ | ⟨y, hy, h⟩ | h := h
  · is_built
  · obtain ⟨i, hi, r, hr, b, (rfl | ⟨s, hs, rfl⟩ | rfl) | ⟨s, hs, s', hs', -, rfl⟩ | ⟨s, hs, w, hw, rfl⟩⟩ := h <;> is_built
  · obtain ⟨c, hc, h⟩ := h.exists
    have small := η.le_bound hc
    obtain ⟨r, hr, rfl⟩ | ⟨j, h | ⟨i, hi, r, hr, s, hs, b, rfl⟩⟩ := h
    · is_built
    · obtain ⟨i, hi, r, hr, b, (rfl | ⟨s, hs, rfl⟩ | rfl) | ⟨s, hs, s', hs', -, rfl⟩ | ⟨s, hs, w, hw, rfl⟩⟩ := h <;> is_built
    · is_built

/-- The ordering principles `OP a`. -/
def orderings : Family where
  Has := OrderingClause
  bound a := builtBound 0 a 10
  has_definable := by
    simp only [OrderingClause, Split, unitClause, precedes]
    definable
  bound_likeTerm a := likeTerm_builtBound .zero (.var a) 10
  le_bound h j := (h.built j).le

theorem liftClause_definable (η : Family) (a x y z : Fin n) :
    Definable 1 true fun _ _ _ v => LiftClause η (v a) ![v x, v y, v z] := by
  simp only [LiftClause, Family.Some, RootClause, ChainClause, ValueClause, RowClause, Split, unitClause, partner, matched, color,
    value, holds, Chain.table, varChain, clauseChain, rows]
  definable

/-- The family whose `a`th member is `lift a a` of the `a`th member of `η`. -/
def Family.lift (η : Family) : Family where
  Has := LiftClause η
  bound a := builtBound (η.bound a) a 10
  has_definable := liftClause_definable η
  bound_likeTerm a := likeTerm_builtBound (η.bound_likeTerm a) (.var a) 10
  le_bound h j := (h.built j).le

/-- The family `η_d`. -/
def etaFamily : ℕ → Family
  | 0 => orderings
  | d + 1 => (etaFamily d).lift

/-- In the natural numbers, the codes are polynomial in `a`. -/
theorem polyBounded_eta (d : ℕ) : PolyBounded (etaFamily d).bound := by
  have built {f : ℕ → ℕ} (hf : PolyBounded f) (n) : PolyBounded fun a => builtBound (f a) a n := by
    induction n with
    | zero => simp only [builtBound, rows]; fun_prop
    | succ n ih => simp only [builtBound, pair]; fun_prop
  induction d with
  | zero => exact built (.const 0) 10
  | succ d ih => exact built ih 10

end DepthHierarchy.Arithmetic.Provable
