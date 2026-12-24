import RandomFrege.Search
import RandomFrege.Stacks.Points
import RandomFrege.Subsets
/-!
# Sparse CNFs, moves and balls

The setting of Sections 9 to 11, and Lemma 10.1. The paper has `k = Θ(log n)` and measures everything by `n`. Here
everything is measured by `k`: "polylogarithmic" is `k ^ O(1)` and "polynomial" is `2 ^ O(k)`, and no upper bound on `k`
is needed.
-/
noncomputable section
namespace RandomFrege
open Finset

/-! ## The setting -/

/-- The constants that are fixed in advance. -/
structure Constants where
  /-- The bound in (Overlap). -/
  q : ℕ
  /-- The exponent in (Degree), and in the bound on the number of variables. -/
  c : ℕ
  /-- The circuit has at most `2 ^ (γ k)` gates, -/
  γ : ℕ
  /-- on at most `L` levels. -/
  L : ℕ
  q_pos : 0 < q

namespace Constants
variable (κ : Constants)

/-- One gate resamples at most `r` clauses. -/
def r : ℕ := 2 * (κ.γ + 1)
/-- One argument resamples at most `R` clauses. -/
def R : ℕ := (κ.L + 2) * κ.r
/-- At most `b` variables are spared for one function. -/
def b : ℕ := κ.q * κ.R ^ 2
/-- The radius of the usual ball. -/
def ρ : ℕ := 8 * κ.b

theorem r_pos : 0 < κ.r := by unfold r; omega
theorem two_mul_r_le_R : 2 * κ.r ≤ κ.R := Nat.mul_le_mul_right _ (by omega)
theorem R_pos : 0 < κ.R := Nat.mul_pos (by omega) κ.r_pos
theorem b_pos : 0 < κ.b := Nat.mul_pos κ.q_pos (Nat.pow_pos κ.R_pos)

end Constants

/-- A CNF of logarithmic width `k` that satisfies (Overlap) and (Degree). -/
structure SparseCNF (κ : Constants) where
  Var : Type
  Clause : Type
  [finiteVar : Fintype Var] [finiteClause : Fintype Clause] [equalVar : DecidableEq Var] [equalClause : DecidableEq Clause]
  /-- The variables `S_C` of a clause. -/
  vars : Clause → Finset Var
  /-- The value of a variable that makes its literal in the clause false. -/
  falsifying : Clause → Var → Bool
  k : ℕ
  two_le_k : 2 ≤ k
  card_vars : ∀ C, #(vars C) = k
  logarithmic : Fintype.card Var ≤ 2 ^ (κ.c * k)
  overlap : ∀ C D, C ≠ D → #(vars C ∩ vars D) ≤ κ.q
  degree : ∀ v, #{C | v ∈ vars C} ≤ 2 ^ k * k ^ κ.c

attribute [instance] SparseCNF.finiteVar SparseCNF.finiteClause SparseCNF.equalVar SparseCNF.equalClause

variable {κ : Constants} {Φ : SparseCNF κ}

/-- The fan-in `K` of the gates. -/
abbrev SparseCNF.fanIn (Φ : SparseCNF κ) : ℕ := fanInFor Φ.k

/-- The variables `S_J` of a set of clauses. -/
def varsOf (J : Finset Φ.Clause) : Finset Φ.Var := J.biUnion Φ.vars

variable {C : Φ.Clause} {J J' : Finset Φ.Clause} {A B Y : Finset Φ.Var} {x y z : Point Φ.Var} {s t : ℕ}

theorem mem_varsOf {v : Φ.Var} : v ∈ varsOf J ↔ ∃ C ∈ J, v ∈ Φ.vars C := mem_biUnion

@[simp] theorem varsOf_empty : varsOf (∅ : Finset Φ.Clause) = ∅ := biUnion_empty
@[simp] theorem varsOf_singleton : varsOf {C} = Φ.vars C := singleton_biUnion
@[simp] theorem varsOf_insert : varsOf (insert C J) = Φ.vars C ∪ varsOf J := biUnion_insert
@[simp] theorem varsOf_union : varsOf (J ∪ J') = varsOf J ∪ varsOf J' := union_biUnion

/-! ## Consequences of (Overlap) -/

theorem card_shared_le (h : Disjoint J J') : #(varsOf J ∩ varsOf J') ≤ #J * #J' * κ.q := by
  have cover : varsOf J ∩ varsOf J' ⊆ (J ×ˢ J').biUnion fun p => Φ.vars p.1 ∩ Φ.vars p.2 := by
    intro v hv
    simp only [mem_inter, mem_varsOf] at hv
    obtain ⟨⟨C, hC, vC⟩, D, hD, vD⟩ := hv
    exact mem_biUnion.2 ⟨(C, D), mem_product.2 ⟨hC, hD⟩, mem_inter.2 ⟨vC, vD⟩⟩
  rw [← card_product]
  exact (card_le_card cover).trans (card_biUnion_le_card_mul _ _ _ fun p hp =>
    Φ.overlap _ _ fun e => disjoint_left.1 h (mem_product.1 hp).1 (e ▸ (mem_product.1 hp).2))

theorem card_shared_le_b (h : Disjoint J J') (hJ : #J ≤ κ.R) (hJ' : #J' ≤ κ.R) : #(varsOf J ∩ varsOf J') ≤ κ.b :=
  calc _ ≤ κ.R * κ.R * κ.q := (card_shared_le h).trans (by gcongr)
    _ = κ.b := by unfold Constants.b; ring

theorem card_shared_clause_le (h : C ∉ J) : #(varsOf J ∩ Φ.vars C) ≤ #J * κ.q := by
  simpa using card_shared_le (disjoint_singleton_right.2 h)

/-- A few clauses have nearly all their variables to themselves. -/
theorem le_card_varsOf (J : Finset Φ.Clause) : #J * Φ.k ≤ #(varsOf J) + κ.q * #J ^ 2 := by
  induction J using Finset.induction_on with
  | empty => simp
  | insert C J new ih =>
    have shared := card_shared_clause_le new
    have count := card_union_add_card_inter (varsOf J) (Φ.vars C)
    rw [Φ.card_vars] at count
    rw [card_insert_of_notMem new, varsOf_insert, union_comm]
    nlinarith

/-- The clauses that have more than `q` of their variables in `A`. -/
def heavyClauses (A : Finset Φ.Var) : Finset Φ.Clause := {C | κ.q < #(Φ.vars C ∩ A)}

/-- There are few of them, because any `q + 1` variables lie in at most one clause. -/
theorem card_heavyClauses_le (A : Finset Φ.Var) : #(heavyClauses A) ≤ (#A + 1) ^ (κ.q + 1) := by
  have pick (C : Φ.Clause) (h : C ∈ heavyClauses A) : ∃ B ⊆ Φ.vars C ∩ A, #B = κ.q + 1 :=
    exists_subset_card_eq (mem_filter.1 h).2
  choose! B sub size using pick
  refine (card_le_card_of_injOn B (fun C hC => ?_) fun C hC D hD same => ?_).trans (card_subsetsUpTo_le _ A)
  · exact mem_subsetsUpTo.2 ⟨(sub C hC).trans inter_subset_right, (size C hC).le⟩
  · by_contra ne
    have := (card_le_card (subset_inter ((sub C hC).trans inter_subset_left)
      (same ▸ (sub D hD).trans inter_subset_left))).trans (Φ.overlap C D ne)
    rw [size C hC] at this
    omega

/-! ## Resampling -/

def Violated (x : Point Φ.Var) (C : Φ.Clause) : Prop := ∀ v ∈ Φ.vars C, x v 0 = Φ.falsifying C v

def AllViolated (x : Point Φ.Var) (J : Finset Φ.Clause) : Prop := ∀ C ∈ J, Violated x C

/-- The point `x[C]`. -/
def resample (x : Point Φ.Var) (C : Φ.Clause) : Point Φ.Var := pop (Φ.vars C) x

/-- The point `x[J,Y]`: the clauses `J` are resampled together, and the variables `Y` are spared. -/
def resampleSparing (x : Point Φ.Var) (J : Finset Φ.Clause) (Y : Finset Φ.Var) : Point Φ.Var := pop (varsOf J \ Y) x

@[inherit_doc] scoped notation:max x:max "⟪" C "⟫" => resample x C
@[inherit_doc] scoped notation:max x:max "⟪" J ", " Y "⟫" => resampleSparing x J Y

@[simp] theorem allViolated_empty : AllViolated x ∅ := by simp [AllViolated]
@[simp] theorem allViolated_singleton : AllViolated x {C} ↔ Violated x C := by simp [AllViolated]
@[simp] theorem allViolated_insert : AllViolated x (insert C J) ↔ Violated x C ∧ AllViolated x J := by simp [AllViolated]

theorem AllViolated.subset (h : AllViolated x J) (sub : J' ⊆ J) : AllViolated x J' := fun C hC => h C (sub hC)

theorem AllViolated.union (h : AllViolated x J) (h' : AllViolated x J') : AllViolated x (J ∪ J') :=
  forall_mem_union.2 ⟨h, h'⟩

theorem violated_pop (h : ∀ v ∈ Φ.vars C, v ∉ A) : Violated (pop A x) C ↔ Violated x C :=
  forall₂_congr fun v hv => by rw [pop_of_notMem (h v hv)]

/-! ## Moves and balls -/

/-- The moves. Staying put counts as one, so that "at most `s` moves" is "`s` moves". -/
inductive Move (Φ : SparseCNF κ)
  | stay
  | pop (v : Φ.Var)
  | push (v : Φ.Var) (b : Bool)
  | resample (C : Φ.Clause)

open Classical in
def Move.act : Move Φ → Point Φ.Var → Point Φ.Var
  | .stay, x => x
  | .pop v, x => RandomFrege.pop {v} x
  | .push v b, x => RandomFrege.push {v} (fun _ => b) x
  | .resample C, x => if Violated x C then x⟪C⟫ else x

def Move.kinds : Unit ⊕ Φ.Var ⊕ (Φ.Var × Bool) ⊕ Φ.Clause ≃ Move Φ where
  toFun := Sum.elim (fun _ => .stay) (Sum.elim .pop (Sum.elim (fun p => .push p.1 p.2) .resample))
  invFun
    | .stay => .inl ()
    | .pop v => .inr (.inl v)
    | .push v b => .inr (.inr (.inl (v, b)))
    | .resample C => .inr (.inr (.inr C))
  left_inv := by rintro (_ | _ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _ | _) <;> rfl

instance : Fintype (Move Φ) := .ofEquiv _ Move.kinds

open Classical in
/-- The points that can be reached from `x` by at most `s` moves. -/
def ball : ℕ → Point Φ.Var → Finset (Point Φ.Var)
  | 0, x => {x}
  | s + 1, x => univ.biUnion fun μ : Move Φ => ball s (μ.act x)

@[simp] theorem mem_ball_zero : y ∈ ball 0 x ↔ y = x := by simp [ball]

theorem mem_ball_succ : y ∈ ball (s + 1) x ↔ ∃ μ : Move Φ, y ∈ ball s (μ.act x) := by simp [ball]

theorem ball_mono (h : y ∈ ball s x) (le : s ≤ t) : y ∈ ball t x := by
  induction le with
  | refl => exact h
  | step _ ih => exact mem_ball_succ.2 ⟨.stay, ih⟩

theorem self_mem_ball : x ∈ ball s x := ball_mono (mem_ball_zero.2 rfl) s.zero_le

theorem ball_trans (hy : y ∈ ball s x) (hz : z ∈ ball t y) : z ∈ ball (t + s) x := by
  induction s generalizing x with
  | zero => exact mem_ball_zero.1 hy ▸ hz
  | succ s ih => exact mem_ball_succ.2 ((mem_ball_succ.1 hy).imp fun _ => ih)

/-- Popping more stacks, or pushing their bits back, takes one move for each stack. -/
theorem pop_union_mem_ball (A B : Finset Φ.Var) (x : Point Φ.Var) :
    pop (B ∪ A) x ∈ ball #B (pop A x) ∧ pop A x ∈ ball #B (pop (B ∪ A) x) := by
  induction B using Finset.induction_on with
  | empty => simp
  | insert v B new ih =>
    rw [card_insert_of_notMem new, insert_union]
    by_cases old : v ∈ B ∪ A
    · rw [insert_eq_of_mem old]
      exact ih.imp (ball_mono · (Nat.le_succ _)) (ball_mono · (Nat.le_succ _))
    have popped : pop {v} (pop (B ∪ A) x) = pop (insert v (B ∪ A)) x := by
      rw [pop_pop (B := {v}) fun u hu e => old (mem_singleton.1 e ▸ hu), insert_eq, union_comm]
    have pushed : push {v} (fun _ => x v 0) (pop (insert v (B ∪ A)) x) = pop (B ∪ A) x := by
      rw [push_pop (by simp) (by simp), sdiff_singleton_eq_erase, erase_insert old]
    refine ⟨Nat.add_comm .. ▸ ball_trans ih.1 (mem_ball_succ.2 ⟨.pop v, mem_ball_zero.2 popped.symm⟩),
      mem_ball_succ.2 ⟨.push v (x v 0), ?_⟩⟩
    rw [Move.act, pushed]
    exact ih.2

theorem pop_mem_ball (h : #(B \ A) + #(A \ B) ≤ s) : pop B x ∈ ball s (pop A x) := by
  have out := (pop_union_mem_ball A (B \ A) x).1
  have back := (pop_union_mem_ball B (A \ B) x).2
  rw [sdiff_union_self_eq_union] at out back
  exact ball_mono (ball_trans out (union_comm A B ▸ back)) (by omega)

theorem resampleSparing_mem_ball {Y' : Finset Φ.Var} (h : #Y + #Y' ≤ s) : x⟪J, Y'⟫ ∈ ball s x⟪J, Y⟫ := by
  have differ (Y Y' : Finset Φ.Var) : #((varsOf J \ Y') \ (varsOf J \ Y)) ≤ #Y :=
    card_le_card fun v => by simp only [mem_sdiff]; tauto
  exact pop_mem_ball ((Nat.add_le_add (differ ..) (differ ..)).trans h)

/-- From `x[C]`, resample the other violated clauses in turn. Each needs its shared bits pushed back first. -/
theorem pop_varsOf_mem_ball (violated : AllViolated x J) (other : C ∉ J) :
    pop (varsOf (insert C J)) x ∈ ball (κ.q * (#J * (#J + 2))) x⟪C⟫ := by
  induction J using Finset.induction_on with
  | empty => simp [resample]
  | insert D J new ih =>
    rw [allViolated_insert] at violated
    rw [mem_insert, not_or] at other
    have shared := card_shared_clause_le (C := D) (J := insert C J) (by simp [new, Ne.symm other.1])
    have ih := ih violated.2 other.2
    rw [card_insert_of_notMem other.2] at shared
    rw [insert_comm, varsOf_insert, card_insert_of_notMem new]
    generalize varsOf (insert C J) = A at *
    have restored : pop (A \ Φ.vars D) x ∈ ball ((#J + 1) * κ.q) (pop A x) := pop_mem_ball (by
      rwa [sdiff_sdiff_self_left, sdiff_eq_empty_iff_subset.2 sdiff_subset, card_empty, zero_add])
    have resampled : pop (Φ.vars D ∪ A) x ∈ ball 1 (pop (A \ Φ.vars D) x) := mem_ball_succ.2 ⟨.resample D, by
      rw [Move.act, ite_eq_left ((violated_pop fun v hv => by simp [hv]).2 violated.1), resample,
        pop_pop fun v hv => (mem_sdiff.1 hv).2, sdiff_union_self_eq_union, union_comm, mem_ball_zero]⟩
    exact ball_mono (ball_trans (ball_trans ih restored) resampled) (by nlinarith [κ.q_pos])

/-- **Lemma 10.1.** The point `x[J,Y]` is near `x`, and near `x[C]` for each `C` in `J`. -/
theorem reach (violated : AllViolated x J) (hJ : #J ≤ κ.R) (hY : #Y ≤ 7 * κ.b) :
    x⟪J, Y⟫ ∈ ball κ.ρ x ∧ ∀ C ∈ J, x⟪J, Y⟫ ∈ ball κ.ρ x⟪C⟫ := by
  have near (C) (hC : C ∈ J) : x⟪J, Y⟫ ∈ ball (κ.ρ - 1) x⟪C⟫ := by
    have all := pop_varsOf_mem_ball (violated.subset (erase_subset C J)) (notMem_erase C J)
    rw [insert_erase hC, ← sdiff_empty (s := varsOf J)] at all
    refine ball_mono (ball_trans all (resampleSparing_mem_ball (Y := ∅) (s := 7 * κ.b) (by simpa))) ?_
    have : κ.q * (#(J.erase C) + 1) ^ 2 ≤ κ.b := by
      rw [card_erase_add_one hC, Constants.b]
      gcongr
    have : κ.q * (#(J.erase C) * (#(J.erase C) + 2)) < κ.b := by nlinarith [κ.q_pos]
    unfold Constants.ρ
    omega
  refine ⟨?_, fun C hC => ball_mono (near C hC) (Nat.sub_le ..)⟩
  obtain rfl | ⟨C, hC⟩ := J.eq_empty_or_nonempty
  · simpa [resampleSparing] using self_mem_ball
  · refine ball_mono (s := κ.ρ - 1 + 1) (mem_ball_succ.2 ⟨.resample C, ?_⟩) (by have := κ.b_pos; unfold Constants.ρ; omega)
    rw [Move.act, ite_eq_left (violated C hC)]
    exact near C hC

/-- The union of the sets `W y` over a ball. The paper's `W⁺` is `nearby ρ W`. -/
def nearby {α : Type} (s : ℕ) (W : Point Φ.Var → Finset α) (x : Point Φ.Var) : Finset α :=
  open Classical in (ball s x).biUnion W

theorem mem_nearby {α : Type} {W : Point Φ.Var → Finset α} {u : α} : u ∈ nearby s W x ↔ ∃ y ∈ ball s x, u ∈ W y := by
  simp [nearby]

theorem subset_nearby {α : Type} (W : Point Φ.Var → Finset α) : W x ⊆ nearby s W x :=
  fun _ h => mem_nearby.2 ⟨x, self_mem_ball, h⟩

end RandomFrege
