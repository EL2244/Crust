import Shared.Complexity.Boolean.DecisionTree
import Shared.Complexity.Boolean.Switching
import Shared.Complexity.Definitions.ArithCircuit
import Shared.Complexity.Definitions.BranchingProgram
import Shared.Sanity.CircuitSize

/-!
# Tests of trees, branching programs and arithmetic circuits

These theorems test `DecisionTree`, `DNF`, `randomRestriction`, `BranchingProgram`, `ObliviousProgram`, `HasGroupProgram` and
`ArithCircuit`. Parity of `n` bits takes `n` queries, `2 ^ n` leaves, terms of `n` literals and `n` reads of a program, and
`X ^ 2 ^ k` takes `k` operations.
-/

noncomputable section

namespace Complexity.Sanity.CircuitModels

open Cryptography Finset CircuitSize

variable {ι κ β : Type}

/-! ## Decision trees, DNFs and restrictions -/

/-- **Parity of `n` bits takes exactly `n` queries.** -/
theorem tree_parity_iff [Fintype ι] {d : ℕ} : HasDecisionTree (parityOf (ι := ι)) d ↔ Fintype.card ι ≤ d :=
  ⟨fun h => let ⟨_, small, eq⟩ := h.exists_certificate fun _ => false; (card_le_of_settles_parity eq).trans small,
    fun le => (HasDecisionTree.of_dependsOn univ fun _ _ e => congrArg _ (funext fun i => e i (mem_univ i))).mono le⟩

/-- **Parity of `n` bits needs `2 ^ n` leaves.** -/
theorem tree_size_parity [Fintype ι] (T : DecisionTree ι Bool) (h : T.eval = parityOf) : 2 ^ Fintype.card ι ≤ T.size := by
  classical
  have key (T : DecisionTree ι Bool) (A : Finset (ι → Bool))
      (apart : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∃ z, (∀ i, z i = x i ∨ z i = y i) ∧ T.eval z ≠ T.eval x) : A.card ≤ T.size := by
    induction T generalizing A with
    | leaf b => exact card_le_one.2 fun x hx y hy => by_contra fun ne => let ⟨_, _, e⟩ := apart x hx y hy ne; e rfl
    | query i next ih =>
      have part (b : Bool) : (A.filter (· i = b)).card ≤ (next b).size := ih b _ fun x hx y hy ne => by
        obtain ⟨hx, ex⟩ := mem_filter.1 hx
        obtain ⟨hy, ey⟩ := mem_filter.1 hy
        obtain ⟨z, between, e⟩ := apart x hx y hy ne
        have ez : z i = b := (between i).elim (·.trans ex) (·.trans ey)
        exact ⟨z, between, by simpa only [DecisionTree.eval, ex, ez] using e⟩
      rw [← card_filter_add_card_filter_not (s := A) (· i = false)]
      exact Nat.add_le_add (part false) (by simpa using part true)
  simpa using key T univ fun x _ y _ ne => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ne
    refine ⟨Function.update x i (!x i), fun j => ?_, by simp [h, parityOf_flip]⟩
    by_cases e : j = i
    · exact .inr (by subst e; revert hi; rw [Function.update_self]; cases x j <;> cases y j <;> simp)
    · exact .inl (Function.update_of_ne e _ _)

/-- A tree depends on fewer variables than it has leaves. -/
theorem tree_reads_few (T : DecisionTree ι β) :
    ∃ S : Finset ι, #S < T.size ∧ ∀ x y, (∀ i ∈ S, x i = y i) → T.eval x = T.eval y := by
  classical
  induction T with
  | leaf b => exact ⟨∅, Nat.one_pos, fun _ _ _ => rfl⟩
  | query i next ih =>
    choose S few hS using ih
    refine ⟨insert i (S false ∪ S true), ?_, fun x y e => ?_⟩
    · have := (card_insert_le i _).trans (Nat.succ_le_succ (card_union_le (S false) (S true)))
      have := few false
      have := few true
      rw [DecisionTree.size]
      omega
    · rw [DecisionTree.eval, DecisionTree.eval, e i (mem_insert_self _ _)]
      exact hS _ x y fun j hj => e j (mem_insert_of_mem (by revert hj; cases y i <;> simp +contextual))

/-- **A DNF for parity of `n ≥ 1` bits has width at least `n`.** -/
theorem dnf_parity [Fintype ι] [Nonempty ι] {F : DNF ι} {w : ℕ} (width : F.WidthAtMost w) (h : F.eval = parityOf) :
    Fintype.card ι ≤ w := by
  classical
  obtain ⟨x, odd⟩ : ∃ x : ι → Bool, parityOf x = true :=
    ⟨_, (parityOf_flip (fun _ => false) (Classical.arbitrary ι)).trans (by simp [parityOf])⟩
  obtain ⟨T, hT, holds⟩ := List.any_eq_true.1 ((congrFun h x).trans odd)
  refine (card_le_of_settles_parity (S := (T.map Prod.fst).toFinset) (x := x) fun y e => ?_).trans
    ((List.toFinset_card_le _).trans (by simpa using width T hT))
  rw [odd, ← h]
  refine List.any_eq_true.2 ⟨T, hT, List.all_eq_true.2 fun l hl => ?_⟩
  rw [e l.1 (List.mem_toFinset.2 (List.mem_map_of_mem hl))]
  exact List.all_eq_true.1 holds l hl

/-- The empty DNF is false, and the empty term is true. -/
theorem dnf_empty (x : ι → Bool) : DNF.eval [] x = false ∧ DNF.eval [[]] x = true := ⟨rfl, rfl⟩

/-- The probabilities of a random restriction: `p` for each free variable, `(1 - p) / 2` for each fixed one. -/
theorem mass_randomRestriction [Fintype ι] {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (ρ : Restriction ι) :
    (randomRestriction ι p).mass ρ = ∏ i, if ρ i = none then p else (1 - p) / 2 := by
  rw [randomRestriction, Law.mass_pi]
  refine prod_congr rfl fun i _ => ?_
  rw [Law.mass_def, Law.pr_eq, ex_restrictionCell h0 h1]
  rcases ρ i with _ | _ | _ <;> simp [div_eq_mul_inv]

/-! ## Branching programs -/

section
variable {B : BranchingProgram ι β} {x : ι → Bool} {b b' : β} {t t' : ℕ}

/-- A result stays: the bound on the number of reads is an upper bound. -/
theorem outputs_mono (h : B.Outputs x b t) (le : t ≤ t') : B.Outputs x b t' := by
  induction t', le using Nat.le_induction with
  | base => exact h
  | succ t' _ ih =>
    unfold BranchingProgram.Outputs at ih ⊢
    rwa [BranchingProgram.run, ih]

/-- A program has at most one result on an input. -/
theorem outputs_unique (h : B.Outputs x b t) (h' : B.Outputs x b' t') : b = b' :=
  BranchingProgram.Node.sink.inj
    ((outputs_mono h (le_max_left t t')).symm.trans (outputs_mono h' (le_max_right t t')))

/-- An acyclic program has a result on every input, within as many steps as it has nodes. -/
theorem acyclic_outputs (h : B.IsAcyclic) (x : ι → Bool) : ∃ b, B.Outputs x b B.size := by
  have key (t : ℕ) : (∃ b, B.Outputs x b t) ∨ t ≤ B.run x t := by
    induction t with
    | zero => exact .inr (Nat.zero_le _)
    | succ t ih =>
      rcases ih with ⟨b, hb⟩ | le
      · exact .inl ⟨b, outputs_mono hb t.le_succ⟩
      · cases e : B.node (B.run x t) with
        | sink b => exact .inl ⟨b, outputs_mono e t.le_succ⟩
        | query i next =>
          refine .inr ?_
          rw [BranchingProgram.run, e]
          exact Nat.succ_le_of_lt (le.trans_lt (h _ i next e _))
  exact (key B.size).resolve_right (B.run x B.size).2.not_ge

/-- A program that loops has no result. -/
theorem loop_has_no_output (i : ι) :
    ¬(⟨1, 0, fun _ => .query i fun _ => 0⟩ : BranchingProgram ι β).Outputs x b t := nofun

/-- **Time is the number of reads.** A program that answers within `t` steps gives a decision tree of depth `t`. -/
theorem tree_of_outputs {f : (ι → Bool) → β} (h : ∀ x, B.Outputs x (f x) t) : HasDecisionTree f t := by
  have nodes (t : ℕ) : HasDecisionTree (fun x => B.run x t) t := by
    induction t with
    | zero => exact .const _
    | succ t ih =>
      refine (ih.bind (e := 1) (g := fun j x => match B.node j with | .sink _ => j | .query i next => next (x i))
        fun j => ?_).congr fun x => by rw [BranchingProgram.run]; cases B.node (B.run x t) <;> rfl
      cases B.node j with
      | sink _ => exact .const _
      | query i next => exact (HasDecisionTree.input i).map next
  refine ((nodes t).map fun j => match B.node j with | .sink b => b | .query .. => f fun _ => false).congr fun x => ?_
  rw [show B.node (B.run x t) = _ from h x]

end

open BranchingProgram in
/-- A program reads at most one variable for each node. -/
theorem program_reads_few (B : BranchingProgram ι β) :
    ∃ S : Finset ι, #S ≤ B.size ∧ ∀ x y, (∀ i ∈ S, x i = y i) → ∀ t, B.run x t = B.run y t := by
  classical
  let reads (j : Fin B.size) : Finset ι :=
    match B.node j with
    | .sink _ => ∅
    | .query i _ => {i}
  have one (j) : #(reads j) ≤ 1 := by
    unfold reads
    cases B.node j <;> simp
  refine ⟨univ.biUnion reads, card_biUnion_le.trans ((sum_le_sum fun j _ => one j).trans (by simp)), fun x y e t => ?_⟩
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run, run, ih]
    cases h : B.node (B.run y t) with
    | sink => rfl
    | query i next => exact congrArg next (e i (mem_biUnion.2 ⟨B.run y t, mem_univ _, by simp [reads, h]⟩))

/-- The program that keeps the parity of the bits read so far: node `2 l + c` has read `l` bits, of parity `c`. -/
def parityProgram (n : ℕ) : BranchingProgram (Fin n) Bool where
  size := 2 * n + 2
  start := 0
  node j := if h : j.val / 2 < n then
      .query ⟨j / 2, h⟩ fun c => ⟨2 * (j / 2 + 1) + (j + c.toNat) % 2, by omega⟩
    else .sink (j.val % 2 = 1)

/-- **Parity of `n` bits has an acyclic program with `2 n + 2` nodes and `n` reads.** No program does with fewer reads. -/
theorem program_parity (n : ℕ) : ((parityProgram n).IsAcyclic ∧ ∀ x, (parityProgram n).Outputs x (parityOf x) n) ∧
    ∀ (B : BranchingProgram (Fin n) Bool) (t : ℕ), (∀ x, B.Outputs x (parityOf x) t) → n ≤ t := by
  refine ⟨⟨fun j i next e c => ?_, fun x => ?_⟩, fun B t h => by simpa using tree_parity_iff.1 (tree_of_outputs h)⟩
  · simp only [parityProgram] at e
    split_ifs at e
    obtain ⟨-, rfl⟩ := BranchingProgram.Node.query.inj e
    change j.val < 2 * (j.val / 2 + 1) + _
    omega
  · let ones (t : ℕ) := ∑ i ∈ range t, if h : i < n then (x ⟨i, h⟩).toNat else 0
    have key (t : ℕ) (le : t ≤ n) : ((parityProgram n).run x t).val = 2 * t + ones t % 2 := by
      induction t with
      | zero => rfl
      | succ t ih =>
        have ih := ih (by omega)
        have half : ((parityProgram n).run x t).val / 2 = t := by omega
        rw [BranchingProgram.run]
        generalize (parityProgram n).run x t = j at ih half
        subst half
        simp only [parityProgram, dite_eq_left (show j.val / 2 < n by omega), ones, sum_range_succ] at ih ⊢
        omega
    have count : ones n = (univ.filter fun i => x i = true).card := by
      rw [card_filter, sum_fin_eq_sum_range]
      exact sum_congr rfl fun i _ => by split_ifs with h e <;> simp_all
    have := key n le_rfl
    unfold BranchingProgram.Outputs
    generalize (parityProgram n).run x n = j at this
    simp only [parityProgram, dite_eq_right (show ¬j.val / 2 < n by omega), parityOf, ← count, Nat.odd_iff]
    exact congrArg _ (decide_eq_decide.2 (by omega))

/-- The XOR of two bits has an acyclic program of size 5: three inner nodes and two sinks. -/
theorem exists_xor_program : ∃ B : BranchingProgram (Fin 2) Bool, B.size = 5 ∧ B.IsAcyclic ∧
    ∀ u v, B.Outputs ![u, v] (u ^^ v) 2 := by
  refine ⟨⟨5, 0, ![.query 0 (bif · then 2 else 1), .query 1 (bif · then 4 else 3), .query 1 (bif · then 3 else 4),
    .sink false, .sink true]⟩, rfl, fun j i next e b => ?_, fun u v => by cases u <;> cases v <;> rfl⟩
  fin_cases j <;> cases e <;> cases b <;> decide

/-- The first layer of an oblivious program acts first. -/
theorem oblivious_order {S : Type} (i j : ι) (f g : Bool → S → S) (x : ι → Bool) (s : S) :
    ObliviousProgram.run [(i, f), (j, g)] x s = g (x j) (f (x i) s) := rfl

/-- A program over a group reads at most as many variables as it has instructions. Without variables it is empty. -/
theorem groupProgram_reads {G : Type} [Group G] {Φ : (ι → Bool) → G} {n : ℕ} (h : HasGroupProgram Φ n) :
    (∃ S : Finset ι, S.card ≤ n ∧ ∀ x y, (∀ i ∈ S, x i = y i) → Φ x = Φ y) ∧ (IsEmpty ι → n = 0) := by
  classical
  obtain ⟨B, rfl, prod⟩ := h
  refine ⟨⟨(B.map Prod.fst).toFinset, (List.toFinset_card_le _).trans (by simp), fun x y e => ?_⟩, fun _ => ?_⟩
  · rw [← prod, ← prod]
    exact congrArg _ (List.map_congr_left fun l hl => by rw [e l.1 (List.mem_toFinset.2 (List.mem_map_of_mem hl))])
  · cases B with
    | nil => rfl
    | cons l _ => exact isEmptyElim l.1

/-! ## Arithmetic circuits -/

section
open MvPolynomial
variable {R A A' : Type} [CommRing R] [Ring A] [Algebra R A] [Ring A'] [Algebra R A'] (C : ArithCircuit R ι κ)

/-- The value of a gate, from the values of its operands. -/
private theorem value_eq (x : ι → A) (j : Fin C.size) : C.value x j =
    (C.op j).eval (Sum.elim x (Sum.elim (algebraMap R A) fun i : Fin j => C.value x ⟨i, i.2.trans j.2⟩) (C.left j))
      (Sum.elim x (Sum.elim (algebraMap R A) fun i : Fin j => C.value x ⟨i, i.2.trans j.2⟩) (C.right j)) := by
  rw [ArithCircuit.value]

/-- Evaluation commutes with homomorphisms of algebras. -/
theorem arith_map_eval (φ : A →ₐ[R] A') (x : ι → A) (k : κ) : φ (C.eval x k) = C.eval (φ ∘ x) k := by
  have gate (n : ℕ) : ∀ j : Fin C.size, j.val = n → φ (C.value x j) = C.value (φ ∘ x) j := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rintro j rfl
      have read (w : ι ⊕ R ⊕ Fin j) : φ (Sum.elim x (Sum.elim (algebraMap R A) fun i : Fin j => C.value x ⟨i, i.2.trans j.2⟩) w) =
          Sum.elim (φ ∘ x) (Sum.elim (algebraMap R A') fun i : Fin j => C.value (φ ∘ x) ⟨i, i.2.trans j.2⟩) w := by
        rcases w with _ | _ | i
        exacts [rfl, φ.commutes _, ih i i.2 ⟨i, i.2.trans j.2⟩ rfl]
      rw [value_eq, value_eq, ← read, ← read]
      cases C.op j <;> simp [ArithOp.eval]
  unfold ArithCircuit.eval
  rcases C.out k with _ | _ | j
  exacts [rfl, φ.commutes _, gate _ j rfl]

/-- The values of a circuit are the values of the polynomials that it computes, in Mathlib's sense. -/
theorem arith_eval_eq_aeval {A : Type} [CommRing A] [Algebra R A] (x : ι → A) (k : κ) :
    C.eval x k = aeval x (C.eval (X : ι → MvPolynomial ι R) k) := by
  rw [arith_map_eval]
  exact congrArg (C.eval · k) (funext fun i => (aeval_X x i).symm)

end

section
open MvPolynomial
variable {R : Type} [CommRing R]

/-- A circuit with `s` operations computes polynomials of degree at most `2 ^ s`. -/
theorem arith_totalDegree_le (C : ArithCircuit R ι κ) (k : κ) : (C.eval (X (R := R)) k).totalDegree ≤ 2 ^ C.size := by
  cases subsingleton_or_nontrivial R
  · rw [Subsingleton.elim (C.eval X k) 0]
    simp
  have gate (j : Fin C.size) : (C.value (X (R := R)) j).totalDegree ≤ 2 ^ (j.val + 1) := by
    induction j using WellFoundedLT.induction with | _ j ih
    have below (o : ι ⊕ R ⊕ Fin j) : (Sum.elim X (Sum.elim (algebraMap R (MvPolynomial ι R))
        fun i : Fin j => C.value (X (R := R)) ⟨i, i.2.trans j.2⟩) o).totalDegree ≤ 2 ^ j.val := by
      rcases o with i | c | i
      exacts [by simp [Nat.one_le_two_pow], by simp, (ih _ i.2).trans (Nat.pow_le_pow_right two_pos i.2)]
    have := below (C.left j)
    have := below (C.right j)
    rw [ArithCircuit.value, pow_succ]
    cases C.op j
    exacts [(totalDegree_add _ _).trans (by omega), (totalDegree_sub _ _).trans (by omega),
      (totalDegree_mul _ _).trans (by omega)]
  unfold ArithCircuit.eval
  rcases C.out k with i | c | j
  exacts [by simp [Nat.one_le_two_pow], by simp, (gate j).trans (Nat.pow_le_pow_right two_pos j.2)]

/-- Repeated squaring. -/
def squaring (R : Type) (k : ℕ) : ArithCircuit R Unit Unit :=
  let last (j : ℕ) : Unit ⊕ R ⊕ Fin j := if h : 0 < j then .inr (.inr ⟨j - 1, by omega⟩) else .inl ()
  ⟨k, fun _ => .mul, fun j => last j, fun j => last j, fun _ => last k⟩

/-- **`X ^ 2 ^ k` takes exactly `k` operations.** -/
theorem arith_power_iff [Nontrivial R] {k s : ℕ} :
    (∃ C : ArithCircuit R Unit Unit, C.size ≤ s ∧ C.eval (X (R := R)) () = X () ^ 2 ^ k) ↔ k ≤ s := by
  constructor
  · rintro ⟨C, small, eval⟩
    have := arith_totalDegree_le C ()
    rw [eval, totalDegree_X_pow, Nat.pow_le_pow_iff_right one_lt_two] at this
    omega
  · refine fun le => ⟨squaring R k, le, ?_⟩
    have gate (t : ℕ) (lt : t < k) : (squaring R k).value (X (R := R)) ⟨t, lt⟩ = X () ^ 2 ^ (t + 1) := by
      induction t with
      | zero => rw [ArithCircuit.value]; simp [squaring, ArithOp.eval, sq]
      | succ t ih =>
        rw [ArithCircuit.value, pow_succ 2 (t + 1), pow_mul, sq, ← ih (by omega)]
        simp [squaring, ArithOp.eval]
    cases k with
    | zero => simp [ArithCircuit.eval, squaring]
    | succ k => exact gate k k.lt_succ_self

/-- Over a finite field, a circuit may compute a function without computing the polynomial: with no operation, the input
has the values of `X²` on the field of two elements. -/
theorem arith_function_ne_polynomial : (∀ x : Unit → ZMod 2, (squaring (ZMod 2) 0).eval x () = x () ^ 2) ∧
    (squaring (ZMod 2) 0).eval (X (R := ZMod 2)) () ≠ X () ^ 2 := by
  refine ⟨fun x => (by decide : ∀ a : ZMod 2, a = a ^ 2) (x ()), fun e => ?_⟩
  have := arith_totalDegree_le (squaring (ZMod 2) 0) ()
  rw [e, totalDegree_X_pow] at this
  exact absurd this (by decide)

end

end Complexity.Sanity.CircuitModels
