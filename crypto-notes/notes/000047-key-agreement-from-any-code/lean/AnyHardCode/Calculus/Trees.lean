import AnyHardCode.Tactic.Derive

/-! # Long conjunctions in few rounds

To keep a derivation short, a long conjunction is treated as a balanced binary tree, all nodes of one level side by side. -/

noncomputable section
namespace AnyHardCode
open Complexity

variable {F : Type} [Field F] [Fintype F] [Coded F] {ι κ : Type} [Fintype ι] [Coded ι] [Fintype κ] [Coded κ]

open Classical in
/-- Deriving each new conjunct from one old one, without copying the others. -/
@[efficient] def gather {A : ι → Line F} {B : κ → Line F} (source : κ → ι) (d : ∀ k, A (source k) ⊢ B k) :
    (⋀ i, A i) ⊢ ⋀ k, B k :=
  linear (.all F ι) (.all F κ) source (fun k => k) (fun _ => 1) d fun s c h => by simp [Gate.shares_all.1 h]

open Classical in
/-- Sending each old disjunct to one new one. -/
@[efficient] def scatter {A : ι → Line F} {B : κ → Line F} (target : ι → κ) (d : ∀ i, A i ⊢ B (target i)) :
    (⋁ i, A i) ⊢ ⋁ k, B k :=
  linear (.any F ι) (.any F κ) (fun i => i) target (fun _ => 1) d fun s c h => by
    rw [Gate.shares_any, Finset.sum_comm]
    simpa using h

/-- Sorting the disjuncts into two groups. -/
@[efficient] def separate (A : ι → Line F) (p : ι → Prop) [DecidablePred p] :
    (⋁ i, A i) ⊢ (⋁ i : {i // p i}, A i.1) ⋎ ⋁ i : {i // ¬p i}, A i.1 :=
  let Group (b : Bool) := {i // decide (p i) = b}
  nest (.any F ι) (fun i => A i) (.any F Bool) (fun b => .any F (Group b)) (fun _ i => i.1) (fun _ _ => 1)
    (fun s c h => ⟨fun b => ∑ i : Group b, c i.1, Gate.shares_any.2 ((Fintype.sum_fiberwise _ c).trans (Gate.shares_any.1 h)),
      fun b => by simp only [Gate.shares_any, one_mul]⟩) ≫
  inGate _ (Derivation.onBool (fun b => ⋁ i : Group b, A i.1) (cond · (⋁ i : {i // p i}, A i.1) (⋁ i : {i // ¬p i}, A i.1))
    (scatter (fun i => ⟨i.1, of_decide_eq_true i.2⟩) (B := fun i : {i // p i} => A i.1) fun i => .refl (A i.1))
    (scatter (fun i => ⟨i.1, of_decide_eq_false i.2⟩) (B := fun i : {i // ¬p i} => A i.1) fun i => .refl (A i.1)))

/-- Setting one more case aside. -/
@[efficient] def setAside [DecidableEq ι] (A : ι → Line F) (T : Finset ι) (i : ι) :
    (⋁ j : {j // j ∉ T}, A j.1) ⊢ (⋁ j : {j // j ∉ insert i T}, A j.1) ⋎ A i :=
  separate (fun j : {j // j ∉ T} => A j.1) (fun j => j.1 ≠ i) ≫ inOr
    (scatter (B := fun j : {j // j ∉ insert i T} => A j.1) (fun j => ⟨j.1.1, by simp [j.2, j.1.2]⟩) fun j => .refl (A j.1.1))
    (byCases fun j => .ofEq (congrArg A (not_not.1 j.2)))

/-- Two case analyses at once. -/
@[efficient] def pairCases (A : ι → Line F) (B : κ → Line F) : (⋁ i, A i) ⋏ (⋁ k, B k) ⊢ ⋁ p : ι × κ, A p.1 ⋏ B p.2 :=
  products (.any F ι) (.any F κ) (.any F (ι × κ)) (fun i => A i) (fun k => B k) (·.1) (·.2) fun s c s' c' h h' => by
    rw [Gate.shares_any, ← Gate.shares_any.1 h, ← Gate.shares_any.1 h', Fintype.sum_prod_type, Finset.sum_mul_sum]

/-! ## Balanced trees -/

/-- The sets of leaves that can lie below a node of height `l`. -/
abbrev Block (ι : Type) (l : ℕ) : Type := {J : Finset ι // J.card ≤ 2 ^ l}

/-- Two sets are disjoint and not empty. -/
abbrev Apart (J J' : Finset ι) : Prop := Disjoint J J' ∧ J.Nonempty ∧ J'.Nonempty

variable [DecidableEq ι]

/-- The leaves below node number `v` of height `l`. -/
@[efficient] def block (ι : Type) [Fintype ι] [Coded ι] [DecidableEq ι] (l v : ℕ) : Block ι l :=
  ⟨Finset.univ.filter fun i => (allOf ι).idxOf i / 2 ^ l = v, by
    refine (Finset.card_le_card_of_injOn (fun i => (allOf ι).idxOf i % 2 ^ l) (t := Finset.range (2 ^ l))
      (fun i _ => by simp [Nat.mod_lt]) fun i hi j hj same => idxOf_allOf_injective ?_).trans (by simp)
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi hj same ⊢
    rw [← Nat.div_add_mod (List.idxOf i _) (2 ^ l), hi, same, ← hj, Nat.div_add_mod]⟩

theorem mem_block {l v : ℕ} {i : ι} : i ∈ (block ι l v).1 ↔ (allOf ι).idxOf i / 2 ^ l = v := by simp [block]

theorem block_nonempty {m l v : ℕ} (last : Fintype.card ι = m + 1) (h : v ≤ m / 2 ^ l) : (block ι l v).1.Nonempty :=
  ⟨(allOf ι)[v * 2 ^ l]'(by simpa [last, Nat.lt_succ_iff] using (Nat.le_div_iff_mul_le (Nat.two_pow_pos l)).1 h),
    by simp [mem_block, nodup_allOf.idxOf_getElem]⟩

theorem div_two_pow_succ (m l : ℕ) : m / 2 ^ (l + 1) = m / 2 ^ l / 2 := by rw [Nat.div_div_eq_div_mul, pow_succ]

/-- One level of the tree, whose last leaf has the number `m`. A node with only one child repeats it. -/
@[efficient] def treeLevel (T : Finset ι → Line F) (m l : ℕ) (last : Fintype.card ι = m + 1)
    (merge : ∀ J J' : Block ι l, Apart J.1 J'.1 → (T J.1 ⋏ T J'.1 ⊢ T (J.1 ∪ J'.1))) :
    (⋀ v : Fin (m / 2 ^ l + 1), T (block ι l v).1) ⊢ ⋀ v : Fin (m / 2 ^ (l + 1) + 1), T (block ι (l + 1) v).1 :=
  both
    (gather (fun v : Fin (m / 2 ^ (l + 1) + 1) => ⟨2 * v.1, by have := div_two_pow_succ m l; omega⟩) fun v =>
      .refl (T (block ι l (2 * v.1)).1))
    (gather (fun v : Fin (m / 2 ^ (l + 1) + 1) => ⟨min (2 * v.1 + 1) (m / 2 ^ l), by omega⟩) fun v =>
      .refl (T (block ι l (min (2 * v.1 + 1) (m / 2 ^ l))).1)) ≫
  distribute _ _ _ ≫ inGate _ fun v =>
    if two : 2 * v.1 < m / 2 ^ l then
      (merge _ _ ⟨Finset.disjoint_left.2 fun i => by simp only [mem_block]; omega, block_nonempty last two.le,
        block_nonempty last (min_le_right ..)⟩).cast rfl
        (congrArg T (Finset.ext fun i => by simp only [Finset.mem_union, mem_block, div_two_pow_succ]; omega))
    else left.cast rfl <| congrArg T <| Finset.ext fun i => by
      have := Nat.div_le_div_right (c := 2 ^ l) (Nat.le_of_lt_succ ((idxOf_allOf_lt i).trans_eq last))
      simp only [mem_block, div_two_pow_succ]
      omega

/-- Merging the conjuncts along a balanced tree of height `depth`. -/
@[efficient] def treeFold (T : Finset ι → Line F) (depth : ℕ) (pos : 0 < Fintype.card ι) (fits : Fintype.card ι ≤ 2 ^ depth)
    (merge : ∀ (l : Fin depth) (J J' : Block ι l), Apart J.1 J'.1 → (T J.1 ⋏ T J'.1 ⊢ T (J.1 ∪ J'.1))) :
    (⋀ i, T {i}) ⊢ T Finset.univ :=
  gather (B := fun v : Fin ((Fintype.card ι - 1) / 2 ^ 0 + 1) => T (block ι 0 v).1)
    (fun v => (allOf ι).get ⟨v.1, by have := v.2; simp at this ⊢; omega⟩)
    (fun v => .ofEq <| congrArg T <| Finset.ext fun i => by
      rw [Finset.mem_singleton, mem_block, ← idxOf_allOf_injective.eq_iff]
      simp [nodup_allOf.idxOf_getElem]) ≫
  .iterate (fun l => ⋀ v : Fin ((Fintype.card ι - 1) / 2 ^ l + 1), T (block ι l v).1) depth
    (fun l => treeLevel T _ l (by omega) (merge l)) ≫
  (conjunct _ ⟨0, Nat.succ_pos _⟩).cast rfl
    (congrArg T (Finset.eq_univ_of_forall fun i => mem_block.2 (Nat.div_eq_of_lt ((idxOf_allOf_lt i).trans_le fits))))

/-! ## Moving a disjunct out of a conjunction -/

/-- Two conjunctions as one. -/
@[efficient] def concat (A : ι → Line F) (J J' : Finset ι) : (⋀ i : J, A i.1) ⋏ (⋀ i : J', A i.1) ⊢ ⋀ i : ↥(J ∪ J'), A i.1 :=
  pairUp _ _ _ _ ≫ relax _ (.all F (J ⊕ J')) _ (fun s c h => by simpa using h) ≫
  gather (fun i : ↥(J ∪ J') => if h : i.1 ∈ J then .inl ⟨i.1, h⟩ else .inr ⟨i.1, (Finset.mem_union.1 i.2).resolve_left h⟩)
    fun i => .ofEq (by split_ifs <;> rfl)

/-- If each conjunct has the alternative `Y`, then so has the conjunction. -/
@[efficient] def pullAll (A : ι → Line F) (Y : Line F) (depth : ℕ) (pos : 0 < Fintype.card ι)
    (fits : Fintype.card ι ≤ 2 ^ depth) : (⋀ i, A i ⋎ Y) ⊢ (⋀ i, A i) ⋎ Y :=
  let T (J : Finset ι) := (⋀ i : J, A i.1) ⋎ Y
  let leaf (i : ι) : A i ⋎ Y ⊢ T {i} :=
    inOr (each fun j : ({i} : Finset ι) => .ofEq (congrArg A (Finset.mem_singleton.1 j.2).symm)) (.refl Y)
  let node (J J' : Finset ι) : T J ⋏ T J' ⊢ T (J ∪ J') := derive first & second =>
    first.elim (fun first => second.elim (fun second => .inl (concat A J J' ⟮first, second⟯)) .inr) .inr
  inGate _ leaf ≫ treeFold T depth pos fits (fun _ J J' _ => node J.1 J'.1) ≫
    inOr (gather (A := fun i : Finset.univ => A i.1) (fun i => ⟨i, Finset.mem_univ i⟩) fun i => .refl (A i)) (.refl Y)

end AnyHardCode
