import Mathlib
open Finset Polynomial
namespace TableFolding
variable {L : Type*} [Field L] [DecidableEq L]

theorem agree (S : Finset L) (g f : L[X]) (n : ℕ) (hg : g.degree < n) (hf : f.degree < n) (h : g ≠ f) :
    (S.filter fun x => g.eval x = f.eval x).card ≤ n - 1 := by
  have hp : g - f ≠ 0 := sub_ne_zero.mpr h
  have hd : (g - f).natDegree < n :=
    (natDegree_lt_iff_degree_lt hp).mpr ((degree_sub_le _ _).trans_lt (max_lt hg hf))
  refine le_trans (card_le_degree_of_subset_roots (p := g - f) ?_) (by omega)
  intro x hx
  have : g.eval x = f.eval x := (mem_filter.mp hx).2
  rw [mem_roots hp, IsRoot, eval_sub, this, sub_self]

omit [DecidableEq L] in
theorem deg_mul (m q : L[X]) (a b : ℕ) (hm : m.degree ≤ a) (hq : q.degree < b) : (m * q).degree < (a + b : ℕ) := by
  refine (degree_mul_le _ _).trans_lt ?_
  by_cases h : m = 0
  · simp [h]
  · rw [Nat.cast_add]
    exact WithBot.add_lt_add_of_le_of_lt (degree_ne_bot.mpr h) hm hq

omit [DecidableEq L] in
/-- completeness of one fold -/
theorem fold_complete (p : L[X]) (b r : L) :
    p.eval b + (r - b) * ((p - C (p.eval b)) /ₘ (X - C b)).eval r = p.eval r := by
  have h : (X - C b) * ((p - C (p.eval b)) /ₘ (X - C b)) = p - C (p.eval b) :=
    mul_divByMonic_eq_iff_isRoot.mpr (by simp [IsRoot])
  have := congrArg (eval r) h
  simp only [eval_mul, eval_sub, eval_X, eval_C] at this
  linear_combination this

variable [Fintype L]

/-- one fold of arity A: a false value survives at most A-1 coins, for any quotient q of degree < A-1 -/
theorem fold_step (p q : L[X]) (A : ℕ) (hA : 1 ≤ A) (hp : p.degree < A) (hq : q.degree < (A - 1 : ℕ)) (b v : L)
    (h : v ≠ p.eval b) : (univ.filter fun r : L => v + (r - b) * q.eval r = p.eval r).card ≤ A - 1 := by
  have hd : (C v + (X - C b) * q : L[X]).degree < (A : WithBot ℕ) := by
    refine (degree_add_le _ _).trans_lt (max_lt (degree_C_le.trans_lt (by exact_mod_cast hA)) ?_)
    have := deg_mul (X - C b) q 1 (A - 1) (by simp [degree_X_sub_C]) hq
    rwa [show 1 + (A - 1) = A by omega] at this
  have := agree univ _ p A hd hp (fun e => h (by rw [← e]; simp))
  simpa using this

/-- binary fold: pair (F0,F1), own bit b, any slope e -/
theorem binary_fold_step (F0 F1 e v : L) (b : Bool) (h : v ≠ if b then F1 else F0) :
    (univ.filter fun r : L => v + (r - if b then 1 else 0) * e = F0 + r * (F1 - F0)).card ≤ 1 := by
  have := fold_step (C (F1 - F0) * X + C F0) (C e) 2 (by omega) degree_linear_lt
    (degree_C_le.trans_lt (by norm_num)) (if b then 1 else 0) v (by cases b <;> simpa using h)
  refine le_trans (card_le_card fun r hr => ?_) this
  have := (mem_filter.mp hr).2
  simp only [mem_filter, mem_univ, true_and, eval_add, eval_mul, eval_C, eval_X]
  linear_combination this

/-- folded table: the first digit ranges over S and is replaced by the coin -/
noncomputable def foldT (S : Finset L) (F : List L → L) (r : L) : List L → L :=
  fun t => (Lagrange.interpolate S id fun d => F (d :: t)).eval r

/-- levels = (domain, own digit); the quotient at each level is any function of the earlier coins -/
def Acc (e : List L) : (lv : List (Finset L × L)) → (List L → L) → L → (List L → L[X]) → (Fin lv.length → L) → Prop
  | [], F, v, _, _ => v = F e
  | (S, b) :: lv, F, v, s, r => b ∈ S ∧ (s []).degree < (S.card - 1 : ℕ) ∧
      Acc e lv (foldT S F (r 0)) (v + (r 0 - b) * (s []).eval (r 0)) (fun l => s (r 0 :: l)) (Fin.tail r)

omit [Field L] [DecidableEq L] in
open Classical in
theorem card_cons (n : ℕ) (P : L → (Fin n → L) → Prop) :
    (univ.filter fun r : Fin (n + 1) → L => P (r 0) (Fin.tail r)).card = ∑ x, (univ.filter (P x)).card := by
  simp only [card_filter]
  rw [← Fintype.sum_prod_type', ← (Fin.consEquiv fun _ => L).sum_comp]
  simp [Fin.consEquiv]

open Classical in
/-- Chain of folds, adaptive prover: a false start value ends true with probability at most sum (|S_l| - 1)/|L| -/
theorem fold_chain (e : List L) (lv : List (Finset L × L)) : ∀ (F : List L → L) (v : L) (s : List L → L[X]),
    v ≠ F (lv.map Prod.snd ++ e) →
    (univ.filter (Acc e lv F v s)).card * Fintype.card L
      ≤ (lv.map fun p => p.1.card - 1).sum * Fintype.card L ^ lv.length := by
  induction lv with
  | nil =>
    intro F v s h
    rw [(filter_eq_empty_iff (p := Acc e [] F v s)).mpr fun r _ hr => h hr]; simp
  | cons p lv ih =>
    obtain ⟨S, b⟩ := p
    intro F v s h
    by_cases hc : b ∈ S ∧ (s []).degree < (S.card - 1 : ℕ)
    swap
    · rw [filter_eq_empty_iff.mpr fun r _ hr => hc ⟨hr.1, hr.2.1⟩]; simp
    have h1 := card_cons lv.length fun x r =>
      Acc e lv (foldT S F x) (v + (x - b) * (s []).eval x) (fun l => s (x :: l)) r
    have h2 : (univ.filter (Acc e ((S, b) :: lv) F v s)).card ≤ _ :=
      le_trans (card_le_card fun r hr => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hr).2.2.2⟩) h1.le
    set t := lv.map Prod.snd ++ e with ht
    have hb := fold_step (Lagrange.interpolate S id fun d => F (d :: t)) (s []) S.card (card_pos.mpr ⟨b, hc.1⟩)
      (Lagrange.degree_interpolate_lt _ (Set.injOn_id _)) hc.2 b v (by
        have := Lagrange.eval_interpolate_at_node (fun d => F (d :: t)) (Set.injOn_id _) hc.1
        rw [id] at this; rw [this]; exact h)
    set q := Fintype.card L with hq
    set B := (lv.map fun p => p.1.card - 1).sum
    refine (Nat.mul_le_mul_right _ h2).trans ?_
    rw [sum_mul]
    calc _ ≤ ∑ x : L, ((if v + (x - b) * (s []).eval x = foldT S F x t then q ^ lv.length * q else 0)
            + B * q ^ lv.length) := by
          apply sum_le_sum
          intro x _
          split_ifs with c
          · refine le_trans (Nat.mul_le_mul_right _ ((card_le_univ _).trans ?_)) (Nat.le_add_right _ _)
            simp [hq]
          · rw [zero_add]; convert ih _ _ _ c
      _ ≤ (S.card - 1) * (q ^ lv.length * q) + q * (B * q ^ lv.length) := by
          rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, smul_eq_mul, smul_eq_mul, card_univ]
          exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hb) _
      _ = _ := by simp only [List.map_cons, List.sum_cons, List.length_cons]; ring

omit [Fintype L] in
/-- completeness of the chain: a true start value has a strategy accepted for all coins -/
theorem chain_complete (e : List L) (lv : List (Finset L × L)) (hb : ∀ p ∈ lv, p.2 ∈ p.1) :
    ∀ F : List L → L, ∃ s, ∀ r, Acc e lv F (F (lv.map Prod.snd ++ e)) s r := by
  induction lv with
  | nil => exact fun F => ⟨fun _ => 0, fun _ => rfl⟩
  | cons p lv ih =>
    obtain ⟨S, b⟩ := p
    intro F
    have hS : b ∈ S := hb (S, b) (by simp)
    choose s hs using fun x => ih (fun p hp => hb p (by simp [hp])) (foldT S F x)
    set t := lv.map Prod.snd ++ e with ht
    set p := Lagrange.interpolate S id fun d => F (d :: t) with hp
    have h0 : p.eval b = F (b :: t) :=
      Lagrange.eval_interpolate_at_node (fun d => F (d :: t)) (Set.injOn_id _) hS
    have hd : p.degree < S.card := Lagrange.degree_interpolate_lt _ (Set.injOn_id _)
    have hc : 1 ≤ S.card := card_pos.mpr ⟨b, hS⟩
    refine ⟨fun l => match l with | [] => (p - C (p.eval b)) /ₘ (X - C b) | x :: l => s x l, fun r => ⟨hS, ?_, ?_⟩⟩
    · have h : (X - C b) * ((p - C (p.eval b)) /ₘ (X - C b)) = p - C (p.eval b) :=
        mul_divByMonic_eq_iff_isRoot.mpr (by simp [IsRoot])
      have h2 : (p - C (p.eval b)).degree < S.card :=
        (degree_sub_le _ _).trans_lt (max_lt hd (degree_C_le.trans_lt (by exact_mod_cast hc)))
      rw [← h, degree_mul, degree_X_sub_C, show S.card = 1 + (S.card - 1) by omega, Nat.cast_add, Nat.cast_one] at h2
      exact (WithBot.add_lt_add_iff_left (by simp)).mp h2
    · have := hs (r 0) (Fin.tail r)
      have e2 : foldT S F (r 0) t = F (b :: t) + (r 0 - b) * ((p - C (p.eval b)) /ₘ (X - C b)).eval (r 0) := by
        rw [← h0, fold_complete]; rfl
      rw [e2] at this
      exact this

omit [Fintype L] [DecidableEq L] in
/-- wires e with e(e-1)=0 are bits and the multilinear extension there is a table entry -/
theorem mle_bits (n : ℕ) (F : (Fin n → Bool) → L) (e : Fin n → L) (he : ∀ i, e i * (e i - 1) = 0) :
    ∃ y : Fin n → Bool, (∀ i, e i = if y i then 1 else 0) ∧
      ∑ x : Fin n → Bool, F x * ∏ i, (if x i then e i else 1 - e i) = F y := by
  classical
  have h : ∀ i, ∃ c : Bool, e i = if c then 1 else 0 := fun i => by
    rcases mul_eq_zero.mp (he i) with h | h
    · exact ⟨false, by simpa using h⟩
    · exact ⟨true, by simpa using sub_eq_zero.mp h⟩
  choose y hy using h
  refine ⟨y, hy, ?_⟩
  rw [sum_eq_single y, prod_eq_one, mul_one]
  · intro i _; rw [hy]; cases y i <;> simp
  · intro x _ hx
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    rw [prod_eq_zero (mem_univ i), mul_zero]
    rw [hy]; revert hi; cases x i <;> cases y i <;> simp
  · intro h; exact absurd (mem_univ _) h
end TableFolding
#print axioms TableFolding.fold_complete
#print axioms TableFolding.fold_step
#print axioms TableFolding.binary_fold_step
#print axioms TableFolding.fold_chain
#print axioms TableFolding.mle_bits
#print axioms TableFolding.chain_complete
