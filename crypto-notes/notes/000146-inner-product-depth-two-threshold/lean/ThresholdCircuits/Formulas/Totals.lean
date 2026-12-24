import ThresholdCircuits.Formulas.Basic

/-!
# The terms of a product that have given totals

Each factor of a product is a sum of terms, and each term has a few statistics. We pick out the terms of the product
whose statistics have prescribed totals. A formula can do this by halving: it sums over the totals of one half of the
factors, and these determine the totals of the other half. The size grows by a polynomial factor in each of the
logarithmically many levels, and the degree is only that of a single term.
-/

noncomputable section

namespace ThresholdCircuits

open Finset

variable {Ω ι κ O D I G : Type} [Fintype O] [Fintype D] [Fintype I] [DecidableEq I] (stat : O → D → ℕ)

/-- The terms of `∏ i, ∑ o, f i o` with the totals `a`. -/
def withTotals (f : I → O → ℤ) (a : D → ℕ) : ℤ := ∑ o : I → O, if ∑ i, stat (o i) = a then ∏ i, f i (o i) else 0

/-- Prescribing the totals of several groups of factors. -/
theorem prod_withTotals [Fintype G] [DecidableEq G] (group : I → G) (f : I → O → ℤ) (a : G → D → ℕ) :
    ∏ g, withTotals stat (fun i : {i // group i = g} => f i) (a g) =
      ∑ o : I → O, if ∀ g, ∑ i : {i // group i = g}, stat (o i) = a g then ∏ i, f i (o i) else 0 := by
  let split : (I → O) ≃ ∀ g, {i // group i = g} → O := .piCongrFiberwise fun _ => .refl _
  unfold withTotals
  rw [Fintype.prod_sum]
  refine (Fintype.sum_equiv split _ _ fun o => ?_).symm
  exact (Fintype.prod_ite_zero.trans (if_congr .rfl (Fintype.prod_fiberwise group fun i => f i (o i)) rfl)).symm

/-- Divide the factors into two groups, and sum over the totals `b` of the first. -/
theorem withTotals_halves [DecidableEq D] (group : I → Bool) (f : I → O → ℤ) (a : D → ℕ) {n : ℕ}
    (hn : ∀ (o : I → O) k, (∑ i : {i // group i = true}, stat (o i)) k ≤ a k →
      (∑ i : {i // group i = true}, stat (o i)) k < n) :
    withTotals stat f a = ∑ b : D → Fin n, if ∀ k, b k ≤ a k then
      withTotals stat (fun i : {i // group i = true} => f i) (b ·) *
        withTotals stat (fun i : {i // group i = false} => f i) fun k => a k - b k else 0 := by
  have both (b : D → Fin n) := prod_withTotals stat group f fun g => bif g then (b ·) else fun k => a k - b k
  have inside (p : Prop) [Decidable p] (f : (I → O) → ℤ) :
      (if p then ∑ o, f o else 0) = ∑ o, if p then f o else 0 := by
    split_ifs <;> simp
  simp only [Fintype.prod_bool, Bool.cond_true, Bool.cond_false] at both
  simp only [both, inside, ← ite_and]
  rw [sum_comm]
  refine sum_congr rfl fun o _ => ?_
  -- A term occurs for exactly one `b` if it has the right totals, and otherwise for none.
  have occurs (b : D → Fin n) : ((∀ k, b k ≤ a k) ∧
      ∀ g, ∑ i : {i // group i = g}, stat (o i) = bif g then (b · : D → ℕ) else fun k => a k - b k) ↔
      ∑ i, stat (o i) = a ∧ ∀ k, (∑ i : {i // group i = true}, stat (o i)) k = b k := by
    rw [← Fintype.sum_fiberwise group, Fintype.sum_bool]
    simp only [Bool.forall_bool, Bool.cond_true, Bool.cond_false, funext_iff, Pi.add_apply, ← forall_and]
    exact forall_congr' fun k => by omega
  simp only [occurs]
  split_ifs with e
  · have lt (k : D) := hn o k (by rw [← e, ← Fintype.sum_fiberwise group, Fintype.sum_bool]; exact le_self_add)
    rw [Fintype.sum_eq_single (fun k => (⟨_, lt k⟩ : Fin n))
      fun b hb => by exact ite_eq_right fun h => hb (funext fun k => Fin.ext (h.2 k).symm)]
    exact (ite_eq_left ⟨e, fun _ => rfl⟩).symm
  · exact (sum_eq_zero fun b _ => ite_eq_right fun h => e h.1).symm

/-- A set of at most `2 ^ (j + 1)` elements has two halves of at most `2 ^ j`. -/
theorem exists_halves {j : ℕ} (hI : Fintype.card I ≤ 2 ^ (j + 1)) :
    ∃ group : I → Bool, ∀ g, Fintype.card {i // group i = g} ≤ 2 ^ j := by
  obtain ⟨s, -, hs⟩ := exists_subset_card_eq (s := (univ : Finset I)) (n := Fintype.card I / 2) (Nat.div_le_self ..)
  refine ⟨fun i => i ∈ s, fun g => ?_⟩
  rw [Fintype.card_subtype]
  cases g
  · exact (card_le_card (t := sᶜ) fun i hi => by simpa using hi).trans (by rw [card_compl]; omega)
  · exact (card_le_card (t := s) fun i hi => by simpa using hi).trans (by omega)

variable {stat} {cells : Ω → ι → ℕ} {s m : ℕ}

/-- The case of at most one factor. -/
theorem Cheap.withTotals_single {f : Ω → I → O → ℤ} {k₀ : D} {c : ℕ}
    (h : ∀ i o, Cheap cells s (c * stat o k₀) (f · i o)) (hI : Fintype.card I ≤ 1) (a : D → ℕ) :
    Cheap cells ((Fintype.card O + 1) * (s + 1) + 1) (c * a k₀ + 1) fun ω => withTotals stat (f ω) a := by
  have term (o : I → O) :
      Cheap cells (s + 1) (c * a k₀ + 1) fun ω => if ∑ i, stat (o i) = a then ∏ i, f ω i (o i) else 0 := by
    split_ifs with e
    · exact (Cheap.prod univ fun i _ => h i (o i)).mono (by simpa using Nat.mul_le_mul_right s hI)
        (by rw [← e, Finset.sum_apply, mul_sum])
    · exact .const 0
  refine (Cheap.sum univ fun o _ => term o).mono ?_ le_rfl
  rw [card_univ, Fintype.card_fun]
  gcongr
  calc Fintype.card O ^ Fintype.card I ≤ (Fintype.card O + 1) ^ Fintype.card I := Nat.pow_le_pow_left (by omega) _
    _ ≤ (Fintype.card O + 1) ^ 1 := Nat.pow_le_pow_right (by omega) hI
    _ = Fintype.card O + 1 := pow_one _

/-- If the statistic `k₀` bounds the degree of a term, then its total bounds the degree of the sum. -/
protected theorem Cheap.withTotals {f : Ω → I → O → ℤ} {k₀ : D} {Z j c : ℕ}
    (h : ∀ i o, Cheap cells s (c * stat o k₀) (f · i o)) (hI : Fintype.card I ≤ 2 ^ j) {a : D → ℕ}
    (ha : ∀ k, a k < Z) :
    Cheap cells ((2 * Z ^ Fintype.card D + 1) ^ j * ((Fintype.card O + 1) * (s + 1) + 1)) (c * a k₀ + 2 ^ j)
      fun ω => withTotals stat (f ω) a := by
  have := Classical.decEq D
  induction j generalizing I a with
  | zero => exact (Cheap.withTotals_single h hI a).mono (by simp) le_rfl
  | succ j ih =>
    obtain ⟨group, half⟩ := exists_halves hI
    have pos : 0 < (2 * Z ^ Fintype.card D + 1) ^ j * ((Fintype.card O + 1) * (s + 1) + 1) :=
      Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
    have := j.two_pow_pos
    rw [pow_succ', mul_assoc]
    generalize (2 * Z ^ Fintype.card D + 1) ^ j * ((Fintype.card O + 1) * (s + 1) + 1) = S at *
    refine ((Cheap.sum (s := S + S) (m := c * a k₀ + 2 ^ (j + 1)) univ fun b _ => ?_).mono ?_ le_rfl).congr fun ω =>
      withTotals_halves stat group (f ω) a fun _ k le => le.trans_lt (ha k)
    · by_cases e : ∀ k, b k ≤ a k
      · have first := ih (f := fun ω i => f ω i.1) (fun i => h i.1) (half true) fun k => (b k).2
        have second := ih (f := fun ω i => f ω i.1) (fun i => h i.1) (half false) fun k =>
          (Nat.sub_le _ (b k)).trans_lt (ha k)
        simp only [ite_eq_left e]
        exact (first.mul second).mono le_rfl (by rw [add_add_add_comm, ← mul_add, Nat.add_sub_cancel' (e k₀)]; omega)
      · simp only [ite_eq_right e]
        exact .const 0
    · rw [card_univ, Fintype.card_fun, Fintype.card_fin]
      linarith only [pos]

/-- Read a few cells, and go on according to their contents. -/
theorem Cheap.branch [Fintype κ] (i : κ → ι) {n : ℕ} (hn : ∀ ω k, cells ω (i k) < n) {f : (κ → ℕ) → Ω → ℤ}
    (h : ∀ a : κ → Fin n, Cheap cells s m (f (a ·))) :
    Cheap cells (n ^ Fintype.card κ * (Fintype.card κ * n + 1 + s) + 1) (Fintype.card κ + 1 + m)
      fun ω => f (fun k => cells ω (i k)) ω := by
  classical
  refine ((Cheap.sum univ fun a _ => (Cheap.tests cells i a).mul (h a)).mono (by simp) le_rfl).congr fun ω => ?_
  rw [Fintype.sum_eq_single fun k => ⟨_, hn ω k⟩]
  · simp
  · intro a ha
    rw [ite_eq_right fun h => ha (funext fun k => Fin.ext (h k).symm), zero_mul]

end ThresholdCircuits
