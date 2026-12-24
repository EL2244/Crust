import ThresholdCircuits.Identity.Partitions.Basic
import ThresholdCircuits.Identity.Polynomials

/-!
# The two monomials of a partition

At one end of a wire a partition is encoded by the lengths of the rows of its diagram, and at the other end by the
lengths of the columns.
-/

noncomputable section

namespace ThresholdCircuits.Identity

open Finset

variable {n d : ℕ} {ι : Type}

/-- The number of parts above `k`. -/
def height (s : Multiset ℕ) (k : ℕ) : ℕ := s.countP (k < ·)

theorem height_cons (v : ℕ) (s : Multiset ℕ) (k : ℕ) : height (v ::ₘ s) k = height s k + if k < v then 1 else 0 :=
  Multiset.countP_cons ..

theorem height_eq (s : Multiset ℕ) (k : ℕ) : height s k = s.count (k + 1) + height s (k + 1) := by
  induction s using Multiset.induction_on with
  | empty => simp [height]
  | cons v s ih => rw [height_cons, height_cons, Multiset.count_cons]; split_ifs <;> omega

theorem height_anti (s : Multiset ℕ) : Antitone (height s) :=
  antitone_nat_of_succ_le fun k => le_add_self.trans (height_eq s k).ge

theorem sum_lt_indicator {m : ℕ} (h : m ≤ n) : (∑ i : Fin n, if i.1 < m then 1 else 0) = m := by
  rw [← card_filter, Fin.card_filter_val_lt, min_eq_right h]

theorem sum_height (s : Multiset ℕ) (h : s.sum ≤ n) : ∑ k : Fin n, height s k = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp [height]
  | cons v s ih =>
    rw [Multiset.sum_cons] at h ⊢
    simp only [height_cons, sum_add_distrib]
    rw [ih (by omega), sum_lt_indicator (by omega), add_comm]

theorem height_le (s : Multiset ℕ) (k : ℕ) : height s k ≤ s.sum - k := by
  induction s using Multiset.induction_on with
  | empty => simp [height]
  | cons v s ih => rw [height_cons, Multiset.sum_cons]; split_ifs <;> omega

/-- The Young diagram of `μ`, in a square of side `n`. -/
def diagram (n : ℕ) (μ : d.Partition) : Finset (Fin n × Fin n) := {x | x.1.1 < height μ.parts x.2}

theorem mem_diagram {μ : d.Partition} {x} : x ∈ diagram n μ ↔ x.1.1 < height μ.parts x.2 := by simp [diagram]

theorem card_diagram (hd : d ≤ n) (μ : d.Partition) : #(diagram n μ) = d := by
  have e := μ.parts_sum
  rw [diagram, card_filter, Fintype.sum_prod_type, sum_comm]
  refine (sum_congr rfl fun k _ => ?_).trans ((sum_height μ.parts (n := n) (by omega)).trans e)
  exact sum_lt_indicator (m := height μ.parts k) (by have := height_le μ.parts k; omega)

/-- The product of the variables `(r, e x)` over `x ∈ S`. -/
def monomialOf (r : Point) (e : ι → Fin n) (S : Finset ι) : Monomial n := ∑ x ∈ S, Finsupp.single (r, e x) 1

/-- The monomial at the point `r` whose exponents are the lengths of the rows. -/
abbrev rows (n : ℕ) (r : Point) (μ : d.Partition) : Monomial n := monomialOf r Prod.fst (diagram n μ)

/-- The monomial at the point `r` whose exponents are the lengths of the columns. -/
abbrev columns (n : ℕ) (r : Point) (μ : d.Partition) : Monomial n := monomialOf r Prod.snd (diagram n μ)

theorem weight_monomialOf (f : Var n → ℤ) (r) (e : ι → Fin n) (S) :
    Finsupp.weight f (monomialOf r e S) = ∑ x ∈ S, f (r, e x) := by
  simp [monomialOf, Finsupp.weight_single]

theorem degree_monomialOf (r) (e : ι → Fin n) (S) : (monomialOf r e S).degree = #S := by simp [monomialOf]

theorem pair_mem {A : Point → Prop} {r s : Point} (h : A r ∧ A s) {e e' : ι → Fin n} {S S' : Finset ι} :
    monomialOf r e S + monomialOf s e' S' ∈ monomialsAt A :=
  add_mem (sum_mem fun _ _ => Finsupp.single_mem_supported ℕ 1 h.1)
    (sum_mem fun _ _ => Finsupp.single_mem_supported ℕ 1 h.2)

theorem height_le_of_rows (hd : d ≤ n) {r} {μ ν : d.Partition} (e : rows n r μ = rows n r ν) (k : ℕ) :
    height μ.parts k ≤ height ν.parts k := by
  by_contra h
  have bound := height_le μ.parts k
  rw [μ.parts_sum] at bound
  -- The row `i` would be longer in `μ` than in `ν`.
  obtain ⟨i, hi⟩ : ∃ i, i = height ν.parts k := ⟨_, rfl⟩
  have row := congrArg (Finsupp.weight fun v : Var n => if v.2.1 = i then (1 : ℤ) else 0) e
  rw [weight_monomialOf, weight_monomialOf, diagram, diagram, sum_filter, sum_filter] at row
  refine (sum_lt_sum (fun x _ => ?_) ⟨(⟨i, by omega⟩, ⟨k, by omega⟩), mem_univ _, ?_⟩).ne' row
  · have := @height_anti μ.parts x.2 k
    have := @height_anti ν.parts k x.2
    dsimp only; split_ifs <;> omega
  · dsimp only; split_ifs <;> omega

/-- The lengths of the rows determine the partition. -/
theorem rows_injective (hd : d ≤ n) {r} {μ ν : d.Partition} (e : rows n r μ = rows n r ν) : μ = ν := by
  have same (k) := (height_le_of_rows hd e k).antisymm (height_le_of_rows hd e.symm k)
  refine Nat.Partition.ext (Multiset.ext.2 fun v => ?_)
  cases v with
  | zero => simp only [fun μ : d.Partition => Multiset.count_eq_zero.2 fun h => (μ.parts_pos h).false]
  | succ k => have := height_eq μ.parts k; rw [same, same, height_eq ν.parts k] at this; omega

end ThresholdCircuits.Identity
