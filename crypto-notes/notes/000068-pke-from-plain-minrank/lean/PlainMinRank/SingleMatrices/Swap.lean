import PlainMinRank.Rules.Tests
import Shared.LinearAlgebra.Rank
import Shared.Probability.Concentration.Hoeffding

/-!
# The swap matrix (Lemma 20.1)

The matrix that exchanges two strings is the product, over their sites, of `1 + N`, where `N` is the identity plus the exchange at
that site. Multiplied out, its terms with many factors `N` add up to a matrix of low rank.

The paper expands the entries as polynomials and sorts the monomials. Here the same change of basis is made at each site. It
turns `N` into a matrix that leads from the pairs `(u, v)` with `u < v` to those with `u > v`. So a term with many factors `N`
has its entries in rows or columns that are far from balanced, and those are rare.
-/

noncomputable section
namespace PlainMinRank.Swap
open Complexity Matrix

variable {ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X] {n : ℕ}

/-- The Kronecker product of one matrix for each site. -/
def sitewise (A : ι → Matrix X X F2) : Matrix (ι → X) (ι → X) F2 := .of fun x y => ∏ i, A i (x i) (y i)

omit [DecidableEq X] in
theorem sitewise_mul (A B : ι → Matrix X X F2) : sitewise A * sitewise B = sitewise fun i => A i * B i := by
  ext x y
  simp only [sitewise, Matrix.mul_apply, of_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

/-- The permutation matrix that exchanges the two halves of a pair. -/
def exchange (X : Type) [DecidableEq X] : Matrix (X × X) (X × X) F2 := Equiv.Perm.permMatrix F2 (.prodComm X X)

omit [Fintype X] in
theorem exchange_apply (x y : X × X) : exchange X x y = if x.swap = y then 1 else 0 := by simp [exchange]

/-- The paper's `N_I`. -/
def term (X : Type) [DecidableEq X] (I : Finset ι) : Matrix (ι → X × X) (ι → X × X) F2 :=
  sitewise fun i => if i ∈ I then 1 + exchange X else 1

omit [Fintype X] in
theorem sum_term : ∑ I : Finset ι, term X I = sitewise fun _ => exchange X := by
  ext x y
  have := Fintype.prod_add (fun i => (1 + exchange X) (x i) (y i)) fun i => (1 : Matrix (X × X) _ F2) (x i) (y i)
  rw [Matrix.sum_apply]
  refine Eq.trans (Finset.sum_congr rfl fun I _ => ?_)
    (this.symm.trans (Finset.prod_congr rfl fun i _ => add_add_cancel_middle _ _))
  rw [term, sitewise, of_apply, ← Finset.prod_mul_prod_compl I]
  exact congrArg₂ _ (Finset.prod_congr rfl fun i hi => by rw [ite_eq_left hi])
    (Finset.prod_congr rfl fun i hi => by rw [ite_eq_right (Finset.mem_compl.1 hi)])

/-- The change of basis at one site. -/
def basis (n : ℕ) : Matrix (Fin n × Fin n) (Fin n × Fin n) F2 := 1 + .of fun x y => if x.2 < x.1 ∧ x.swap = y then 1 else 0

/-- The matrix `N` of one site in the new basis. -/
def lowering (n : ℕ) : Matrix (Fin n × Fin n) (Fin n × Fin n) F2 := .of fun x y => if x.1 < x.2 ∧ x.swap = y then 1 else 0

theorem basis_conj (c : Prop) [Decidable c] :
    basis n * ((if c then lowering n else 1) * basis n) = if c then 1 + exchange (Fin n) else 1 := by
  have basis_mul (A : Matrix (Fin n × Fin n) (Fin n × Fin n) F2) (x y) :
      (basis n * A) x y = A x y + if x.2 < x.1 then A x.swap y else 0 := by
    rw [basis, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply]
    by_cases h : x.2 < x.1 <;> simp [Matrix.mul_apply, h]
  have lowering_mul (A : Matrix (Fin n × Fin n) (Fin n × Fin n) F2) (x y) :
      (lowering n * A) x y = if x.1 < x.2 then A x.swap y else 0 := by
    by_cases h : x.1 < x.2 <;> simp [lowering, Matrix.mul_apply, h]
  have entry := basis_mul 1
  rw [Matrix.mul_one] at entry
  obtain ⟨δ, one_eq, exchange_eq⟩ : ∃ δ : Fin n × Fin n → Fin n × Fin n → F2,
      (∀ x y, (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) F2) x y = δ x y) ∧ ∀ x y, exchange (Fin n) x y = δ x.swap y :=
    ⟨fun x y => if x = y then 1 else 0, fun _ _ => rfl, exchange_apply⟩
  ext ⟨u, v⟩ y
  split_ifs <;> simp only [basis_mul, lowering_mul, Matrix.one_mul, entry, Matrix.add_apply, exchange_eq, one_eq, Prod.swap]
  all_goals rcases lt_trichotomy u v with h | rfl | h
  all_goals first | simp only [h, lt_asymm h, ite_true, ite_false] | simp only [lt_irrefl, ite_false]
  all_goals cancel_pairs

/-- The paper's sign `ε` of a site. -/
def sign (x : Fin n × Fin n) : ℝ := (if x.1 < x.2 then 1 else 0) - if x.2 < x.1 then 1 else 0

open Classical in
/-- Strings whose signs are far from balanced, in the direction `s`, are rare. -/
theorem card_unbalanced_le [NeZero n] {s Δ : ℝ} (hs : |s| = 1) (hΔ : 0 ≤ Δ) :
    ((Finset.univ.filter fun x : ι → Fin n × Fin n => Δ ≤ ∑ i, s * sign (x i)).card : ℝ) ≤
      Real.exp (-(Δ ^ 2 / (2 * Fintype.card ι))) * Fintype.card (ι → Fin n × Fin n) := by
  rw [← div_le_iff₀ (Nat.cast_pos.2 Fintype.card_pos), ← pr_unif, unif_pi]
  refine Law.hoeffding_centered (X := fun _ x => s * sign x) (c := fun _ => 1) _ _ (fun _ _ => ?_) (fun _ _ x => ?_) (by simp) hΔ
  · simp only [Law.ex_const_mul, sign, Law.ex_sub, ex_unif_pair]
    rw [Law.ex_comm, sub_self, mul_zero]
  · rw [abs_mul, hs, one_mul, sign]
    split_ifs <;> simp

open Classical in
/-- **Lemma 20.1,** for sites of `β` bits. -/
theorem rank_high_terms_le {β : ℕ} {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ((∑ I ∈ Finset.univ.filter fun I : Finset ι => Δ < I.card, term (Fin (2 ^ β)) I).rank : ℝ) ≤
      2 * Real.exp (-(Δ ^ 2 / (2 * Fintype.card ι))) * Fintype.card (ι → Fin (2 ^ β) × Fin (2 ^ β)) := by
  let M := ∑ I ∈ Finset.univ.filter fun I : Finset ι => Δ < I.card, sitewise fun i => if i ∈ I then lowering (2 ^ β) else 1
  let far (s : ℝ) := Finset.univ.filter fun x : ι → Fin (2 ^ β) × Fin (2 ^ β) => Δ ≤ ∑ i, s * sign (x i)
  have conj : ∑ I ∈ Finset.univ.filter fun I : Finset ι => Δ < I.card, term (Fin (2 ^ β)) I =
      sitewise (fun _ => basis (2 ^ β)) * M * sitewise fun _ => basis (2 ^ β) := by
    simp only [M, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc, sitewise_mul, basis_conj, term]
  have vanishes (x y) (hx : x ∉ far 1) (hy : y ∉ far (-1)) : M x y = 0 := by
    simp only [far, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hx hy
    simp only [M, Matrix.sum_apply]
    refine Finset.sum_eq_zero fun I hI => by_contra fun ne => ?_
    have site (i) (_ : i ∈ Finset.univ) : 1 * sign (x i) + -1 * sign (y i) = if i ∈ I then 2 else 0 := by
      have h : (if i ∈ I then lowering (2 ^ β) else 1) (x i) (y i) ≠ 0 := fun h => ne (Finset.prod_eq_zero (Finset.mem_univ i) h)
      split_ifs at h ⊢
      · obtain ⟨lt, eq⟩ : (x i).1 < (x i).2 ∧ (x i).swap = y i := by_contra fun c => h (ite_eq_right c)
        norm_num [← eq, sign, lt, lt_asymm lt]
      · rw [show x i = y i from by_contra fun c => h (one_apply_ne c)]
        ring
    have total := Finset.sum_congr rfl site
    rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul] at total
    linarith [(Finset.mem_filter.1 hI).2]
  let rows : Matrix _ _ F2 := .of fun x y => if x ∈ far 1 then M x y else 0
  have split : M.rank ≤ (far (-1)).card + (far 1).card := (rank_le_rank_add_add_rank M rows).trans <| add_le_add
    (rank_le_card_of_col_eq_zero _ fun y hy x => by
      by_cases hx : x ∈ far 1
      · simp only [rows, Matrix.add_apply, of_apply, ite_eq_left hx, ZModModule.add_self]
      · simp only [rows, Matrix.add_apply, of_apply, ite_eq_right hx, vanishes x y hx hy, add_zero])
    (rank_le_card_of_row_eq_zero _ fun x hx => funext fun y => ite_eq_right hx)
  rw [conj]
  refine (Nat.cast_le.2 ((rank_mul_mul_le _ M _).trans split)).trans ?_
  rw [Nat.cast_add, two_mul, add_mul]
  exact add_le_add (card_unbalanced_le (by simp) hΔ) (card_unbalanced_le (by simp) hΔ)

/-- **Lemma 20.2.** If the sites come in groups of `2q`, any set of at most half the sites misses `q` sites of one group. -/
theorem exists_missed {G q : ℕ} (pos : 0 < G) (I : Finset (Fin G × Fin (2 * q))) (half : I.card ≤ G * q) :
    ∃ (g : Fin G) (s : Finset (Fin (2 * q))), s.card = q ∧ ∀ j ∈ s, (g, j) ∉ I := by
  have total : ∑ g, (Finset.univ.filter fun j => (g, j) ∉ I).card = Iᶜ.card := by
    simp only [Finset.card_filter, ← Fintype.sum_prod_type']
    rw [← Finset.card_filter]
    congr 1
    ext
    simp
  obtain ⟨g, -, hg⟩ := Finset.exists_le_of_sum_le (f := fun _ => q) ⟨(⟨0, pos⟩ : Fin G), Finset.mem_univ _⟩ (le_of_le_of_eq (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Finset.card_compl, Fintype.card_prod,
      mul_left_comm G 2]
    omega) total.symm)
  obtain ⟨s, sub, card⟩ := Finset.exists_subset_card_eq hg
  exact ⟨g, s, card, fun j hj => (Finset.mem_filter.1 (sub hj)).2⟩

end PlainMinRank.Swap
