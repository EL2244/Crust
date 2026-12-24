import SecretSBoxes.Basic

/-!
# What a test of low degree can see

Samples of a secret function are compared with uniform data. The density of the samples splits into orthogonal pieces,
one for each set `A` of tags, and a test of degree `D` sees only the pieces with `|A| ≤ D`. The squared length of a
piece is the `|A|`-th moment of the agreement `κ` between two independent copies of the secret function. So by
Cauchy–Schwarz these moments bound every test. Nothing here is special to CBC-MAC.
-/

noncomputable section
namespace SecretSBoxes.LowDegree
open Finset Function

variable {X Y K : Type} {M D : ℕ}

/-- The value of `ψ` does not depend on tag number `i`. -/
def IgnoresTag (ψ : (Fin M → X × Y) → ℝ) (i : Fin M) : Prop :=
  ∀ data x y y', ψ (update data i (x, y)) = ψ (update data i (x, y'))

variable [Fintype Y] [DecidableEq Y]

/-- `ℓ`: the density of one sample of `g` against a uniform pair, less 1. -/
def excess (g : X → Y) (p : X × Y) : ℝ := (if p.2 = g p.1 then Fintype.card Y else 0 : ℝ) - 1

/-- `L_A`: the piece of the density that involves exactly the tags in `A`, when the key is drawn from `μ`. -/
def piece (μ : Law K) (f : K → X → Y) (A : Finset (Fin M)) (data : Fin M → X × Y) : ℝ :=
  μ.ex fun k => ∏ i ∈ A, excess (f k) (data i)

variable (μ : Law K) (f : K → X → Y)

theorem piece_ignoresTag {A : Finset (Fin M)} {i : Fin M} (outside : i ∉ A) : IgnoresTag (piece μ f A) i :=
  fun data x y y' => Law.ex_congr _ fun k => prod_congr rfl fun j inside => by
    have ne : j ≠ i := fun h => outside (h ▸ inside)
    rw [update_of_ne ne, update_of_ne ne]

variable [Nonempty Y]

theorem ex_excess_mul (g : X → Y) (x : X) (h : Y → ℝ) :
    ((unif Y).ex fun y => excess g (x, y) * h y) = h (g x) - (unif Y).ex h := by
  simp only [excess, sub_mul, one_mul, Law.ex_sub]
  simp [ex_unif]

variable [Fintype X] [Nonempty X]

/-- `κ`: how much more often `g` and `h` agree than unrelated functions would, in relative terms. -/
def agreement (g h : X → Y) : ℝ := Fintype.card Y * (unif X).pr (fun x => g x = h x) - 1

/-! ## The pieces add up to the density -/

theorem ex_samples (g : X → Y) (φ : (Fin M → X × Y) → ℝ) :
    (samples g M).ex φ = (unif (Fin M → X × Y)).ex fun data => φ data * ∏ i, (1 + excess g (data i)) := by
  have one (p : X × Y) : (law fun x => (x, g x)).mass p = (unif (X × Y)).mass p * (1 + excess g p) := by
    obtain ⟨x, y⟩ := p
    rw [mass_unif, Law.mass_def, pr_law, excess, add_sub_cancel]
    split_ifs with h
    · rw [Law.pr_congr _ (F := (· = x)) (by grind), pr_unif_eq, Fintype.card_prod, Nat.cast_mul]
      field_simp
    · rw [mul_zero]
      exact Law.pr_eq_zero _ (by grind)
  rw [samples_eq_iid, unif_fun, Law.ex_eq_sum_mass, Law.ex_eq_sum_mass]
  refine sum_congr rfl fun data _ => ?_
  simp only [Law.mass_pi, one, prod_mul_distrib]
  ring

theorem ex_eq_sum_pieces (φ : (Fin M → X × Y) → ℝ) :
    (μ.bind fun k => samples (f k) M).ex φ = ∑ A, (unif (Fin M → X × Y)).ex fun data => φ data * piece μ f A data := by
  simp only [Law.ex_bind, ex_samples, prod_one_add, powerset_univ, mul_sum, Law.ex_sum, piece, ← Law.ex_const_mul]
  exact sum_congr rfl fun A _ => Law.ex_comm _ _ _

/-! ## The pieces are orthogonal -/

/-- A piece is orthogonal to every function that ignores one of its tags. -/
theorem IgnoresTag.orthogonal {ψ : (Fin M → X × Y) → ℝ} {i : Fin M} (ignores : IgnoresTag ψ i) {A : Finset (Fin M)}
    (inside : i ∈ A) : ((unif (Fin M → X × Y)).ex fun data => ψ data * piece μ f A data) = 0 := by
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  have over_tag (data : Fin M → X × Y) (x : X) :
      ((unif Y).ex fun y => piece μ f A (update data i (x, y))) = 0 := by
    have others (k : K) (y : Y) :
        ∏ j ∈ A.erase i, excess (f k) (update data i (x, y) j) = ∏ j ∈ A.erase i, excess (f k) (data j) :=
      prod_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_erase hj)]
    unfold piece
    rw [Law.ex_comm]
    simp only [← mul_prod_erase A _ inside, others, update_self, ex_excess_mul, Law.ex_const, sub_self]
  rw [unif_fun, Law.ex_pi_update _ i]
  refine (Law.ex_congr _ fun data => ?_).trans (Law.ex_const _ 0)
  rw [ex_unif_pair]
  refine (Law.ex_congr _ fun x => ?_).trans (Law.ex_const _ 0)
  rw [Law.ex_congr _ fun y => congrArg (· * piece μ f A (update data i (x, y))) (ignores data x y y₀), Law.ex_const_mul,
    over_tag, mul_zero]

/-- A test of degree `D` does not see the pieces with more than `D` tags. -/
theorem orthogonal_of_hasDegree {φ : (Fin M → X × Y) → ℝ} (degree : HasDegree D φ) {A : Finset (Fin M)}
    (large : D < A.card) : ((unif (Fin M → X × Y)).ex fun data => φ data * piece μ f A data) = 0 := by
  induction degree with
  | term I h small =>
    obtain ⟨i, inside, outside⟩ := exists_mem_notMem_of_card_lt_card (small.trans_lt large)
    refine IgnoresTag.orthogonal μ f (fun data x y y' => ?_) inside
    refine congrArg₂ h (funext fun j => ?_) (funext fun j => ?_)
    · by_cases eq : j = i <;> simp [eq]
    · have ne : j.1 ≠ i := fun eq => outside (eq ▸ j.2)
      rw [update_of_ne ne, update_of_ne ne]
  | add _ _ left right => simp only [add_mul, Law.ex_add, left, right, add_zero]

/-- The `j`-th moment of the agreement of two independent keys. -/
def agreementMoment (j : ℕ) : ℝ := μ.ex fun k => μ.ex fun k' => agreement (f k) (f k') ^ j

/-- The inner products of the pieces. -/
theorem ex_piece_mul_piece (A B : Finset (Fin M)) :
    ((unif (Fin M → X × Y)).ex fun data => piece μ f A data * piece μ f B data) =
      if A = B then agreementMoment μ f A.card else 0 := by
  split_ifs with eq
  · have one (g h : X → Y) : ((unif (X × Y)).ex fun p => excess g p * excess h p) = agreement g h := by
      have centered (x : X) : ((unif Y).ex fun y => excess h (x, y)) = 0 := by simpa using ex_excess_mul h x fun _ => 1
      simp only [ex_unif_pair, ex_excess_mul, centered, sub_zero]
      simp only [excess, agreement, Law.ex_sub, Law.ex_ite, Law.ex_const]
      ring
    have two_keys (data : Fin M → X × Y) : piece μ f A data * piece μ f A data =
        (μ.prod μ).ex fun k => ∏ i ∈ A, excess (f k.1) (data i) * excess (f k.2) (data i) := by
      simp only [prod_mul_distrib]
      exact (Law.ex_prod_mul _ _ _ _).symm
    simp only [← eq, two_keys]
    rw [Law.ex_comm, Law.ex_prod, unif_fun]
    refine Law.ex_congr _ fun k => Law.ex_congr _ fun k' => ?_
    rw [← prod_const, ← one]
    exact Law.ex_pi_prod_finset _ A fun _ p => excess (f k) p * excess (f k') p
  · obtain ⟨i, hi⟩ := not_forall.1 (mt Finset.ext eq)
    by_cases inside : i ∈ B
    · exact (piece_ignoresTag μ f (by tauto)).orthogonal μ f inside
    · simpa only [mul_comm] using (piece_ignoresTag μ f inside).orthogonal μ f (by tauto : i ∈ A)

/-! ## The bound -/

/-- **The moments of the agreement bound every test of degree `D`.** -/
theorem sq_gap_le {φ : (Fin M → X × Y) → ℝ} (degree : HasDegree D φ) :
    ((μ.bind fun k => samples (f k) M).ex φ - (unif (Fin M → X × Y)).ex φ) ^ 2 ≤
      (unif (Fin M → X × Y)).variance φ * ∑ j ∈ Icc 1 D, M.choose j * agreementMoment μ f j := by
  let mean := (unif (Fin M → X × Y)).ex φ
  let seen : Finset (Finset (Fin M)) := (Icc 1 D).biUnion fun j => powersetCard j univ
  -- The gap is the inner product of the centered test with the pieces that it sees.
  have gap : (μ.bind fun k => samples (f k) M).ex φ - mean =
      (unif (Fin M → X × Y)).ex fun data => (φ data - mean) * ∑ A ∈ seen, piece μ f A data := by
    have centered : HasDegree D fun data => φ data - mean := by
      simpa only [sub_eq_add_neg] using degree.add (.term ∅ (fun _ _ => -mean) (Nat.zero_le D))
    have all := ex_eq_sum_pieces μ f fun data => φ data - mean
    rw [Law.ex_sub, Law.ex_const] at all
    simp only [all, mul_sum, Law.ex_sum]
    refine (sum_subset (subset_univ _) fun A _ unseen => ?_).symm
    obtain rfl | nonempty := A.eq_empty_or_nonempty
    · simp [piece, Law.ex_sub, mean]
    · exact orthogonal_of_hasDegree μ f centered (not_le.1 fun small => unseen
        (mem_biUnion.2 ⟨A.card, mem_Icc.2 ⟨nonempty.card_pos, small⟩, mem_powersetCard.2 ⟨subset_univ A, rfl⟩⟩))
  -- By Pythagoras, the squared length of those pieces is the sum of the moments.
  have length : ((unif (Fin M → X × Y)).ex fun data => (∑ A ∈ seen, piece μ f A data) ^ 2) =
      ∑ j ∈ Icc 1 D, M.choose j * agreementMoment μ f j := by
    simp only [sq, sum_mul_sum, Law.ex_sum, ex_piece_mul_piece]
    rw [sum_congr rfl fun A hA => (sum_ite_eq seen A _).trans (ite_eq_left hA),
      sum_biUnion ((pairwise_disjoint_powersetCard univ).set_pairwise _)]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_congr rfl fun A hA => congrArg (agreementMoment μ f) (mem_powersetCard.1 hA).2]
    simp
  rw [← length]
  exact le_of_eq_of_le (congrArg (· ^ 2) gap) (Law.ex_mul_sq_le _ _ _)

end SecretSBoxes.LowDegree
