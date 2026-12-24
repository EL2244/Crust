import RankBarrier.Circuits.Building
import RankBarrier.Circuits.Halving
import RankBarrier.Circuits.OneProduct
import Shared.LinearAlgebra.Logb

/-!
# Circuits attain a third of the rank

A formula grows by a factor of order `n` at each halving of the degree, because it adds up that many products. A circuit
stores all their left factors in one tuple and all their right factors in another. With about `5√n` auxiliary variables
there is room for them. So a constant number of recursive calls is enough, and the size is `O(n³ d⁵)`.
-/

noncomputable section

namespace RankBarrier

open MvPolynomial
open AddMonoidAlgebra (single single_mul_single)

/-! ## The operation `P * Q = ∑ π_j(P) π_j(Q)`, and its cost -/

section Star

variable {F A J ι : Type} [Field F] [Ring A] [Algebra F A] [Fintype J] {m e e' s s' : ℕ} (π : Packing m J)
  {S S' S'' : Submodule F A} {P Q T : Tuple m A} {inputs : Set (ℕ × A)}

variable (F) in
/-- Multiply the tuples stored in `P` with those stored in `Q`, and add up the products. -/
def Packing.star : Tuple m A →ₗ[F] Tuple m A →ₗ[F] Tuple m A :=
  ∑ j, (LinearMap.mul F (Tuple m A)).compl₁₂ (π.proj F j) (π.proj F j)

theorem Packing.star_apply : π.star F P Q = ∑ j, π.proj F j P * π.proj F j Q := by
  rw [star, LinearMap.sum_apply, LinearMap.sum_apply]
  rfl

theorem Packing.star_mem (hP : P ∈ tuples m 4 S) (hQ : Q ∈ tuples m 4 S') (mul : ∀ a ∈ S, ∀ b ∈ S', a * b ∈ S'') :
    π.star F P Q ∈ tuples m 4 S'' := by
  rw [star_apply]
  exact Submodule.sum_mem _ fun j _ => mul_mem_tuples (k := 2) (l := 2) (π.proj_mem j hP) (π.proj_mem j hQ) mul

/-- Every sum of `|J|` products of tuples of degree two is a single value of the operation. -/
theorem Packing.sums_subset_star {c : ℕ} (π : Packing m (Fin c)) :
    sums c (Set.image2 (· * ·) (tuples m 2 S : Set (Tuple m A)) (tuples m 2 S')) ⊆
      Set.image2 (π.star F · ·) (tuples m 4 S) (tuples m 4 S') := by
  intro T hT
  obtain ⟨terms, products, rfl⟩ :=
    exists_fin_of_mem_sums (Set.mem_image2.2 ⟨0, Submodule.zero_mem _, 0, Submodule.zero_mem _, mul_zero 0⟩) hT
  choose Ps hPs Qs hQs eq using products
  obtain ⟨P, hP, left⟩ := π.exists_proj_eq hPs
  obtain ⟨Q, hQ, right⟩ := π.exists_proj_eq hQs
  exact ⟨P, hP, Q, hQ, by simp only [star_apply, left, right, eq]⟩

/-- The entries of a tuple, as values of degree `e` that a circuit may compute or use. -/
def Tuple.entries (e : ℕ) (P : Tuple m A) : Set (ℕ × A) := Set.range fun μ => (e, P.coeff μ)

theorem Derives.zero_tuple : Derives F 1 inputs (Tuple.entries e (0 : Tuple m A)) :=
  (Derives.zero e).outputs (Set.range_subset_iff.2 fun _ => rfl)

/-- Adding a value to one entry of a tuple takes one gate. -/
theorem Derives.add_single (μ : Fin m →₀ ℕ) (f : A) :
    Derives F 1 ({(e, f)} ∪ T.entries e) (Tuple.entries e (single μ f + T)) := by
  classical
  refine .gate (.add (.inl rfl) (.inr ⟨μ, rfl⟩)) (.done (Set.range_subset_iff.2 fun ν => ?_))
  obtain rfl | ne := eq_or_ne μ ν
  exacts [.inl (by simp), .inr (.inr ⟨ν, by simp [ne]⟩)]

theorem Derives.add_sum_single (hT : Derives F s inputs (T.entries e)) (I : Finset ι) (μ : ι → Fin m →₀ ℕ) {f : ι → A}
    (h : ∀ i, Derives F s' inputs {(e, f i)}) :
    Derives F (s + I.card * (s' + 1)) inputs (Tuple.entries e (∑ i ∈ I, single (μ i) (f i) + T)) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using hT
  | insert i I hi ih =>
    rw [Finset.card_insert_of_notMem hi, Finset.sum_insert hi, add_assoc]
    exact (((h i).union ih).trans (.add_single (μ i) (f i))).mono (le_of_eq (by ring))

/-- Adding `P * Q` to a tuple takes two gates for each stored pair of tuples and each pair of monomials of degree two. -/
theorem Derives.add_star (hT : Derives F s inputs (T.entries (e + e'))) (given : P.entries e ∪ Q.entries e' ⊆ inputs) :
    Derives F (s + 2 * Fintype.card J * (monomialsOfDegree (Fin m) 2).card ^ 2) inputs
      (Tuple.entries (e + e') (π.star F P Q + T)) := by
  have expand : π.star F P Q = ∑ x : J × monomialsOfDegree (Fin m) 2 × monomialsOfDegree (Fin m) 2,
      single (x.2.1.1 + x.2.2.1) (P.coeff (π.slot (x.1, x.2.1)).1 * Q.coeff (π.slot (x.1, x.2.2)).1) := by
    simp only [Packing.star_apply, Packing.proj_apply, Finset.sum_mul_sum, single_mul_single, Fintype.sum_prod_type]
  rw [expand]
  refine (hT.add_sum_single _ _ fun x =>
    (of_mem (given (.inl ⟨_, rfl⟩))).mul (of_mem (given (.inr ⟨_, rfl⟩))) rfl).mono (le_of_eq ?_)
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_coe]
  ring

end Star

/-! ## The number of auxiliary variables -/

namespace Sharing

/-- The number of auxiliary variables. -/
def m (n : ℕ) : ℕ := 27 + 5 * n.sqrt

/-- The rank ratio of one product of tuples, which is also the number of products that are stored together. -/
def c (n : ℕ) : ℕ := 2 * n + 2 * m n + 6

/-- There is room for `c` tuples of degree two in one of degree four. -/
def packing (n : ℕ) : Packing (m n) (Fin (c n)) :=
  Classical.choice <| Packing.nonempty <| by
    have : n < (n.sqrt + 1) ^ 2 := Nat.lt_succ_sqrt' n
    rw [Fintype.card_fin, c, m]
    linarith [Nat.zero_le (n.sqrt ^ 2), Nat.zero_le n.sqrt]

variable {F : Type} [Field F] {n d : ℕ}

/-- A tuple of linear forms costs `O(n³)` gates, and so does one operation `P * Q`. -/
theorem costs (hn : 1 ≤ n) : (monomialsOfDegree (Fin (m n)) 4).card * (n * 2 + 2) ≤ 10 ^ 6 * n ^ 3 ∧
    2 * c n * (monomialsOfDegree (Fin (m n)) 2).card ^ 2 ≤ 10 ^ 8 * n ^ 3 := by
  have := Nat.sqrt_le' n
  have := Nat.sqrt_le_self n
  have square : (m n + 2) * (m n + 3) ≤ 1200 * n := by rw [m]; linarith
  have two : (monomialsOfDegree (Fin (m n)) 2).card ≤ 600 * n := by
    linarith [card_quadratic_monomials (m n), Nat.zero_le (m n)]
  have four : (monomialsOfDegree (Fin (m n)) 4).card ≤ 60000 * n ^ 2 := by
    linarith [(card_quartic_monomials (m n)).trans_le (Nat.mul_le_mul square two)]
  constructor
  · calc _ ≤ 60000 * n ^ 2 * (4 * n) := Nat.mul_le_mul four (by omega)
      _ ≤ _ := by linarith [Nat.zero_le (n ^ 3)]
  · calc _ ≤ 144 * n * (600 * n) ^ 2 := Nat.mul_le_mul (by rw [c, m]; omega) (Nat.pow_le_pow_left two 2)
      _ ≤ _ := by linarith [Nat.zero_le (n ^ 3)]

/-! ## The recursion on tuples -/

/-- The cone `X_d ⊆ E_d`. Each halving of the degree adds up 15 values of `P * Q`. -/
def tupleCone (n d : ℕ) (F : Type) [Field F] : Set (Tuple (m n) (MvPolynomial (Fin n) F)) :=
  halvingCone 15 ((packing n).star F) (formTuples F n (m n) 4 1) d

theorem tupleCone_subset (hd : 1 ≤ d) : tupleCone n d F ⊆ formTuples F n (m n) 4 d :=
  halvingCone_subset (formTuples F n (m n) 4)
    (fun _ _ _ hP _ hQ => (packing n).star_mem hP hQ fun _ ha _ hb => IsHomogeneous.mul ha hb) hd

/-- One value of `P * Q` is a sum of `c` products, so it already attains a third of the rank. -/
theorem rankRatio_tupleCone [Infinite F] (hd : 1 ≤ d) : RankRatioLE F (tupleCone n d F) (formTuples F n (m n) 4 d) 3 := by
  refine rankRatio_halvingCone (c := 3) (formTuples F n (m n) 4) (by omega) (fun e he => ?_) hd
  have sums := (rankRatio_tuple_products F n (m n) 2 he).sums_three (k := c n)
    ((isCone_submodule (formTuples F n (m n) 2 (e / 2))).image2 (LinearMap.mul F _) _)
    (by norm_cast; omega) (by rw [c]; norm_cast; omega)
  exact sums.mono (packing n).sums_subset_star subset_rfl (by norm_num)

/-- The size satisfies `C_e ≤ 15 (C_⌊e/2⌋ + C_⌈e/2⌉) + O(n³)`, so it grows by a factor of at most 32 at each halving. -/
theorem derives_tupleCone (hn : 1 ≤ n) (hd : 1 ≤ d) : ∀ T ∈ tupleCone n d F,
    Derives F (32 ^ Nat.clog 2 d * (10 ^ 9 * n ^ 3)) (Set.range fun i => (1, X i)) (T.entries d) := by
  obtain ⟨leaf, star⟩ := costs hn
  have pos : 1 ≤ n ^ 3 := Nat.one_le_pow _ _ hn
  have grows (i : ℕ) : 10 ^ 9 * n ^ 3 ≤ 32 ^ i * (10 ^ 9 * n ^ 3) := Nat.le_mul_of_pos_left _ (by positivity)
  refine halving_depth_induction (fun i T hT => ?_) (fun i e he ih ih' T hT => ?_) hd (P := fun i e =>
    ∀ T ∈ tupleCone n e F, Derives F (32 ^ i * (10 ^ 9 * n ^ 3)) (Set.range fun i => (1, X i)) (T.entries e))
  · rw [tupleCone, halvingCone_one] at hT
    rw [← sum_single_of_mem_tuples hT, ← add_zero (Finset.sum _ _)]
    refine (Derives.zero_tuple.add_sum_single _ _ fun μ => .linear (coeff_mem_of_mem_tuples hT μ)).mono ?_
    rw [Fintype.card_fin]
    linarith [grows i]
  · rw [tupleCone, halvingCone_of_two_le he] at hT
    rw [← Nat.add_sub_cancel' (e.div_le_self 2)]
    obtain ⟨j, hj, derives⟩ := sums_induction (Nat.cast_nonneg 15) (hf := hT) (P := fun j T =>
      Derives F (1 + j * (2 * (32 ^ i * (10 ^ 9 * n ^ 3)) + 10 ^ 8 * n ^ 3)) (Set.range fun i => (1, X i))
        (T.entries (e / 2 + (e - e / 2)))) (Derives.zero_tuple.mono (by omega)) <| by
      rintro j T _ ⟨P, hP, Q, hQ, rfl⟩ partialSum
      refine (((ih P hP).union (ih' Q hQ)).andThen
        ((partialSum.inputs Set.subset_union_left).add_star _ Set.subset_union_right)).mono ?_
      rw [Fintype.card_fin]
      linarith
    refine derives.mono ((Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.cast_le.1 hj)) 1).trans ?_)
    rw [pow_succ 32]
    linarith [grows i]

end Sharing

/-! ## The output -/

open Sharing

variable {F : Type} [Field F] {n d : ℕ}

/-- The coefficients of `y₁⁴` in the tuples of the recursion. -/
def circuitCone (n d : ℕ) (F : Type) [Field F] : Set (MvPolynomial (Fin n) F) :=
  Tuple.entry F (.single ⟨0, by rw [m]; omega⟩ 4) '' tupleCone n d F

theorem isCone_circuitCone (hd : 1 ≤ d) : IsCone F (circuitCone n d F) := (isCone_halvingCone hd).image _

theorem circuitCone_subset (hd : 1 ≤ d) : circuitCone n d F ⊆ forms n d F :=
  Set.image_subset_iff.2 fun _ hT => coeff_mem_of_mem_tuples (tupleCone_subset hd hT) _

theorem rankRatio_circuitCone [Infinite F] (hd : 1 ≤ d) : RankRatioLE F (circuitCone n d F) (forms n d F) 3 :=
  ((rankRatio_tupleCone hd).image _).mono subset_rfl (fun f hf => ⟨single _ f,
    single_mem_tuples (by simp [mem_monomialsOfDegree, Finsupp.single_apply]) hf, Finsupp.single_eq_same⟩) le_rfl

/-- **A sum of `k` outputs has a homogeneous circuit of size `O(k n³ d⁵)`.** -/
theorem derives_of_mem_sums_circuitCone (hn : 1 ≤ n) (hd : 1 ≤ d) {k : ℝ} (hk : 1 ≤ k) {f : MvPolynomial (Fin n) F}
    (hf : f ∈ sums k (circuitCone n d F)) :
    ∃ s : ℕ, s ≤ 10 ^ 11 * k * n ^ 3 * d ^ 5 ∧ Derives F s (Set.range fun i => (1, X i)) {(d, f)} := by
  obtain ⟨s, le, derives⟩ := Derives.sums hk (Set.forall_mem_image.2 fun T hT =>
    (derives_tupleCone hn hd T hT).outputs (Set.singleton_subset_iff.2 ⟨_, rfl⟩)) hf
  have depth : 32 ^ Nat.clog 2 d ≤ (2 * d) ^ 5 :=
    calc _ = (2 ^ Nat.clog 2 d) ^ 5 := by rw [← pow_mul, mul_comm, pow_mul]; rfl
      _ ≤ _ := Nat.pow_le_pow_left (Nat.pow_clog_lt_mul one_lt_two hd).le 5
  have size : 32 ^ Nat.clog 2 d * (10 ^ 9 * n ^ 3) + 2 ≤ 10 ^ 11 * n ^ 3 * d ^ 5 := by
    linarith [Nat.mul_le_mul_right (10 ^ 9 * n ^ 3) depth, show 1 ≤ n ^ 3 * d ^ 5 from Nat.succ_le_of_lt (by positivity)]
  refine ⟨s, le.trans ?_, derives⟩
  calc _ ≤ k * (10 ^ 11 * n ^ 3 * d ^ 5) := mul_le_mul_of_nonneg_left (by exact_mod_cast size) (by linarith)
    _ = _ := by ring

end RankBarrier
