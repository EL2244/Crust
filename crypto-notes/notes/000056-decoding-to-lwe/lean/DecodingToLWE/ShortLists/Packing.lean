import DecodingToLWE.Preliminaries.Probability.Independence
import DecodingToLWE.ShortLists.Spheres
import Shared.Probability.Concentration.Chernoff

/-! # Sparse errors as one product of low rank (Lemma 10.2, Step 2)

A tile of sparse errors rarely has more than `l` of them, so it is a product of two matrices with inner dimension `l`. Put all
left factors into one matrix L and all right factors into one matrix R, where the tiles of one class share their `l` columns of L
and rows of R. With few classes, L R has low rank. It consists of the errors, plus cross terms between different tiles of one
class. -/

noncomputable section
namespace DecodingToLWE.MoreRows
open Classical Matrix
variable {R m n ρ β ι P Class : Type} [CommRing R] [Fintype ρ] {l T : ℕ}

/-- The paper's pair (L, R). Its product has rows `m`, columns `n`, and rank at most the size of `ρ`. -/
structure Factors (R m ρ n : Type) where
  left : Matrix m ρ R
  right : Matrix ρ n R

/-- Column `z` of L R. -/
def Factors.column (F : Factors R m ρ n) (z : n) (a : m) : R := (F.left * F.right) a z

/-- The entries of a matrix whose tile `p` is the product of the factors `F p`. -/
def tiled (F : ι → Factors R β ρ β) (ξ : ι × β × β) : R := ((F ξ.1).left * (F ξ.1).right) ξ.2.1 ξ.2.2

/-! ## Factoring the tiles -/

/-- A matrix with at most `l` non-zero columns is the matrix of these columns times one that says where they go. -/
theorem exists_factors (e : Matrix m n R) (columns : Finset n) (few : columns.card ≤ l) (zero : ∀ j ∉ columns, ∀ i, e i j = 0) :
    ∃ F : Factors R m (Fin l) n, F.left * F.right = e := by
  obtain ⟨number⟩ : Nonempty (columns ↪ Fin l) := Function.Embedding.nonempty_of_card_le (by simpa using few)
  refine ⟨⟨of fun i => Function.extend number (e i ·) 0,
    of fun k j => if h : j ∈ columns then if number ⟨j, h⟩ = k then 1 else 0 else 0⟩, Matrix.ext fun i j => ?_⟩
  by_cases h : j ∈ columns
  · simp [Matrix.mul_apply, h, number.injective.extend_apply]
  · simp [Matrix.mul_apply, h, zero j h]

/-- **Sparse errors are nearly always a tiling by thin products,** if `l` is six times the expected number of errors in a tile. -/
theorem exists_tiling [Fintype ι] [Fintype β] (ψ : Law R) (sparse : 6 * ((Fintype.card β : ℝ) ^ 2 * ψ.pr (· ≠ 0)) ≤ l) :
    ∃ φ : Law (ι → Factors R β (Fin l) β), Close (Fintype.card ι * 2⁻¹ ^ l) (tiled <$> φ) (iid ψ (ι × β × β)) := by
  obtain ⟨tile, size, inside⟩ : ∃ tile : ι → Finset (ι × β × β), (∀ p, (tile p).card = Fintype.card β ^ 2) ∧ ∀ ξ, ξ ∈ tile ξ.1 :=
    ⟨fun p => {p} ×ˢ Finset.univ, by simp [sq], by simp⟩
  let errors (e : ι × β × β → R) (p : ι) := (tile p).filter fun ξ => e ξ ≠ 0
  have rare (p : ι) : ((iid ψ (ι × β × β)).pr fun e => (l : ℝ) ≤ (errors e p).card) ≤ 2⁻¹ ^ l := by
    have poisson := Law.subPoisson_count_iid ψ (tile p) fun x : R => x ≠ 0
    rw [size, Nat.cast_pow] at poisson
    have chernoff := poisson.six_times sparse l.cast_nonneg
    rwa [Real.rpow_neg two_pos.le, Real.rpow_natCast, ← inv_pow] at chernoff
  have factor (e : ι × β × β → R) (p : ι) :
      ∃ F : Factors R β (Fin l) β, (errors e p).card ≤ l → F.left * F.right = of fun i j => e (p, i, j) := by
    by_cases few : (errors e p).card ≤ l
    · refine (exists_factors _ ((errors e p).image (·.2.2)) (Finset.card_image_le.trans few) fun j outside i => ?_).imp
        fun _ h _ => h
      exact by_contra fun ne => outside (Finset.mem_image.2 ⟨(p, i, j), Finset.mem_filter.2 ⟨inside (p, i, j), ne⟩, rfl⟩)
    · exact ⟨⟨0, 0⟩, fun h => absurd h few⟩
  choose F product using factor
  have close := close_map_map (iid ψ (ι × β × β)) (fun e => tiled (F e)) fun e => e
  rw [Law.map_id] at close
  refine ⟨F <$> iid ψ _, close.mono (le_trans (pr_mono fun e ne => ?_) (Law.pr_exists_le_card_mul_const _ rare))⟩
  obtain ⟨ξ, ne⟩ := Function.ne_iff.1 ne
  exact ⟨ξ.1, Nat.cast_le.2 (le_of_not_ge fun few => ne (by rw [tiled, product e _ few]; rfl))⟩

/-! ## Packing the factors -/

variable [Fintype P] (classOf : P × P → Class) (F : P × P → Factors R β ρ β)

/-- The factors of tile `(x, y)` go to the rows `x` of L and the columns `y` of R, at the place of its class. -/
def pack : Factors R (P × β) (Class × ρ) (P × β) where
  left := of fun a k => ∑ y, if classOf (a.1, y) = k.1 then (F (a.1, y)).left a.2 k.2 else 0
  right := of fun k c => ∑ x, if classOf (x, c.1) = k.1 then (F (x, c.1)).right k.2 c.2 else 0

/-- The cross terms in a tile. They come from another tile in its row and another in its column that have the same class. -/
def crossTerms (ξ : (P × P) × β × β) : R := ∑ q ∈ Finset.univ.erase ξ.1,
  if classOf (ξ.1.1, q.2) = classOf (q.1, ξ.1.2) then ((F (ξ.1.1, q.2)).left * (F (q.1, ξ.1.2)).right) ξ.2.1 ξ.2.2 else 0

/-- **L R is the errors plus the cross terms.** -/
theorem pack_product [Fintype Class] (a c : P × β) : ((pack classOf F).left * (pack classOf F).right) a c =
    tiled F ((a.1, c.1), a.2, c.2) + crossTerms classOf F ((a.1, c.1), a.2, c.2) := by
  trans ∑ q : P × P,
    if classOf (a.1, q.2) = classOf (q.1, c.1) then ((F (a.1, q.2)).left * (F (q.1, c.1)).right) a.2 c.2 else 0
  · simp only [pack, Matrix.mul_apply, of_apply, Finset.mul_sum]
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Fintype.sum_prod_type, Fintype.sum_eq_single (classOf (x, c.1)) fun _ ne => by simp [ne.symm]]
    by_cases same : classOf (a.1, y) = classOf (x, c.1) <;> simp [same]
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (a.1, c.1)), ite_eq_left rfl]
    rfl

variable {classOf F} in
/-- **The cross terms in a tile depend only on longer tiles.** -/
theorem Ordered.crossTerms_congr {length : P × P → Fin T} (ordered : Ordered classOf length) {F' : P × P → Factors R β ρ β}
    {ξ : (P × P) × β × β} (agree : ∀ p, length ξ.1 < length p → F p = F' p) :
    crossTerms classOf F ξ = crossTerms classOf F' ξ := Finset.sum_congr rfl fun q other => by
  split
  · obtain ⟨inRow, inColumn⟩ := ordered ξ.1.1 ξ.1.2 q.1 q.2 ‹_› (Finset.ne_of_mem_erase other)
    rw [agree _ inRow, agree _ inColumn]
  · rfl

end DecodingToLWE.MoreRows
