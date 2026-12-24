import FregeModP.Functionals.Division
import FregeModP.Functionals.SquareBlocks
/-!
# Linearly independent functionals (Section 9)

We need many fake solutions whose degree is far above that in which the equations can be refuted. Each is a product of
two kinds of pieces:

* on a rectangular block, a design of Beame and Riis, which passes the tests of degree D (`Design.survives`);
* on square blocks, the signed sum over all permutations, which breaks no equation and absorbs one degree less than
  its side (`survives_square`).

`Survives p A μ D` says that some fake solution on the vertices `A` first shows at the monomial of `μ`, and passes the
tests of `D` more degrees. This property passes to products (`Survives.union`), so we add the blocks one at a time,
where the paper writes down the whole product. Blocks of side 1 use up any gap that the design does not need.
-/
noncomputable section
namespace FregeModP
open Finset
variable {p m n a b D : ℕ}

/-! ## The designs of Beame and Riis -/

/-- With no columns, the empty matching is a design of degree 0. -/
def Design.empty (p a : ℕ) : Design p a 0 0 where
  V := Fin a
  X := Unit
  isRow _ := true
  rows := by simp
  columns := by simp
  partner _ v := v
  involutive _ _ := rfl
  opposite _ _ _ := rfl
  mass := by simp
  tests _ _ few mem := absurd (card_pos.2 ⟨_, mem⟩) few.not_gt

/-- Doubling `s` times gives a design of degree 2^s - 1, with surplus a p^s and a (p+2)^s vertices. -/
theorem smallest_design (p a s : ℕ) :
    ∃ b, 2 * b + a * p ^ s = a * (p + 2) ^ s ∧ Nonempty (Design p (b + a * p ^ s) b (2 ^ s - 1)) := by
  induction s with
  | zero => exact ⟨0, by simp, by simpa using Nonempty.intro (Design.empty p a)⟩
  | succ s ih =>
    obtain ⟨b, vertices, ⟨design⟩⟩ := ih
    refine ⟨b + a * p ^ s + (p + 1) * b, by rw [pow_succ (p + 2), ← mul_assoc, ← vertices]; ring, ?_⟩
    convert Nonempty.intro design.double using 2
    · ring
    · have := Nat.two_pow_pos s
      omega

/-! ## Padding a design -/

/-- Each layer of the matching forms a square block with one unmatched row and column, and the design takes the rows and
columns that are left. -/
theorem Layered.survives [Fact p.Prime] {μ : Finset (Cell m n)} {layer : Cell m n → ℕ} {ℓ : ℕ} {R : Finset (Fin m)}
    {C : Finset (Fin n)} (h : Layered μ layer ℓ R C) (design : Design p a b D) (rows : #R = ℓ + a)
    (columns : #C = ℓ + b) : Survives p (subBoard R C ∪ coveredBy μ) μ D := by
  induction ℓ generalizing μ layer R C with
  | zero =>
    obtain rfl : μ = ∅ := eq_empty_of_forall_notMem fun e he => Nat.not_lt_zero _ (h.layer_lt e he)
    simpa [coveredBy] using design.survives (R := R) (C := C) (by omega) (by omega)
  | succ ℓ ih =>
    have hR : R.Nonempty := card_pos.1 (by omega)
    have hC : C.Nonempty := card_pos.1 (by omega)
    have square := survives_square (p := p) (h.matching.subset (filter_subset (layer · = 0) μ))
      (fun e he x hx => by rw [mem_filter] at he hx; exact h.antidiagonal e he.1 x hx.1 (by omega))
      (fun e he => h.corner_precedes hR hC (mem_filter.1 he).1) D
    have rest := ih (h.tail (R.min' hR) (C.min' hC)) (by rw [card_erase_of_mem (R.min'_mem hR)]; omega)
      (by rw [card_erase_of_mem (C.min'_mem hC)]; omega)
    have both := square.union rest (h.blocks_disjoint (R.min'_mem hR) (C.min'_mem hC))
    rwa [blocks_cover μ layer (R.min'_mem hR) (C.min'_mem hC), filter_union_filter_not_eq] at both

/-- **A good matching with a large gap marks a fake solution that survives for 2^s - 1 degrees.** -/
theorem Good.survives [Fact p.Prime] {μ : Finset (Cell m n)} {s : ℕ} (good : Good μ) (surplus : m = n + a * p ^ s)
    (room : a * (p + 2) ^ s ≤ 2 * gap μ + a * p ^ s) : Survives p .univ μ (2 ^ s - 1) := by
  obtain ⟨b, vertices, ⟨design⟩⟩ := smallest_design p a s
  have fits : b ≤ gap μ := by omega
  have := good.matching.card_free
  have : gap μ ≤ n - #μ := Nat.sub_le ..
  have all : subBoard (freeRows μ) (freeColumns μ) ∪ coveredBy μ = .univ := by
    refine Set.eq_univ_of_forall fun v => or_iff_not_imp_right.2 fun uncovered => ?_
    obtain i | j := v
    · exact inl_mem_disjSum.2 <| mem_freeRows.2 fun e he eq => uncovered (eq ▸ row_mem_coveredBy he)
    · exact inr_mem_disjSum.2 <| mem_freeColumns.2 fun e he eq => uncovered (eq ▸ column_mem_coveredBy he)
  exact all ▸ (good.layered fits).survives design (by omega) (by omega)

/-- **Lemma 9.1.** A board with surplus a p^s and at least a (p+2)^s vertices has a design of degree 2^s - 1. This is
the case of the empty matching. -/
theorem exists_design (p : ℕ) [Fact p.Prime] {a s n : ℕ} (room : a * (p + 2) ^ s ≤ 2 * n + a * p ^ s) :
    ∃ Λ : Functional p (n + a * p ^ s) n, Λ 1 = 1 ∧ ∀ f ∈ (board p (n + a * p ^ s) n).I (2 ^ s - 1), Λ f = 0 := by
  have good : Good (∅ : Finset (Cell (n + a * p ^ s) n)) := ⟨by simp [IsMatching], by simp, by simp⟩
  obtain ⟨K, sub, -, length⟩ := exists_longestChain (∅ : Finset (Cell (n + a * p ^ s) n))
  obtain ⟨Λ, h⟩ := good.survives (p := p) rfl (by simpa [gap, ← length, subset_empty.1 sub] using room)
  exact ⟨Λ, by simpa using h.marks, by simpa using h.vanishes⟩

/-! ## Linear independence -/

/-- The monomials of marks of one size are independent modulo the tests that their fake solutions pass. For in a linear
relation, the fake solution of the heaviest term would vanish on the relation and on all other terms. -/
theorem marks_independent {k : ℕ} {G : Finset (Finset (Cell m n))} (survive : ∀ μ ∈ G, #μ = k ∧ Survives p .univ μ D) :
    LinearIndependent (ZMod p) fun μ : G => ((board p m n).I (k + D)).mkQ (monomial p μ.1) := by
  refine Fintype.linearIndependent_iff.2 fun c relation σ => not_not.1 fun nonzero => ?_
  obtain ⟨μ, coefficient, heaviest⟩ := Lighter.exists_heaviest (S := {μ | c μ ≠ 0}) Subtype.val_injective ⟨σ, nonzero⟩
  obtain ⟨rfl, Λ, fake⟩ := survive μ μ.2
  simp only [← map_smul, ← map_sum] at relation
  have zero := fake.vanishes _ ((Submodule.Quotient.mk_eq_zero _).1 relation)
  have others (τ) (ne : τ ≠ μ) : Λ (c τ • monomial p τ.1) = 0 := by
    by_cases absent : c τ = 0
    · simp [absent]
    · simp [fake.lighter τ (heaviest τ absent ne)]
  rw [map_sum, Fintype.sum_eq_single μ others] at zero
  exact coefficient (by simpa [fake.marks] using zero)

/-- **Lemma 9.2.** The rank ρ(k, k + 2^s - 1) is at least the number of good matchings of size `k` whose gap is at least
a ((p+2)^s - p^s) / 2. -/
theorem card_good_le_rank (p : ℕ) [Fact p.Prime] {a s m n g : ℕ} (hm : m = n + a * p ^ s)
    (hg : a * (p + 2) ^ s ≤ 2 * g + a * p ^ s) (k : ℕ) :
    #{μ ∈ goodMatchings m n g | #μ = k} ≤ (board p m n).rank k (k + (2 ^ s - 1)) := by
  have survive (μ) (hμ : μ ∈ (goodMatchings m n g).filter (#· = k)) : #μ = k ∧ Survives p .univ μ (2 ^ s - 1) := by
    rw [mem_filter, mem_goodMatchings] at hμ
    exact ⟨hμ.2, hμ.1.1.survives hm (by omega)⟩
  refine ((finrank_span_eq_card (marks_independent survive)).trans (Fintype.card_coe _)).ge.trans ?_
  refine Submodule.finrank_mono (Submodule.span_le.2 (Set.range_subset_iff.2 fun μ => ?_))
  exact Submodule.mem_map_of_mem (monomial_mem (survive μ μ.2).1.le)

end FregeModP
