import Shared.Algebra.Additive.Sumsets

/-!
# The spread of one function (Lemma 15.2)

A function is studied through its graph `Γ`. Its spread at `ω` measures how many values `λ(y) + ω λ(y')` typically takes
when `y + ω y'` is held fixed, and a line has spread one. For a graph with few differences we show two things. Going
from `ω` to `ω + 1` costs only a constant factor. If the spread is bounded for half of all `ω`, the graph lies on a few
parallel lines.
-/

namespace ShamirLeakage.Affine

open Finset Pointwise

variable {p : ℕ} [Fact p.Prime] {ω : ZMod p}

section Energy

variable {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [DecidableEq V]

/-- The solutions in `Γ` of `c + ω a = c' + ω b`, each given by `((a, b), c)`. Their number is the paper's `𝓔_ω(Γ)`.
Unless `ω = 0`, that is the additive energy of `Γ` and its dilate `ω • Γ`. -/
def quadruples (ω : ZMod p) (Γ : Finset V) : Finset ((V × V) × V) := {t ∈ (Γ ×ˢ Γ) ×ˢ Γ | t.2 + ω • (t.1.1 - t.1.2) ∈ Γ}

theorem mem_add_smul {A Γ : Finset V} {x : V} : x ∈ A + ω • Γ ↔ ∃ a ∈ A, ∃ b ∈ Γ, a + ω • b = x := by
  simp only [mem_add, mem_smul_finset, exists_exists_and_eq_and]

theorem mem_quadruples {Γ : Finset V} {t : (V × V) × V} :
    t ∈ quadruples ω Γ ↔ t.1.1 ∈ Γ ∧ t.1.2 ∈ Γ ∧ t.2 ∈ Γ ∧ t.2 + ω • (t.1.1 - t.1.2) ∈ Γ := by
  simp only [quadruples, mem_filter, mem_product, and_assoc]

theorem card_quadruples_zero (Γ : Finset V) : #(quadruples (0 : ZMod p) Γ) = #Γ ^ 3 := by
  rw [quadruples, filter_true_of_mem fun t ht => by simpa using (mem_product.1 ht).2]
  simp [pow_succ]

theorem addEnergy_le_card_quadruples (ω : ZMod p) (Γ : Finset V) : addEnergy Γ (ω • Γ) ≤ #(quadruples ω Γ) := by
  refine card_le_card_of_surjOn (fun t => ((t.2, t.2 + ω • (t.1.1 - t.1.2)), ω • t.1.1, ω • t.1.2)) ?_
  rintro ⟨⟨c, c'⟩, x, y⟩ h
  simp only [mem_coe, mem_filter, mem_product, mem_smul_finset] at h
  obtain ⟨⟨⟨hc, hc'⟩, ⟨a, ha, rfl⟩, b, hb, rfl⟩, same⟩ := h
  obtain rfl : c + ω • (a - b) = c' := by rw [smul_sub, ← add_sub_assoc, same, add_sub_cancel_right]
  exact ⟨((a, b), c), mem_quadruples.2 ⟨ha, hb, hc, hc'⟩, rfl⟩

/-- Few sums mean many quadruples, by the Cauchy–Schwarz inequality. -/
theorem card_pow_le_sums_mul_quadruples (ω : ZMod p) (Γ : Finset V) : #Γ ^ 4 ≤ #(Γ + ω • Γ) * #(quadruples ω Γ) := by
  obtain rfl | nonempty := Γ.eq_empty_or_nonempty
  · simp
  obtain rfl | ne := eq_or_ne ω 0
  · rw [card_quadruples_zero, zero_smul_finset nonempty, add_zero, pow_succ']
  calc #Γ ^ 4 = #Γ ^ 2 * #(ω • Γ) ^ 2 := by
        rw [smul_finset_def, card_image_of_injective _ (smul_right_injective V ne), ← pow_add]
    _ ≤ _ := by grw [le_card_add_mul_addEnergy, addEnergy_le_card_quadruples]

end Energy

/-- `Γ` is the graph of a function on a dense set, and has few differences. -/
structure IsPiece (K : ℕ) (Γ : Finset (ZMod p × ZMod p)) : Prop where
  graph : Set.InjOn Prod.fst (Γ : Set (ZMod p × ZMod p))
  dense : p ≤ K * #Γ
  differences : #(Γ - Γ) ≤ K * #Γ

/-- The spread of `Γ` at `ω`, which is `p ^ 3 / 𝓔_ω(Γ)`, is at most `L`. -/
abbrev SpreadAtMost (L : ℕ) (ω : ZMod p) (Γ : Finset (ZMod p × ZMod p)) : Prop := p ^ 3 ≤ L * #(quadruples ω Γ)

variable {K L : ℕ} {Γ : Finset (ZMod p × ZMod p)}

theorem card_graph_le (h : Set.InjOn Prod.fst (Γ : Set (ZMod p × ZMod p))) : #Γ ≤ p := by
  simpa using card_le_card_of_injOn (t := univ) Prod.fst (fun _ _ => mem_univ _) h

namespace IsPiece

variable (h : IsPiece K Γ)
include h

theorem nonempty : Γ.Nonempty := card_pos.1 (Nat.pos_of_mul_pos_left ((Fact.out : p.Prime).pos.trans_le h.dense))

theorem differences_le : #(Γ - Γ) ≤ K * p := by grw [h.differences, card_graph_le h.graph]

theorem spreadAtMost_zero (hL : K ^ 3 ≤ L) : SpreadAtMost L 0 Γ := by
  grw [SpreadAtMost, card_quadruples_zero, ← hL, ← mul_pow, ← h.dense]

/-- Bounded spread means few sums: `Γ` overlaps a translate of `-ω Γ`, and Ruzsa's argument applies. -/
theorem card_add_smul_le (spread : SpreadAtMost L ω Γ) : #(Γ + ω • Γ) ≤ K ^ 2 * L * p := by
  obtain ⟨⟨a, c⟩, -, overlap⟩ : ∃ t ∈ Γ ×ˢ Γ, p ≤ L * #{b ∈ Γ | t.2 + ω • (t.1 - b) ∈ Γ} := by
    have total : #(quadruples ω Γ) = ∑ t ∈ Γ ×ˢ Γ, #{b ∈ Γ | t.2 + ω • (t.1 - b) ∈ Γ} := by
      simp only [quadruples, card_filter, sum_product]
      exact sum_congr rfl fun _ _ => sum_comm
    have := card_graph_le h.graph
    refine exists_le_of_sum_le (h.nonempty.product h.nonempty) ?_
    rw [← Finset.mul_sum, ← total, sum_const, smul_eq_mul, card_product]
    exact le_trans (by rw [pow_succ, sq]; gcongr) spread
  have ruzsa : #(Γ + ω • Γ) * #{b ∈ Γ | c + ω • (a - b) ∈ Γ} ≤ #((Γ - Γ) ×ˢ (Γ - Γ)) := by
    refine card_mul_card_le_of_representations (fun t => t.1 + ω • t.2 + c + ω • a) fun s hs => ?_
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add_smul.1 hs
    refine ⟨fun b => (x - (c + ω • (a - b)), y - b), fun b b' same => sub_right_injective (congrArg Prod.snd same),
      fun b hb => ⟨mem_product.2 ⟨sub_mem_sub hx (mem_filter.1 hb).2, sub_mem_sub hy (mem_filter.1 hb).1⟩, ?_⟩⟩
    simp only [smul_sub]
    abel
  refine Nat.le_of_mul_le_mul_right ?_ (Fact.out : p.Prime).pos
  calc _ ≤ L * (#(Γ + ω • Γ) * #{b ∈ Γ | c + ω • (a - b) ∈ Γ}) := by rw [mul_left_comm]; gcongr
    _ ≤ L * (K * p * (K * p)) := by grw [ruzsa, card_product, h.differences_le]
    _ = _ := by ring

/-- **Lemma 15.2(a).** If the spread at `ω` is bounded, then `λ(y) + (ω + 1) λ(y')` lies in a short list that depends
only on `y + (ω + 1) y'`. -/
theorem card_list_le (spread : SpreadAtMost L ω Γ) (y : ZMod p) :
    #{y' | (y, y') ∈ Γ + (ω + 1) • Γ} ≤ K ^ 7 * L := by
  have pos := card_pos.2 h.nonempty
  have pluennecke : #(Γ + Γ + Γ - Γ) ≤ K ^ 4 * #Γ := by
    have := pluennecke_ruzsa_of_sub (B := Γ) (K := K) h.nonempty (by exact_mod_cast h.differences) 3 1
    rw [succ_nsmul, two_nsmul, one_nsmul] at this
    exact_mod_cast this
  have sums : #(Γ + Γ + Γ + ω • Γ) ≤ K ^ 6 * L * p := by
    refine Nat.le_of_mul_le_mul_right ?_ pos
    grw [card_add_mul_le_card_sub_mul_card_add, pluennecke, h.card_add_smul_le spread]
    linarith
  -- The translates of a graph by the points of a vertical line are disjoint.
  set list : Finset (ZMod p) := {y' | (y, y') ∈ Γ + (ω + 1) • Γ}
  have translates : #(list ×ˢ Γ) ≤ #(Γ + Γ + Γ + ω • Γ) := by
    refine card_le_card_of_injOn (fun t => (y, t.1) + t.2) (fun t ht => ?_) fun t ht t' ht' same => ?_
    · obtain ⟨a, ha, b, hb, sum⟩ := mem_add_smul.1 (mem_filter.1 (mem_product.1 ht).1).2
      refine mem_add_smul.2 ⟨_, add_mem_add (add_mem_add ha hb) (mem_product.1 ht).2, b, hb, ?_⟩
      simp only [← sum, add_smul, one_smul]
      abel
    · have point : t.2 = t'.2 :=
        h.graph (mem_product.1 ht).2 (mem_product.1 ht').2 (add_left_cancel (congrArg Prod.fst same))
      exact Prod.ext (by simpa [point] using congrArg Prod.snd same) point
  rw [card_product] at translates
  exact Nat.le_of_mul_le_mul_right
    (((translates.trans sums).trans (Nat.mul_le_mul_left _ h.dense)).trans_eq (by ring)) pos

/-- If the spread is bounded for half of all `ω`, some line contains many points of `Γ`. -/
theorem exists_rich_line (large : 4 * L ≤ p) (often : p ≤ 2 * #{ω | SpreadAtMost L ω Γ}) :
    ∃ a ∈ Γ, ∃ b ∈ Γ, a ≠ b ∧ ∃ c, p ≤ 4 * L * #{ω : ZMod p | c + ω • (a - b) ∈ Γ} := by
  by_contra! poor
  have size := card_graph_le h.graph
  have lower : ∑ ω with SpreadAtMost L ω Γ, p ^ 3 ≤ ∑ ω : ZMod p, L * #(quadruples ω Γ) :=
    (sum_le_sum fun ω hω => (mem_filter.1 hω).2).trans (sum_le_sum_of_subset (filter_subset _ _))
  have swap : ∑ ω : ZMod p, #(quadruples ω Γ) =
      ∑ t ∈ (Γ ×ˢ Γ) ×ˢ Γ, #{ω : ZMod p | t.2 + ω • (t.1.1 - t.1.2) ∈ Γ} := by
    simp only [quadruples, card_filter]
    exact sum_comm
  have upper : ∑ t ∈ (Γ ×ˢ Γ) ×ˢ Γ, 4 * L * #{ω : ZMod p | t.2 + ω • (t.1.1 - t.1.2) ∈ Γ} <
      ∑ t ∈ (Γ ×ˢ Γ) ×ˢ Γ, ((if t.1.1 = t.1.2 then p * p else 0) + p) := by
    refine sum_lt_sum_of_nonempty ((h.nonempty.product h.nonempty).product h.nonempty) fun t ht => ?_
    simp only [mem_product] at ht
    split_ifs with same
    · exact (Nat.mul_le_mul large ((card_le_univ _).trans_eq (ZMod.card p))).trans_lt
        (Nat.lt_add_of_pos_right (Fact.out : p.Prime).pos)
    · exact (poor _ ht.1.1 _ ht.1.2 same _).trans_eq (zero_add p).symm
  have total : ∑ t ∈ (Γ ×ˢ Γ) ×ˢ Γ, ((if t.1.1 = t.1.2 then p * p else 0) + p) ≤ p * (p * (p * p)) + p * p * p * p := by
    rw [sum_add_distrib, sum_product_right]
    simp only [sum_product, sum_ite_eq]
    rw [sum_ite_of_true fun _ => id]
    simp only [sum_const, smul_eq_mul, ← mul_assoc]
    gcongr
  rw [sum_const, smul_eq_mul, ← Finset.mul_sum, swap] at lower
  rw [← Finset.mul_sum] at upper
  linarith [Nat.mul_le_mul_right (p ^ 3) often]

/-- **Lemma 15.2(b).** If the spread is bounded for half of all `ω`, then `Γ` lies on a few parallel lines. -/
theorem exists_slope (large : 4 * L ≤ p) (often : p ≤ 2 * #{ω | SpreadAtMost L ω Γ}) :
    ∃ slope, #(Γ.image fun γ => γ.2 - slope * γ.1) ≤ 4 * K * L := by
  obtain ⟨a, ha, b, hb, ne, c, rich⟩ := h.exists_rich_line large often
  obtain ⟨slope, hs⟩ : ∃ slope, slope * (a.1 - b.1) = a.2 - b.2 :=
    ⟨_, div_mul_cancel₀ _ (sub_ne_zero.2 fun same => ne (h.graph ha hb same))⟩
  have disjoint : #(Γ.image fun γ => γ.2 - slope * γ.1) * #{ω : ZMod p | c + ω • (a - b) ∈ Γ} ≤ #(Γ - Γ) := by
    refine card_mul_card_le_of_representations (fun t => t.2 + c.2 - slope * (t.1 + c.1)) fun x hx => ?_
    obtain ⟨γ, hγ, rfl⟩ := mem_image.1 hx
    refine ⟨fun ω => γ - (c + ω • (a - b)),
      sub_right_injective.comp ((add_right_injective c).comp (smul_left_injective _ (sub_ne_zero.2 ne))),
      fun ω hω => ⟨sub_mem_sub hγ (mem_filter.1 hω).2, ?_⟩⟩
    show γ.2 - (c.2 + ω * (a.2 - b.2)) + c.2 - slope * (γ.1 - (c.1 + ω * (a.1 - b.1)) + c.1) = γ.2 - slope * γ.1
    linear_combination ω * hs
  refine ⟨slope, Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _ rich).trans ?_) (Fact.out : p.Prime).pos⟩
  linarith [Nat.mul_le_mul_left L (disjoint.trans h.differences_le)]

end IsPiece

end ShamirLeakage.Affine
