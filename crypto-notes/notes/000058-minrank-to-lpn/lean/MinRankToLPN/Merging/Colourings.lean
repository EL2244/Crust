import MinRankToLPN.Merging.Histories
import MinRankToLPN.Merging.Sampling
import Shared.LinearAlgebra.Sums

/-!
# Colourings under which every cross term reads few bits (Lemma 11.4)

The bits of the position form `G` blocks. Block `j` waits in the slice index, where every node reads it, until generation `j` deals it
out. From then on its bits die out. So a node reads, beside the waiting bits, only the last few blocks and a sprinkling of the rest.
-/

noncomputable section
namespace MinRankToLPN.Merging
open Finset Generation

variable (g : ℕ) [NeZero g] (Idx : Type) [Fintype Idx]

/-- Histories for all bits, such that each node reads at most `size` bits that are no longer waiting, and each product deals at most
`thin` of them to each factor. -/
structure Layout (Bit : Type) (G size thin : ℕ) where
  block : Bit → Fin G
  history : Bit → History g Idx
  possible : ∀ x, (history x).Possible (block x) G
  small : ∀ j ≤ G, ∀ P, ∃ own : Finset Bit, #own ≤ size ∧ ∀ x, x ∈ own ↔ block x ≤ j ∧ P ∈ (history x).readers j
  narrow : ∀ j < G, ∀ β u, ∃ part : Finset Bit, #part ≤ thin ∧
    ∀ x, block x ≤ j → β.1 ∈ (history x).readers j → (history x).colour j β = u → x ∈ part

omit [NeZero g] in
/-- The bound of Lemma 11.3, summed over the blocks that have been dealt out. -/
theorem sum_blocks_le {G j : ℕ} (le : j ≤ G) {c : ℝ} (hc : 0 ≤ c) {p : ℕ → ℝ} (waiting : ∀ b, j < b → p b = 0)
    (dealt : ∀ b k, b + k = j → p b ≤ c * (10 * √(g / (k + 1)))) : ∑ b : Fin G, p b ≤ c * (20 * √(g * (G + 1))) := by
  let bound (k : ℕ) : ℝ := c * (10 * √g) * (√k)⁻¹
  have one (b : ℕ) : p b ≤ if b ≤ j then bound (j - b + 1) else 0 := by
    split_ifs with h
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      refine (dealt b k rfl).trans_eq ?_
      rw [Nat.add_sub_cancel_left, Real.sqrt_div g.cast_nonneg, ← mul_div_assoc, div_eq_mul_inv, ← Nat.cast_add_one, ← mul_assoc]
    · exact (waiting b (by omega)).le
  calc _ ≤ ∑ b : Fin G with b.val ≤ j, bound (j - b + 1) := (sum_le_sum fun b _ => one b.1).trans (sum_filter _ _).ge
    _ = ∑ k ∈ image (fun b : Fin G => j - b + 1) {b | b.val ≤ j}, bound k :=
      (sum_image fun b hb b' hb' eq => by simp at hb hb' eq; omega).symm
    _ ≤ ∑ k ∈ Icc 1 (G + 1), bound k :=
      sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 fun b _ => mem_Icc.2 (by omega)) fun k _ _ => by simp only [bound]; positivity
    _ ≤ c * (10 * √g) * (2 * √(G + 1 : ℕ)) :=
      (mul_sum _ _ _).ge.trans (mul_le_mul_of_nonneg_left (Real.sum_Icc_inv_sqrt_le _) (by positivity))
    _ = _ := by rw [Real.sqrt_mul g.cast_nonneg, Nat.cast_succ]; ring

variable {g Idx} in
/-- Take one bit from each block that has been dealt out. On average a node reads `O(√(g G))` of them. -/
theorem sum_pr_reads_le {G j : ℕ} (le : j ≤ G) (P : (generation g Idx j).Node) :
    ∑ b : Fin G, ((randomHistory g Idx b G).pr fun H => b.val ≤ j ∧ P ∈ H.readers j) ≤ 1 * (20 * √(g * (G + 1))) :=
  sum_blocks_le g le zero_le_one (p := fun b => (randomHistory g Idx b G).pr fun H => b ≤ j ∧ P ∈ H.readers j)
    (fun b lt => Law.pr_eq_zero _ fun _ h => lt.not_ge h.1) fun b k eq => by
      subst eq
      exact ((Law.pr_mono _ fun _ h => h.2).trans (pr_reads_le (by omega) P)).trans_eq (one_mul _).symm

variable {g Idx} in
/-- A factor gets a fraction `1 / g` of these. -/
theorem sum_pr_dealt_le {G j : ℕ} (lt : j < G) (β : (generation g Idx j).Node × Idx) (u : Fin g) :
    ∑ b : Fin G, ((randomHistory g Idx b G).pr fun H => b.val ≤ j ∧ β.1 ∈ H.readers j ∧ H.colour j β = u) ≤
      1 / g * (20 * √(g * (G + 1))) :=
  sum_blocks_le g lt.le (by positivity)
    (p := fun b => (randomHistory g Idx b G).pr fun H => b ≤ j ∧ β.1 ∈ H.readers j ∧ H.colour j β = u)
    (fun b lt => Law.pr_eq_zero _ fun _ h => lt.not_ge h.1) fun b k eq => by
      subst eq
      exact (Law.pr_mono _ fun _ h => h.2).trans (pr_dealt_le (by omega) β u)

/-- **Lemma 11.4.** With `G` blocks of `w` bits, each node reads only as many bits as there are in `A = O(√(g G))` blocks, and each
factor only as many as there are in `A' = O(A / g)` blocks. -/
theorem exists_layout {G A A' w nodes : ℕ} (long : 41 ^ 2 * (g * (G + 1)) ≤ A ^ 2) (share : A ≤ g * A') (spare : 41 ≤ A')
    (count : ∀ j ≤ G, Fintype.card (generation g Idx j).Node ≤ nodes)
    (wide : (G + 1) * (nodes * (Fintype.card Idx * g + 1)) ≤ 2 ^ w) :
    Nonempty (Layout g Idx (Fin G × Fin w) G (A * w) (A' * w)) := by
  classical
  let event (e : Σ j : Fin (G + 1), (generation g Idx j).Node × Option (Idx × Fin g)) (b : ℕ) (H : History g Idx) : Prop :=
    b ≤ e.1 ∧ e.2.1 ∈ H.readers e.1 ∧ ∀ d ∈ e.2.2, H.colour e.1 (e.2.1, d.1) = d.2
  obtain ⟨H, mem, few⟩ := exists_sample_few (fun x : Fin G × Fin w => randomHistory g Idx x.1 G) (fun e x => event e x.1) (L := w)
    (Fintype.card_sigma.trans_le ((sum_le_sum fun j _ => (Fintype.card_prod _ _).trans_le
      (Nat.mul_le_mul_right _ (count j.1 (by omega)))).trans (by simpa using wide)))
  have lower : 1 ≤ √(g * (G + 1)) := Real.one_le_sqrt.2 (by exact_mod_cast Nat.mul_pos (NeZero.pos g) G.succ_pos)
  have upper : √(g * (G + 1)) ≤ A / 41 := by
    have long : (41 ^ 2 * (g * (G + 1)) : ℝ) ≤ A ^ 2 := by exact_mod_cast long
    exact Real.sqrt_le_iff.2 ⟨by positivity, by linarith⟩
  have bound (e) {c : ℝ} {n : ℕ} (mean : ∑ b : Fin G, (randomHistory g Idx b G).pr (event e b) ≤ c) (room : 1 + 2 * c ≤ n) :
      #{x : Fin G × Fin w | event e x.1 (H x)} ≤ n * w := by
    refine (Nat.cast_le (α := ℝ)).1 ((few e).trans ?_)
    simp only [Fintype.sum_prod_type, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
    push_cast
    linarith [mul_le_mul_of_nonneg_left mean w.cast_nonneg, mul_le_mul_of_nonneg_left room w.cast_nonneg]
  refine ⟨⟨Prod.fst, H, fun x => (possible_of_mem_support (mem x)).imp_right fun h j lt => h j (by omega),
    fun j le P => ⟨_, bound ⟨⟨j, by omega⟩, P, none⟩ ((sum_le_sum fun b _ => Law.pr_mono _ fun _ h => ⟨h.1, h.2.1⟩).trans
      (sum_pr_reads_le le P)) (by linarith), by simp [event]⟩,
    fun j lt β u => ⟨_, bound ⟨⟨j, by omega⟩, β.1, some (β.2, u)⟩ ((sum_le_sum fun b _ => Law.pr_mono _ fun _ h =>
      ⟨h.1, h.2.1, h.2.2 _ rfl⟩).trans (sum_pr_dealt_le lt β u)) ?_, fun x dealt reads colour => by simp [event, dealt, reads, colour]⟩⟩⟩
  have pos : (0 : ℝ) < g := Nat.cast_pos.2 (NeZero.pos g)
  have share : (1 / g * A : ℝ) ≤ A' := by
    rw [one_div, inv_mul_le_iff₀ pos]
    exact_mod_cast share
  have spare : (41 : ℝ) ≤ A' := by exact_mod_cast spare
  linarith [mul_le_mul_of_nonneg_left upper (show (0 : ℝ) ≤ 1 / g by positivity)]

end MinRankToLPN.Merging
