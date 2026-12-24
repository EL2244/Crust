import Shared.LinearAlgebra.Sums
import QuantumEvenMansour.BadKeys.Capture

/-! # A sparse database has few short chains with both endpoints in a given set (Lemma 11.6)

These chains are the edges of a bipartite graph on the entries of two rounds. Sparseness says that a subgraph of large
minimum degree has few vertices, and removing the vertices in order of degree then counts the edges. -/

noncomputable section
namespace QuantumEvenMansour.BadKeys
open Finset Function

/-- A bipartite graph has few edges if, for each `d ≥ a`, its subgraphs of minimum degree `d` have at most `W / d`
vertices. -/
theorem edges_le_of_small_cores {α β : Type} [DecidableEq α] [DecidableEq β] (r : α → β → Prop) [∀ x y, Decidable (r x y)]
    {a W : ℝ} (ha : 0 < a) (hW : 0 ≤ W) (s : Finset α) (t : Finset β)
    (cores : ∀ A ⊆ s, ∀ B ⊆ t, ∀ d : ℝ, a ≤ d → (∀ x ∈ A, d ≤ #{y ∈ B | r x y}) → (∀ y ∈ B, d ≤ #{x ∈ A | r x y}) →
      #A + #B ≤ W / d) :
    (∑ x ∈ s, ∑ y ∈ t, if r x y then 1 else 0) ≤ ∑ i ∈ range (#s + #t), (a + W / (i + 1)) := by
  suffices ∀ m, ∀ A ⊆ s, ∀ B ⊆ t, #A + #B = m →
      (∑ x ∈ A, ∑ y ∈ B, if r x y then 1 else 0) ≤ ∑ i ∈ range m, (a + W / (i + 1)) from
    this _ s (Subset.refl s) t (Subset.refl t) rfl
  intro m
  induction m with
  | zero => intro A _ B _ size; simp [card_eq_zero.1 (show #A = 0 by omega)]
  | succ m ih =>
    intro A hA B hB size
    rw [sum_range_succ]
    by_contra many
    have pos : (0 : ℝ) < m + 1 := by positivity
    have core := cores A hA B hB (a + W / (m + 1)) (le_add_of_nonneg_right (by positivity))
      (fun x hx => by
        have := ih (A.erase x) ((erase_subset x A).trans hA) B hB (by have := card_erase_add_one hx; omega)
        rw [← add_sum_erase A _ hx, ← natCast_card_filter] at many
        linarith)
      (fun y hy => by
        have := ih A hA (B.erase y) ((erase_subset y B).trans hB) (by have := card_erase_add_one hy; omega)
        rw [sum_comm] at this many
        rw [← add_sum_erase B _ hy, ← natCast_card_filter] at many
        linarith)
    rw [show (#A + #B : ℝ) = m + 1 by exact_mod_cast size, le_div_iff₀ (by positivity), mul_add,
      mul_div_cancel₀ _ pos.ne'] at core
    linarith [mul_pos pos ha]

variable {X Key : Type} [Fintype X] [DecidableEq X] [AddCommGroup X] [Fintype Key] {k₁ k₂ k₃ : Key → X} {n t : ℕ}
  {I I' : Table X}

/-- For some key, the entries `e` and `e'` form a chain with both endpoints in `A`. -/
abbrev Linked (k₁ k₂ k₃ : Key → X) (A : Finset X) (e e' : X × X) : Prop :=
  ∃ K, e.1 - k₁ K ∈ A ∧ e.2 + k₂ K = e'.1 ∧ e'.2 + k₃ K ∈ A

theorem card_core_le (h₁ : Injective k₁) (h₂ : Injective k₂) (h₃ : Injective k₃) (hn : 1 ≤ n) (matching : IsMatching I)
    (matching' : IsMatching I') (sparse : Sparse n k₁ k₂ I) (sparse' : Sparse n k₂ k₃ I') (A : Finset X) {d : ℝ}
    (hd : 4 * n ≤ d) (degree : ∀ e ∈ I, d ≤ #{e' ∈ I' | Linked k₁ k₂ k₃ A e e'})
    (degree' : ∀ e' ∈ I', d ≤ #{e ∈ I | Linked k₁ k₂ k₃ A e e'}) : #I + #I' ≤ 32 * n ^ 2 * #A / d := by
  have one : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  have pos : 0 < d := by linarith
  -- Keep each point of `A` with probability 4n / d, and each entry of the other round with probability 1 / (4n).
  have outer : 4 * n / d ≤ 1 := (div_le_one pos).2 hd
  have inner : 1 / (4 * n : ℝ) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have enough {m : ℕ} (h : d ≤ m) : 1 ≤ m * (4 * n / d * (1 / (4 * n))) :=
    ((one_le_div pos).2 h).trans (le_of_eq (by field_simp))
  have first := sparse.card_le_of_many_captors h₁ h₂ A (I'.image Prod.fst) (by positivity) outer (by positivity) inner
    fun e he => enough <| (degree e he).trans <| Nat.cast_le.2 <|
      card_le_card_of_forall_subsingleton (fun e' K => e.2 + k₂ K = e'.1) (fun e' mem => by
        obtain ⟨he', K, left, link, -⟩ := mem_filter.1 mem
        exact ⟨K, mem_captors.2 ⟨left, mem_image.2 ⟨e', he', link.symm⟩⟩, link⟩)
      fun K _ a ⟨ha, h⟩ b ⟨hb, h'⟩ => Prod.ext (h.symm.trans h')
        ((matching' a (mem_filter.1 ha).1 b (mem_filter.1 hb).1).1 (h.symm.trans h'))
  have second := sparse'.card_le_of_many_captors h₂ h₃ (I.image Prod.snd) A (by positivity) inner (by positivity) outer
    fun e' he' => by
      rw [mul_comm (1 / _)]
      refine enough <| (degree' e' he').trans <| Nat.cast_le.2 <| card_le_card_of_forall_subsingleton
        (fun e K => e.2 = e'.1 - k₂ K) (fun e mem => ?_) fun K _ a ⟨ha, h⟩ b ⟨hb, h'⟩ =>
          Prod.ext ((matching a (mem_filter.1 ha).1 b (mem_filter.1 hb).1).2 (h.trans h'.symm)) (h.trans h'.symm)
      obtain ⟨he, K, -, link, right⟩ := mem_filter.1 mem
      exact ⟨K, mem_captors.2 ⟨mem_image.2 ⟨e, he, eq_sub_of_add_eq link⟩, right⟩, eq_sub_of_add_eq link⟩
  have quarter (m : ℝ) : n * (m * (1 / (4 * n))) = m / 4 := by field_simp
  have inputs : (#(I'.image Prod.fst) : ℝ) ≤ #I' := Nat.cast_le.2 card_image_le
  have outputs : (#(I.image Prod.snd) : ℝ) ≤ #I := Nat.cast_le.2 card_image_le
  rw [mul_add, quarter] at first second
  rw [show 32 * (n : ℝ) ^ 2 * #A / d = 8 * (n * (#A * (4 * n / d))) by ring]
  linarith

/-- **Lemma 11.6**, with 64 in place of the paper's 6. This is the source of the factor n³. -/
theorem card_linked_le (h₁ : Injective k₁) (h₂ : Injective k₂) (h₃ : Injective k₃) (hn : 1 ≤ n) (matching : IsMatching I)
    (matching' : IsMatching I') (sparse : Sparse n k₁ k₂ I) (sparse' : Sparse n k₂ k₃ I') (size : #I + #I' ≤ 2 * t)
    (small : 2 * t ≤ 2 ^ n) (A : Finset X) : #{p ∈ I ×ˢ I' | Linked k₁ k₂ k₃ A p.1 p.2} ≤ 64 * n ^ 3 * (#A + t) := by
  have one : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  have edges := edges_le_of_small_cores (Linked k₁ k₂ k₃ A) (a := 4 * n) (W := 32 * n ^ 2 * #A) (by positivity)
    (by positivity) I I' fun C hC C' hC' d hd => card_core_le h₁ h₂ h₃ hn (matching.mono hC) (matching'.mono hC')
      (sparse.mono hC) (sparse'.mono hC') A hd
  rw [← sum_product', ← natCast_card_filter] at edges
  simp only [sum_add_distrib, div_eq_mul_inv, sum_const, card_range, nsmul_eq_mul] at edges
  rw [← mul_sum] at edges
  have harmonic : ∑ i ∈ range (#I + #I'), (i + 1 : ℝ)⁻¹ ≤ 2 * n := by
    refine (sum_le_sum_of_subset_of_nonneg (range_mono (size.trans small)) fun _ _ _ => by positivity).trans
      ((Real.sum_range_inv_le_one_add_log _).trans ?_)
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
    nlinarith [Real.log_le_sub_one_of_pos (x := 2) two_pos]
  have vertices : ((#I + #I' : ℕ) : ℝ) * (4 * n) ≤ 2 * t * (32 * n ^ 3) :=
    mul_le_mul (by exact_mod_cast size) (by linarith [le_self_pow₀ one three_ne_zero]) (by positivity) (by positivity)
  rw [← Nat.cast_le (α := ℝ)]
  push_cast at edges vertices ⊢
  linarith [mul_le_mul_of_nonneg_left harmonic (show (0 : ℝ) ≤ 32 * n ^ 2 * #A by positivity)]

end QuantumEvenMansour.BadKeys
