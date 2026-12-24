import Shared.Algebra.Representations.Young.Tableaux

/-! # The squares of the numbers of tableaux add up to `n!`

In Young's lattice, the walks from a diagram that go up and then down are those that go down and then up, with one more
that returns to its start. -/

noncomputable section

open Finset
open scoped Nat

namespace YoungDiagram

variable {μ ν : YoungDiagram} {c : ℕ × ℕ}

theorem card_sup_add_card_inf (μ ν : YoungDiagram) : (μ ⊔ ν).card + (μ ⊓ ν).card = μ.card + ν.card :=
  card_union_add_card_inter _ _

/-- The diagrams that arise by removing one cell. -/
def below (μ : YoungDiagram) : Finset YoungDiagram := μ.corners.image μ.erase

/-- The diagrams that arise by adding one cell. -/
def above (ν : YoungDiagram) : Finset YoungDiagram := {μ ∈ ofCard (ν.card + 1) | ν.cells ⊆ μ.cells}

theorem mem_below : ν ∈ μ.below ↔ ν ≤ μ ∧ ν.card + 1 = μ.card :=
  mem_image.trans ⟨by rintro ⟨c, hc, rfl⟩; exact ⟨μ.erase_le c, card_erase_add_one hc⟩, fun h => exists_eq_erase h.1 h.2⟩

theorem mem_above : μ ∈ ν.above ↔ ν ≤ μ ∧ ν.card + 1 = μ.card := by
  rw [above, mem_filter, mem_ofCard, and_comm, eq_comm]; rfl

theorem numTableaux_eq_sum_below (h : μ.card ≠ 0) : μ.numTableaux = ∑ ν ∈ μ.below, ν.numTableaux := by
  rw [below, sum_image μ.erase_injOn, numTableaux_eq_sum_corners h]

/-- A cell can be added to the first row, and to the row below each corner. -/
theorem card_above (ν : YoungDiagram) : #ν.above = #ν.below + 1 := by
  have hrows (i) : i ∈ insert 0 (ν.corners.image (·.1 + 1)) ↔ ∀ k < i, ν.rowLen i < ν.rowLen k := by
    rcases i with _ | i
    · simp
    simp only [mem_insert, Nat.succ_ne_zero, false_or, mem_image, mem_corners_iff_rowLen, add_left_inj]
    refine ⟨?_, fun h => ⟨(i, ν.rowLen i - 1), by have := h i i.lt_succ_self; dsimp only; omega, rfl⟩⟩
    rintro ⟨c, hc, rfl⟩ k hk
    have := ν.rowLen_anti _ _ (Nat.le_of_lt_succ hk)
    omega
  have hcard : #(insert 0 (ν.corners.image (·.1 + 1))) = #ν.below + 1 := by
    rw [card_insert_of_notMem (by simp), below, card_image_of_injOn ν.erase_injOn, card_image_of_injOn]
    intro c hc d hd h
    have h : c.1 = d.1 := Nat.succ_injective h
    exact Prod.ext h (Nat.succ_injective ((mem_corners_iff_rowLen.1 hc).1.symm.trans (h ▸ (mem_corners_iff_rowLen.1 hd).1)))
  have hnew (i) : (i, ν.rowLen i) ∉ ν.cells := fun h => (mem_iff_lt_rowLen.1 h).false
  have hcells (i) (hi : ∀ k < i, ν.rowLen i < ν.rowLen k) :
      (ν ⊔ rectangle (i + 1) (ν.rowLen i + 1)).cells = insert (i, ν.rowLen i) ν.cells := by
    ext ⟨a, b⟩
    have := hi a
    simp only [mem_insert, mem_cells, mem_sup, mem_rectangle, Prod.mk.injEq]
    rw [mem_iff_lt_rowLen]
    rcases eq_or_ne a i with rfl | h <;> omega
  rw [← hcard]
  refine (card_bij (fun i _ => ν ⊔ rectangle (i + 1) (ν.rowLen i + 1)) (fun i hi => ?_) (fun i hi j hj h => ?_)
    fun μ hμ => ?_).symm
  · exact mem_above.2 ⟨le_sup_left,
      ((congrArg Finset.card (hcells i ((hrows i).1 hi))).trans (card_insert_of_notMem (hnew i))).symm⟩
  · have h := congrArg cells h
    rw [hcells i ((hrows i).1 hi), hcells j ((hrows j).1 hj)] at h
    exact congrArg Prod.fst ((mem_insert.1 (h ▸ mem_insert_self _ _)).resolve_right (hnew i))
  · obtain ⟨c, hc, hν⟩ := exists_eq_erase (mem_above.1 hμ).1 (mem_above.1 hμ).2
    have hlen : ν.rowLen c.1 = c.2 := by rw [← hν, rowLen_erase hc, ite_eq_left rfl]
    have hi (k) (hk : k < c.1) : ν.rowLen c.1 < ν.rowLen k := by
      rw [hlen, ← hν, rowLen_erase hc, ite_eq_right hk.ne]
      exact mem_iff_lt_rowLen.1 (up_left_mem _ hk.le le_rfl (mem_of_mem_corners hc))
    refine ⟨c.1, (hrows _).2 hi, YoungDiagram.ext ?_⟩
    rw [hcells _ hi, hlen, ← hν, cells_erase hc]
    exact insert_erase (mem_of_mem_corners hc)

/-- Young's lattice is a differential poset. -/
theorem sum_above_sum_below (ν : YoungDiagram) (f : YoungDiagram → ℕ) :
    ∑ μ ∈ ν.above, ∑ κ ∈ μ.below, f κ = ∑ μ ∈ ν.below, ∑ κ ∈ μ.above, f κ + f ν := by
  have key {κ : YoungDiagram} (hne : κ ≠ ν) (h : κ.card = ν.card) : (ν ⊓ κ).card < ν.card := not_le.1 fun hle =>
    hne ((eq_of_le_of_card_le inf_le_right (h ▸ hle)).symm.trans (eq_of_le_of_card_le inf_le_left hle))
  have hup (p : (_ : YoungDiagram) × YoungDiagram) (hp : p ∈ ν.above.sigma (·.below.erase ν)) :
      ν ⊔ p.2 = p.1 ∧ ⟨ν ⊓ p.2, p.2⟩ ∈ ν.below.sigma (·.above.erase ν) := by
    simp only [mem_sigma, Finset.mem_erase, mem_above, mem_below] at hp ⊢
    have := key hp.2.1 (by omega)
    have := card_sup_add_card_inf ν p.2
    have hle := sup_le hp.1.1 hp.2.2.1
    have := card_le_card hle
    exact ⟨eq_of_le_of_card_le hle (by omega), ⟨inf_le_left, by omega⟩, hp.2.1, inf_le_right, by omega⟩
  have hdown (p : (_ : YoungDiagram) × YoungDiagram) (hp : p ∈ ν.below.sigma (·.above.erase ν)) :
      ν ⊓ p.2 = p.1 ∧ ⟨ν ⊔ p.2, p.2⟩ ∈ ν.above.sigma (·.below.erase ν) := by
    simp only [mem_sigma, Finset.mem_erase, mem_above, mem_below] at hp ⊢
    have := key hp.2.1 (by omega)
    have := card_sup_add_card_inf ν p.2
    have hle := le_inf hp.1.1 hp.2.2.1
    have := card_le_card hle
    exact ⟨(eq_of_le_of_card_le hle (by omega)).symm, ⟨le_sup_left, by omega⟩, hp.2.1, le_sup_right, by omega⟩
  have hoff : ∑ μ ∈ ν.above, ∑ κ ∈ μ.below.erase ν, f κ = ∑ μ ∈ ν.below, ∑ κ ∈ μ.above.erase ν, f κ := by
    rw [sum_sigma', sum_sigma']
    exact sum_bij' (fun p _ => ⟨ν ⊓ p.2, p.2⟩) (fun p _ => ⟨ν ⊔ p.2, p.2⟩) (fun p hp => (hup p hp).2)
      (fun p hp => (hdown p hp).2) (fun p hp => by simp only [(hup p hp).1]) (fun p hp => by simp only [(hdown p hp).1])
      fun _ _ => rfl
  rw [sum_congr rfl fun μ (h : μ ∈ ν.above) => (add_sum_erase _ f (mem_below.2 (mem_above.1 h))).symm,
    sum_congr rfl fun μ (h : μ ∈ ν.below) => (add_sum_erase _ f (mem_above.2 (mem_below.1 h))).symm]
  simp only [sum_add_distrib, sum_const, smul_eq_mul, hoff, card_above]
  ring

theorem sum_above_numTableaux (ν : YoungDiagram) : ∑ μ ∈ ν.above, μ.numTableaux = (ν.card + 1) * ν.numTableaux := by
  induction hn : ν.card using Nat.strong_induction_on generalizing ν with | _ n ih => ?_
  have h (μ) (hμ : μ ∈ ν.below) : ∑ κ ∈ μ.above, κ.numTableaux = n * μ.numTableaux := by
    have := (mem_below.1 hμ).2
    rw [ih μ.card (by omega) μ rfl, this, hn]
  rw [sum_congr rfl fun μ (hμ : μ ∈ ν.above) => numTableaux_eq_sum_below (by have := mem_above.1 hμ; omega),
    sum_above_sum_below, sum_congr rfl h, ← mul_sum, add_one_mul]
  rcases eq_or_ne n 0 with rfl | h0
  · simp
  · rw [← numTableaux_eq_sum_below (hn ▸ h0)]

/-- The pairs of standard tableaux of equal shape are as many as the permutations. -/
theorem sum_numTableaux_sq (n : ℕ) : ∑ μ ∈ ofCard n, μ.numTableaux ^ 2 = n ! := by
  induction n with
  | zero =>
    have : ofCard 0 = {rectangle 0 0} := eq_singleton_iff_unique_mem.2 ⟨by simp, fun μ hμ =>
      ext_mem fun c => by simpa using notMem_of_card_eq_zero (mem_ofCard.1 hμ)⟩
    simp [this, numTableaux_of_card_eq_zero]
  | succ n ih =>
    calc ∑ μ ∈ ofCard (n + 1), μ.numTableaux ^ 2
        = ∑ μ ∈ ofCard (n + 1), ∑ ν ∈ μ.below, ν.numTableaux * μ.numTableaux := sum_congr rfl fun μ hμ => by
          rw [← sum_mul, ← numTableaux_eq_sum_below (by simp [mem_ofCard.1 hμ]), sq]
      _ = ∑ ν ∈ ofCard n, ∑ μ ∈ ν.above, ν.numTableaux * μ.numTableaux := sum_comm' fun μ ν => by
          simp only [mem_ofCard, mem_above, mem_below]
          by_cases h : ν ≤ μ <;> simp only [h, true_and, false_and, and_false]
          omega
      _ = (n + 1)! := by
          rw [Nat.factorial_succ, ← ih, mul_sum]
          exact sum_congr rfl fun ν hν => by rw [← mul_sum, sum_above_numTableaux, mem_ofCard.1 hν]; ring

end YoungDiagram
