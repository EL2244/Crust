import Shared.Algebra.Representations.Young.Tableaux

/-! # Lower bounds on the number of standard tableaux -/

open Finset

namespace YoungDiagram

variable {μ : YoungDiagram} {c d : ℕ × ℕ}

theorem numTableaux_erase_le (hc : c ∈ μ.corners) : (μ.erase c).numTableaux ≤ μ.numTableaux := by
  rw [numTableaux_eq_sum_corners (μ := μ) (by have := card_erase_add_one hc; omega)]
  exact single_le_sum (f := fun c => (μ.erase c).numTableaux) (fun _ _ => Nat.zero_le _) hc

theorem numTableaux_erase_add_le (hc : c ∈ μ.corners) (hd : d ∈ μ.corners) (h : c ≠ d) :
    (μ.erase c).numTableaux + (μ.erase d).numTableaux ≤ μ.numTableaux := by
  rw [numTableaux_eq_sum_corners (μ := μ) (by have := card_erase_add_one hc; omega),
    ← sum_pair (f := fun c => (μ.erase c).numTableaux) h]
  exact sum_le_sum_of_subset (insert_subset hc (singleton_subset_iff.2 hd))

/-- The cells of an antidiagonal can be filled in any order, so a diagram with few antidiagonals has many tableaux. -/
theorem two_pow_sub_le_numTableaux {D : ℕ} (h : ∀ c, c ∈ μ → c.1 + c.2 < D) : 2 ^ (μ.card - D) ≤ μ.numTableaux := by
  induction hk : μ.card + D using Nat.strong_induction_on generalizing μ D with | _ k ih => ?_
  rcases le_or_gt μ.card D with hle | hlt
  · rw [Nat.sub_eq_zero_of_le hle]
    exact μ.numTableaux_pos
  obtain ⟨c, hc, hmax⟩ := exists_max_image μ.cells (fun c => c.1 + c.2) (card_pos.1 (Nat.zero_lt_of_lt hlt))
  have hcorner (d) (hd : d ∈ μ) (he : c.1 + c.2 ≤ d.1 + d.2) : d ∈ μ.corners :=
    mem_corners.2 ⟨hd, fun hm => by have := hmax _ hm; dsimp only at this; omega,
      fun hm => by have := hmax _ hm; dsimp only at this; omega⟩
  have hcc := hcorner c hc le_rfl
  have hcard := card_erase_add_one hcc
  have hD := h c hc
  by_cases hd : ∃ d, d ∈ μ ∧ d ≠ c ∧ c.1 + c.2 ≤ d.1 + d.2
  · obtain ⟨d, hd, hne, he⟩ := hd
    have key (e) (he : e ∈ μ.corners) : 2 ^ (μ.card - D - 1) ≤ (μ.erase e).numTableaux := by
      have := card_erase_add_one he
      exact (Nat.pow_le_pow_right two_pos (by omega)).trans (ih _ (by omega) (fun x hx => h x (μ.erase_le e hx)) rfl)
    have := numTableaux_erase_add_le (hcorner d hd he) hcc hne
    have := key c hcc
    have := key d (hcorner d hd he)
    rw [show μ.card - D = μ.card - D - 1 + 1 by omega, pow_succ]
    omega
  · refine ((Nat.pow_le_pow_right two_pos (by omega)).trans (ih _ (by omega) (μ := μ.erase c) (D := D - 1)
      (fun x hx => ?_) rfl)).trans (numTableaux_erase_le hcc)
    obtain ⟨hx, hne⟩ := (mem_erase hcc).1 hx
    have : ¬c.1 + c.2 ≤ x.1 + x.2 := fun h => hd ⟨x, hx, hne, h⟩
    omega

/-- A diagram with `m` cells outside its first row, and as many outside its first column, has `2 ^ m` tableaux or more. -/
theorem two_pow_le_numTableaux {m : ℕ} (hrow : μ.rowLen 0 + m ≤ μ.card) (hcol : μ.colLen 0 + m ≤ μ.card)
    (hm : 2 * m < μ.card) : 2 ^ m ≤ μ.numTableaux := by
  rw [← Nat.sub_sub_self (show m ≤ μ.card by omega)]
  refine two_pow_sub_le_numTableaux ?_
  rintro ⟨_ | i, j⟩ h
  · have := mem_iff_lt_rowLen.1 h; dsimp only; omega
  rcases j with _ | j
  · have := mem_iff_lt_colLen.1 h; dsimp only; omega
  have : 2 * (i + j + 2) ≤ μ.card := le_trans (by dsimp only; nlinarith [Nat.zero_le (i * j)]) (succ_mul_succ_le_card h)
  dsimp only; omega

/-- A diagram with `n` cells that is neither a row nor a column has at least `n - 1` tableaux, unless it is the square
with four cells, which has two. -/
theorem card_le_numTableaux_add (hrow : (0, 1) ∈ μ) (hcol : (1, 0) ∈ μ) :
    μ.card ≤ μ.numTableaux + if μ = rectangle 2 2 then 2 else 1 := by
  induction hn : μ.card using Nat.strong_induction_on generalizing μ with | _ n ih => ?_
  have hsquare {ν : YoungDiagram} (h : (1, 1) ∈ ν) (h4 : ν.card ≤ 4) : ν = rectangle 2 2 :=
    (eq_of_le_of_card_le (le_def.2 fun c hc => mem_of_le (by simpa [Prod.le_def, Nat.lt_succ_iff] using hc) h)
      (by simpa)).symm
  -- With the cell `(1, 1)` and two corners, there are at least as many tableaux as cells.
  have two {ν : YoungDiagram} {c d} (hν : ν.card ≤ n) (h : (1, 1) ∈ ν) (hc : c ∈ ν.corners) (hd : d ∈ ν.corners)
      (hne : c ≠ d) : ν.card ≤ ν.numTableaux := by
    have key (e) (he : e ∈ ν.corners) := ih _ (by have := card_erase_add_one he; omega) (μ := ν.erase e)
      ((mem_erase he).2 ⟨up_left_mem _ zero_le_one le_rfl h, by rintro rfl; exact (mem_corners.1 he).2.1 h⟩)
      ((mem_erase he).2 ⟨up_left_mem _ le_rfl zero_le_one h, by rintro rfl; exact (mem_corners.1 he).2.2 h⟩) rfl
    have h5 : 4 < ν.card := not_le.1 fun h4 => by
      simp only [hsquare h h4, mem_corners, mem_rectangle] at hc hd
      exact hne (Prod.ext (by omega) (by omega))
    have h₁ := key c hc
    have h₂ := key d hd
    have := card_erase_add_one hc
    have := card_erase_add_one hd
    have := numTableaux_erase_add_le hc hd hne
    by_cases e₁ : ν.erase c = rectangle 2 2
    · rw [ite_eq_right fun e₂ => hne (ν.erase_injOn hc hd (e₁.trans e₂.symm))] at h₂
      rw [ite_eq_left e₁] at h₁
      omega
    · rw [ite_eq_right e₁] at h₁
      split_ifs at h₂ <;> omega
  by_cases h11 : (1, 1) ∈ μ
  · obtain ⟨⟨a, b⟩, hc, ha : 1 ≤ a, hb : 1 ≤ b⟩ := exists_le_mem_corners h11
    have hcard := card_erase_add_one hc
    have hle := numTableaux_erase_le hc
    by_cases hd : ∃ d ∈ μ.corners, d ≠ (a, b)
    · obtain ⟨d, hd, hne⟩ := hd
      exact (hn ▸ two hn.le h11 hd hc hne).trans (Nat.le_add_right _ _)
    -- A rectangle has two corners once its only corner is removed.
    have hm := mem_of_mem_corners hc
    obtain ⟨c₁, hc₁, h₁⟩ := exists_le_mem_corners
      ((mem_erase hc).2 ⟨up_left_mem _ (Nat.sub_le a 1) le_rfl hm, by simp; omega⟩)
    obtain ⟨c₂, hc₂, h₂⟩ := exists_le_mem_corners
      ((mem_erase hc).2 ⟨up_left_mem _ le_rfl (Nat.sub_le b 1) hm, by simp; omega⟩)
    have hne : c₁ ≠ c₂ := by
      rintro rfl
      exact ((mem_erase hc).1 (up_left_mem _ h₂.1 h₁.2 (mem_of_mem_corners hc₁))).2 rfl
    by_cases hab : (1, 1) = (a, b)
    · have hμ : μ = rectangle 2 2 := hsquare h11 <| (card_le_card (ν := rectangle 2 2) <| le_def.2 fun x hx => by
        obtain ⟨e, he, hxe⟩ := exists_le_mem_corners hx
        obtain rfl : e = (1, 1) := hab ▸ not_not.1 fun h => hd ⟨e, he, h⟩
        exact mem_rectangle.2 ⟨Nat.lt_succ_of_le hxe.1, Nat.lt_succ_of_le hxe.2⟩).trans card_rectangle.le
      have h4 : μ.card = 4 := hμ ▸ card_rectangle
      have := numTableaux_erase_add_le hc₁ hc₂ hne
      have := ((μ.erase (a, b)).erase c₁).numTableaux_pos
      have := ((μ.erase (a, b)).erase c₂).numTableaux_pos
      rw [ite_eq_left hμ]
      omega
    · have := two (by omega) ((mem_erase hc).2 ⟨h11, hab⟩) hc₁ hc₂ hne
      split_ifs <;> omega
  · -- A hook has two corners, and can lose one of them and remain a hook unless it has three cells.
    obtain ⟨c, hc, h₁⟩ := exists_le_mem_corners hrow
    obtain ⟨d, hd, h₂⟩ := exists_le_mem_corners hcol
    have hne : c ≠ d := by rintro rfl; exact h11 (up_left_mem _ h₂.1 h₁.2 (mem_of_mem_corners hc))
    suffices n ≤ μ.numTableaux + 1 by split_ifs <;> omega
    rcases le_or_gt n 3 with h3 | h3
    · have := numTableaux_erase_add_le hc hd hne
      have := (μ.erase c).numTableaux_pos
      have := (μ.erase d).numTableaux_pos
      omega
    obtain ⟨x, hx, hx'⟩ := exists_mem_notMem_of_card_lt_card (s := {(0, 0), (0, 1), (1, 0)}) (t := μ.cells)
      (show 3 < μ.card by omega)
    obtain ⟨e, he, hxe⟩ := exists_le_mem_corners hx
    have hne' : (0, 1) ≠ e ∧ (1, 0) ≠ e := by
      simp only [mem_insert, mem_singleton, Prod.ext_iff, Prod.le_def, Ne] at hx' hxe ⊢
      omega
    have hcard := card_erase_add_one he
    have h := ih _ (by omega) ((mem_erase he).2 ⟨hrow, hne'.1⟩) ((mem_erase he).2 ⟨hcol, hne'.2⟩) rfl
    rw [ite_eq_right fun h => h11 (le_def.1 (μ.erase_le e) _ (by simp [h]))] at h
    obtain ⟨e', he', hee'⟩ : ∃ e' ∈ μ.corners, e ≠ e' := if h : e = c then ⟨d, hd, h ▸ hne⟩ else ⟨c, hc, h⟩
    have := numTableaux_erase_add_le he he' hee'
    have := (μ.erase e').numTableaux_pos
    omega

/-- From five cells on, a diagram that is neither a row nor a column has at least `n - 1` tableaux. -/
theorem card_sub_one_le_numTableaux (h : 5 ≤ μ.card) (hrow : μ.rowLen 0 ≠ μ.card) (hcol : μ.colLen 0 ≠ μ.card) :
    μ.card - 1 ≤ μ.numTableaux := by
  have key {ν : YoungDiagram} (h : ν.rowLen 0 ≠ ν.card) : (1, 0) ∈ ν := by
    obtain ⟨c, hc⟩ := card_pos.1 (show 0 < ν.tail.card by have := ν.card_tail_add_rowLen; omega)
    exact up_left_mem _ (Nat.succ_pos _) (Nat.zero_le _) (mem_tail.1 hc)
  have := card_le_numTableaux_add (mem_transpose.1 (key (ν := μ.transpose) (by simpa))) (key hrow)
  rw [ite_eq_right (by rintro rfl; simp at h)] at this
  omega

end YoungDiagram
