import AnyHardCode.Exponential.Cycle.Images

/-! # A 3-cycle in each batch (Lemma 13.6)

Doubling inside a row gives a transposition that fixes `s`, up to arbitrary maps on the rest of the row. Doubling across
the rows gives a second one that overlaps it, up to arbitrary maps on the earlier rows. Their commutator is a 3-cycle. -/

noncomputable section
namespace AnyHardCode.Setting
open Complexity Equiv Equiv.Perm Finset

/-- Both doublings use a swap of two names of rank `k + 1`, made even by a swap of two names of rank 0. -/
theorem ranked_swaps {W : Type} [DecidableEq W] {rank : W → ℕ} {k : ℕ} {a b p q : W}
    (h : rank a = k + 1 ∧ rank b = k + 1 ∧ rank p = 0 ∧ rank q = 0) (w : W) :
    rank ((swap a b * swap p q) w) = rank w ∧ (k + 1 < rank w → (swap a b * swap p q) w = w) := by
  simp only [mul_apply, swap_apply_def]
  grind

/-- The second swap is not seen on the names of positive rank. -/
theorem swaps_above {W : Type} [DecidableEq W] {rank : W → ℕ} {k : ℕ} {a b p q w : W} (high : k < rank w)
    (low : rank p = 0 ∧ rank q = 0) : (swap a b * swap p q) w = swap a b w :=
  congrArg (swap a b) (swap_apply_of_ne_of_ne (by grind) (by grind))

variable {c : ℕ} (S : Setting c) (b : Bool × Fin S.h) (i : Fin (2 * S.logH)) (B : Finset S.P)

/-! ## A transposition in each row -/

/-- Options of the `k`-th pair of cells in row `i` of the batch `b`. -/
abbrev PairChoice (k : Fin (2 * S.logH)) : Type :=
  S.Opt (b, .inl (i, some (k, true))) × S.Opt (b, .inl (i, some (k, false)))

/-- The parity anchors come first, then the pairs of row `i` in order, and then all other names. -/
@[efficient] def rowRank (w : S.W) : ℕ :=
  let last := 2 * S.logH + 1
  (S.role w).elim (fun a => if a = .parity true ∨ a = .parity false then 0 else last) fun C =>
    C.2.elim (fun x => x.2.elim last fun y => if C.1 = b ∧ x.1 = i then y.1.1 + 1 else last) fun _ => last

/-- The symmetries of a row swap the two options of a pair. -/
@[efficient] abbrev rowSwap (k : Fin (2 * S.logH)) (e : S.PairChoice b i k) : Perm S.W :=
  swap e.1.1 e.2.1 * swap (S.anchor (.parity true)) (S.anchor (.parity false))

/-- These two options, and the names outside the row. -/
@[efficient] abbrev pairOrOutside (k : Fin (2 * S.logH)) (e : S.PairChoice b i k) : Finset S.W :=
  insert e.1.1 (insert e.2.1 (S.above (S.rowRank b i) (2 * S.logH)))

/-- Two good options of row `i` are swapped by a symmetry that fixes `s` and all names outside the row. -/
@[efficient] abbrev swapInRow (k : Fin (2 * S.logH)) (e : S.PairChoice b i k) (s : S.P) : Line F2 :=
  S.good e.1.1 B ⋏ S.good e.2.1 B ⋏ S.claim (swap e.1.1 e.2.1) (S.pairOrOutside b i k e) (insert s B).diag

theorem rowSwap_ranked (k : Fin (2 * S.logH)) (e : S.PairChoice b i k) (w : S.W) :
    S.rowRank b i (S.rowSwap b i k e w) = S.rowRank b i w ∧ (k.1 + 1 < S.rowRank b i w → S.rowSwap b i k e w = w) :=
  ranked_swaps (by simp [rowRank]) w

/-- Condition (i) of the doubling lemma for a row. -/
@[efficient] def rowFound (k : Fin (2 * S.logH)) (e : S.PairChoice b i k) (s : S.P) :
    S.good e.1.1 B ⋏ S.good e.2.1 B ⋏ S.claim (S.rowSwap b i k e) (S.above (S.rowRank b i) k) (insert s B).diag ⊢
      S.swapInRow b i B k e s :=
  inAnd (.refl _) <| S.widen fun w hw => by
    have high : k < S.rowRank b i w := by
      simp only [mem_insert, mem_above] at hw
      rcases hw with rfl | rfl | hw
      exacts [by simp [rowRank], by simp [rowRank], k.2.trans hw]
    exact ⟨mem_above.2 high, swaps_above high (by simp [rowRank])⟩

/-- Condition (ii): conjugating by the swap of a later pair moves the fixed point, and changes nothing else we know. -/
@[efficient] def rowBack (k k' : Fin (2 * S.logH)) (before : k' < k) (e : S.PairChoice b i k) (e' : S.PairChoice b i k')
    (s t : S.P) :
    S.claim (S.rowSwap b i k e) univ (insert (s, t) B.diag) ⋏ S.swapInRow b i B k' e' t ⊢ S.swapInRow b i B k' e' s :=
  have fixes (w) (hw : w ∈ S.pairOrOutside b i k' e') : S.rowSwap b i k e w = w := by
    simp only [mem_insert, mem_above] at hw
    rcases hw with rfl | rfl | hw
    · simp [swap_apply_of_ne_of_ne, before.ne]
    · simp [swap_apply_of_ne_of_ne, before.ne]
    · exact (S.rowSwap_ranked b i k e w).2 (by omega)
  derive there & (good & swapped) =>
    have product : S.claim (swap e'.1.1 e'.2.1) (S.pairOrOutside b i k' e') (insert (s, t) B.diag) :=
      S.multiply (fun w hw => by rw [fixes w hw]; exact ⟨mem_univ _, hw, rfl⟩) (by grind) ⟮there, swapped⟯
    good & S.divide (fun w hw => ⟨hw, mem_univ _, fixes _ (swap_mem (by simp) (by simp) hw)⟩) (by grind) ⟮there, product⟯

/-- **Step 1: a transposition in each row.** -/
@[efficient] def row : S.goods B ⊢ ⋀ s, ⋁ x : Σ k, S.PairChoice b i k, S.swapInRow b i B x.1 x.2 s :=
  derive goods =>
    have swaps : ⋀ k, ⋁ e, S.permutes (S.rowSwap b i k e) B ⋏ (S.good e.1.1 B ⋏ S.good e.2.1 B) := .all fun k =>
      have first := goods.right.at (b, .inl (i, some (k, true)))
      have second := goods.right.at (b, .inl (i, some (k, false)))
      (pairCases _ _ ⟮first, second⟯).map fun _ good => S.swapPair ⟮good⟯ & good
    S.doubling B (S.rowRank b i) (S.rowSwap b i) (fun _ e _ => S.good e.1.1 B ⋏ S.good e.2.1 B) (S.swapInRow b i B)
      (S.rowSwap_ranked b i) (S.rowFound b i B) (S.rowBack b i B) ⟮swaps.map fun _ swap => .all fun _ : S.P => swap⟯

/-! ## A commutator of two transpositions -/

/-- Options of some pair in row `i`, and an option of its last cell. -/
abbrev RowChoice : Type := (Σ k, S.PairChoice b i k) × S.Opt (b, .inl (i, none))

section
variable {S b i} (e : S.RowChoice b i)

/-- The first option of the pair. -/
abbrev RowChoice.first : S.W := e.1.2.1.1

/-- The second option of the pair. -/
abbrev RowChoice.second : S.W := e.1.2.2.1

/-- The option of the last cell. -/
abbrev RowChoice.last : S.W := e.2.1

end

/-- The test anchors come first, then the rows of the batch in order, and then all other names. -/
@[efficient] def batchRank (w : S.W) : ℕ :=
  let last := 2 * S.logH + 1
  (S.role w).elim (fun a => if a = .test true ∨ a = .test false then 0 else last) fun C =>
    C.2.elim (fun x => if C.1 = b then x.1.1 + 1 else last) fun _ => last

/-- The symmetries of a batch swap the first option of a pair with the last option of its row. -/
@[efficient] abbrev batchSwap (e : S.RowChoice b i) : Perm S.W :=
  swap e.first e.last * swap (S.anchor (.test true)) (S.anchor (.test false))

/-- Three good options of row `i` have a 3-cycle that fixes `s`. -/
@[efficient] abbrev cycleInRow (e : S.RowChoice b i) (s : S.P) : Line F2 :=
  S.good e.first B ⋏ S.good e.second B ⋏ S.good e.last B ⋏ S.cycle e.first e.second e.last (insert s B)

/-- Condition (i) for a batch: the two transpositions are unknown on disjoint sets, so their commutator is known. -/
@[efficient] def batchFound (e : S.RowChoice b i) (s : S.P) :
    S.swapInRow b i B e.1.1 e.1.2 s ⋏ S.good e.last B ⋏
      S.claim (S.batchSwap b i e) (S.above (S.batchRank b) i) (insert s B).diag ⊢ S.cycleInRow b i B e s :=
  have cover (w : S.W) : w ∈ S.pairOrOutside b i e.1.1 e.1.2 ∨ w ∈ S.above (S.batchRank b) i := by
    suffices 2 * S.logH < S.rowRank b i w ∨ i.1 < S.batchRank b w by simp only [mem_insert, mem_above]; tauto
    unfold rowRank batchRank
    rcases S.role w with a | ⟨b', ⟨i', _ | y⟩ | _⟩ <;>
      simp only [Sum.elim_inl, Sum.elim_inr, Option.elim_none, Option.elim_some] <;> grind
  derive pair & first & last & second =>
    have second : S.claim (swap e.first e.last) (S.above (S.batchRank b) i) (insert s B).diag :=
      S.widen (fun _ hw => ⟨hw, swaps_above (mem_above.1 hw) (by simp [batchRank])⟩) ⟮second⟯
    pair & last & S.commutator (by simp) (by simp [rowRank, batchRank]) cover ⟮second, first⟯

/-- Condition (ii): the swap of a later row does not move the three options. -/
@[efficient] def batchBack (i' : Fin (2 * S.logH)) (before : i' < i) (e : S.RowChoice b i) (e' : S.RowChoice b i') (s t : S.P) :
    S.claim (S.batchSwap b i e) univ (insert (s, t) B.diag) ⋏ S.cycleInRow b i' B e' t ⊢ S.cycleInRow b i' B e' s :=
  derive there & (good & cycle) =>
    good & S.pullBack (by simp [swap_apply_of_ne_of_ne, before.ne]) ⟮there, cycle⟯

/-- **Step 2: a 3-cycle in each batch.** -/
@[efficient] def batch : S.goods B ⊢ ⋀ s, ⋁ x : Σ i, S.RowChoice b i, S.cycleInRow b x.1 B x.2 s :=
  derive goods =>
    have tests := S.swapPair ⟮S.goodAnchor (.test true) ⟮goods.left⟯, S.goodAnchor (.test false) ⟮goods.left⟯⟯
    have swaps : ⋀ i, ⋀ s, ⋁ e, S.permutes (S.batchSwap b i e) B ⋏ (S.swapInRow b i B e.1.1 e.1.2 s ⋏ S.good e.last B) :=
      .all fun i =>
        have last := goods.right.at (b, .inl (i, none))
        (S.row b i B ⟮goods⟯).map fun _ pair => (pairCases _ _ ⟮pair, last⟯).map fun _ => assume pair & last =>
          S.times (swaps_mul_swaps (by simp)) ⟮tests, S.swapPair ⟮pair.left.left, last⟯⟯ & (pair & last)
    S.doubling B (S.batchRank b) (S.batchSwap b) _ (fun i => S.cycleInRow b i B) (fun _ _ => ranked_swaps (by simp [batchRank]))
      (fun i => S.batchFound b i B) (fun i => S.batchBack b i B) ⟮swaps⟯

end AnyHardCode.Setting
