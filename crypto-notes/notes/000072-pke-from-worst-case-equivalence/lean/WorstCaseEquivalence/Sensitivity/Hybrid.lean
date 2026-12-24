import WorstCaseEquivalence.Sensitivity.Stripes

/-!
# Every attacker sees the stripes

A matrix of striped cells is lossy (Lemma 8.1). So the test tells it from a uniform matrix, and by a hybrid argument it
notices the stripes in a single cell (Step 1 of the proof of Proposition 8.5).
-/

noncomputable section
namespace WorstCaseEquivalence
open Complexity Scheme

variable {n : ℕ}

/-! ## Lossy matrices from striped cells -/

/-- The place of a cell: its band and its column. -/
abbrev Place (n : ℕ) : Type := Fin (n ^ 2) × Fin (m n)

/-- A row is given by its band and its position in the band. -/
def splitRow (n : ℕ) : Fin (k n) ≃ Fin (n ^ 2) × Fin (n ^ 2) :=
  (finCongr (by rw [k]; ring)).trans finProdFinEquiv.symm

/-- The matrix with the given cells. -/
def ofCells (cells : Place n → Cell n) : KeyMatrix n := .of fun i j => cells ((splitRow n i).1, j) (splitRow n i).2

/-- The cell lies in the stripes of the vector `y`: their inner product is small modulo `Q`. -/
def InStripes (y : Fin (n ^ 2) → ℤ) (c : Cell n) : Prop := ∃ r : ℤ, |r| ≤ 2 * n ^ 3 ∧ (r : ZMod (Q n)) = ∑ i, c i * y i

/-- If all cells lie in the stripes of one short vector, then each band gives a small relation, so the matrix is lossy. -/
theorem isLossy_ofCells {y : Fin (n ^ 2) → ℤ} (nonzero : y ≠ 0) (short : ∀ i, |y i| ≤ n) {cells : Place n → Cell n}
    (striped : ∀ p, InStripes y (cells p)) : IsLossy (ofCells cells) := by
  choose r small eq using striped
  refine ⟨fun band => Sum.elim (fun i => if (splitRow n i).1 = band then y (splitRow n i).2 else 0) fun j => r (band, j),
    fun band => ⟨fun j => ?_, ?_⟩, Fintype.linearIndependent_iff.2 fun c h band => ?_⟩
  · dsimp only [Sum.elim_inr]
    rw [eq, ← (splitRow n).symm.sum_comp, Fintype.sum_prod_type,
      Finset.sum_eq_single_of_mem (f := fun _ => ∑ _, _) band (Finset.mem_univ _) fun b _ ne => by simp [ne]]
    simp [ofCells]
  · rintro (i | j)
    · have : (n : ℤ) ≤ n ^ 3 := by exact_mod_cast Nat.le_self_pow (by omega) n
      have := short (splitRow n i).2
      dsimp only [Sum.elim_inl]
      split_ifs
      · omega
      · rw [abs_zero]; omega
    · exact small _
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 nonzero
    have : c band * y i = 0 := by simpa [Finset.sum_apply] using congrFun h (.inl ((splitRow n).symm (band, i)))
    exact (mul_eq_zero.1 this).resolve_right hi

/-! ## One cell at a time -/

/-- The cells are numbered. There are at most `n⁷` of them. -/
def Place.number (p : Place n) : ℕ := (finProdFinEquiv p).val

theorem Place.number_lt (p : Place n) : p.number < n ^ 7 :=
  (finProdFinEquiv p).2.trans_le ((Nat.mul_le_mul_left _ (Nat.sub_le (n ^ 5) _)).trans_eq (by ring))

theorem Place.number_inj {p q : Place n} : p.number = q.number ↔ p = q := Fin.val_inj.trans finProdFinEquiv.injective.eq_iff

variable (planted : Law (Cell n))

/-- The first `j` cells are planted, and the others are uniform. -/
def hybridCells (j : ℕ) : Law (Place n → Cell n) := Law.pi fun p : Place n => if p.number < j then planted else unif (Cell n)

/-- A matrix that has the cell `c` at a random place, planted cells before it, and uniform cells after it (Definition 8.2). -/
def matrixAround (c : Cell n) : Law (KeyMatrix n) :=
  (unif (Fin (n ^ 7 + 1))).bind fun j =>
    (hybridCells planted j).map fun cells => ofCells fun p => if p.number = j then c else cells p

private theorem ex_replace (j : ℕ) (μ : Law (Cell n)) (φ : (Place n → Cell n) → ℝ) :
    (μ.ex fun c => (hybridCells planted j).ex fun cells => φ fun p => if p.number = j then c else cells p) =
      (Law.pi fun p : Place n => if p.number = j then μ else if p.number < j then planted else unif (Cell n)).ex φ := by
  by_cases h : ∃ q : Place n, q.number = j
  · obtain ⟨q, rfl⟩ := h
    have update {β : Type} (f : Place n → β) (b : β) :
        (fun p : Place n => if p.number = q.number then b else f p) = Function.update f q b :=
      funext fun p => by simp only [Place.number_inj, Function.update_apply]
    simp only [update]
    rw [Law.pi_update, Law.ex_comm]
    rfl
  · simp only [not_exists.1 h, ite_false, Law.ex_const, hybridCells]

/-- **The hybrid argument.** One planted cell has its share of the effect of all. -/
theorem matrixAround_gap (φ : KeyMatrix n → ℝ) :
    ((unif (Cell n)).bind (matrixAround planted)).ex φ - (planted.bind (matrixAround planted)).ex φ =
      ((unif (KeyMatrix n)).ex φ - ((planted.iid (Place n)).map ofCells).ex φ) / (n ^ 7 + 1) := by
  let mean (j : ℕ) := (hybridCells planted j).ex fun cells => φ (ofCells cells)
  have first : mean 0 = (unif (KeyMatrix n)).ex φ := by
    simp only [mean, hybridCells, Nat.not_lt_zero, ite_false, ← unif_pi]
    exact ex_unif_equiv ⟨ofCells, fun A p i => A ((splitRow n).symm (p.1, i)) p.2, fun _ => by simp [ofCells],
      fun _ => by ext; simp [ofCells]⟩ φ
  have last : mean (n ^ 7 + 1) = ((planted.iid (Place n)).map ofCells).ex φ := by
    simp only [mean, hybridCells, fun p : Place n => Nat.lt_add_right 1 p.number_lt, ite_true, Law.ex_map]
  have around (μ : Law (Cell n)) (s : ℕ) (h : ∀ i j : ℕ, (if i = j then μ else if i < j then planted else unif (Cell n)) =
      if i < j + s then planted else unif (Cell n)) :
      (μ.bind (matrixAround planted)).ex φ = (∑ j ∈ Finset.range (n ^ 7 + 1), mean (j + s)) / (n ^ 7 + 1) := by
    simp only [matrixAround, Law.ex_bind, Law.ex_map]
    rw [Law.ex_comm]
    simp only [ex_replace planted _ μ fun cells => φ (ofCells cells), h]
    rw [ex_unif, ← Fin.sum_univ_eq_sum_range, Fintype.card_fin]
    push_cast
    rfl
  rw [around _ 0 (by intros; split_ifs <;> first | rfl | omega), around _ 1 (by intros; split_ifs <;> first | rfl | omega),
    ← sub_div, ← Finset.sum_sub_distrib, ← first, ← last, ← Finset.sum_range_sub']
  rfl

/-- The test tells a uniform matrix from any random lossy one. -/
theorem Separates.le_gap {T : Test n} {ε : ℝ} (hT : Separates T ε) {μ : Law (KeyMatrix n)} (h : ∀ A ∈ μ.support, IsLossy A) :
    ε - 2 / 2 ^ (2 * n) ≤ |((unif (KeyMatrix n)).bind T).pr (· = 1) - (μ.bind T).pr (· = 1)| := by
  have lossy : |(μ.ex fun A => (T A).pr (· = 1) - 1 / 2)| ≤ 1 / 2 ^ (2 * n) :=
    (Law.abs_ex_le _ _).trans (μ.ex_le_const_support fun A hA => hT.lossy A (h A hA))
  rw [Law.ex_sub, Law.ex_const, ← Law.pr_bind] at lossy
  linarith [hT.uniform.trans (abs_sub_le _ ((μ.bind T).pr (· = 1)) _),
    show (2 : ℝ) / 2 ^ (2 * n) = 2 * (1 / 2 ^ (2 * n)) by ring]

end WorstCaseEquivalence
