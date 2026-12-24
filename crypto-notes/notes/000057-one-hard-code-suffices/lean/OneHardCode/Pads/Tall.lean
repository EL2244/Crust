import OneHardCode.Pads.Basic
import OneHardCode.Pads.Kernel

/-!
# A tall matrix is a codeword times a shorter matrix

A pad on `U ⊗ I` says nothing about one copy of `U`, since the remainder may have full rank there. So we store different
parts of a tall matrix in different columns of `U`, and read them from different copies. A few random combinations of the
columns of `U` are made public. On these combinations the remainder is a codeword, and its other columns are secret
combinations of those.

This is Lemma 11.10. The paper builds a generator of tall pads and masks with it, and we hide the tall matrix directly.
-/

noncomputable section
namespace OneHardCode.Pads
open Complexity Fintype Matrix
open scoped Kronecker

section
variable {I P S V Y ι : Type} [AddCommGroup P] [AddCommGroup V] [AddCommGroup Y] [Finite Y] {ε δ : ℝ}

/-- Draw a public coin `v` after the procedure, and use a uniform part `y` of the input to publish `y + shift i v`. -/
theorem hides_with_coin [Finite V] {R : Y × I → P → Prop} (h : Hides ε R) (good : Y × I → P → V → Prop) (shift : I → V → Y)
    (likely : ∀ i p, R i p → ((unif V).pr fun v => ¬good i p v) ≤ δ) (small : δ < 1) :
    Hides (δ + ε) fun i (p : P × V × Y) => ∃ y, good (y, i) p.1 p.2.1 ∧ p.2.2 = y + shift i p.2.1 := by
  obtain ⟨ν, h⟩ := h
  choose μ near holds using h
  refine ⟨ν.prod ((unif V).prod (unif Y)), fun i => ?_⟩
  let real := (unif Y).bind fun y => (μ (y, i)).bind fun p => (unif V).map fun v => (p, v, y + shift i v)
  have hidden : real ∼[ε] ν.prod ((unif V).prod (unif Y)) := by
    refine (Near.bind (unif Y) fun y _ => (near (y, i)).process' (unif V) fun p v => (p, v, y + shift i v)).congr rfl ?_
    calc _ = ν.bind fun p => (unif V).bind fun v => law fun y => (p, v, y + shift i v) := by reorder
      _ = ν.bind fun p => (unif V).bind fun v => law fun y : Y => (p, v, y) :=
        ν.bind_congr fun p => (unif V).bind_congr fun v => law_shift (shift i v) fun y => (p, v, y)
      _ = _ := by reorder
  have rare : (real.pr fun p => ¬∃ y, good (y, i) p.1 p.2.1 ∧ p.2.2 = y + shift i p.2.1) ≤ δ := by
    simp only [real, Law.pr_bind, Law.pr_map]
    refine (unif Y).ex_le_const fun y => (μ (y, i)).ex_le_const_support fun p hp => le_trans ?_ (likely _ p (holds _ p hp))
    exact (unif V).pr_mono fun _ bad h => bad ⟨y, h, rfl⟩
  refine ⟨_, (Near.of_close ((close_cond real _).mono rare)).symm.trans hidden, fun p hp => ((Law.mem_support_cond ?_).1 hp).2⟩
  rw [Law.pr_not] at rare
  linarith

variable [Module F2 V] [Module F2 Y] [Fintype ι]

/-- All values `F p s` are codewords of one list that is affine in `p`. -/
def Spans (ι : Type) [Fintype ι] (F : P → S → V) : Prop := ∃ A : P → ι → V, Affine A ∧ ∀ p s, F p s ∈ code (A p)

theorem Spans.of_affine {f : P → V} (h : Affine f) : Spans Unit fun p (_ : Unit) => f p :=
  ⟨fun p _ => f p, .pi fun _ => h, fun p _ => self_mem_code (fun _ => f p) ()⟩

/-- One more secret, in which the function is affine. -/
theorem Spans.extend (F : P → S → Y → V) (h : ∀ y, Spans ι fun p s => F p s y) (affine : ∀ p s, Affine (F p s) := by affine) :
    Spans (Option (Fin (dim Y)) × ι) fun p (s : S × Y) => F p s.1 s.2 := by
  choose A linear mem using h
  let point (o : Option (Fin (dim Y))) : Y := o.elim 0 fun i => (coords Y).symm (Pi.single i 1)
  let list (p : P) (k : Option (Fin (dim Y)) × ι) : V := A (point k.1) p k.2
  refine ⟨list, .pi fun k => (linear (point k.1)).additive (fun B : ι → V => B k.2) fun _ _ => rfl, fun p ⟨s, y⟩ => ?_⟩
  have known (o : Option (Fin (dim Y))) : F p s (point o) ∈ code (list p) :=
    Submodule.span_mono (Set.range_comp_subset_range (o, ·) (list p)) (mem (point o) p s)
  dsimp only
  rw [Affine.expand (affine p s) y]
  exact (code (list p)).add_mem (known none) ((code (list p)).sum_mem fun i _ =>
    (code (list p)).smul_mem _ ((code (list p)).sub_mem (known (some i)) (known none)))

end

section
variable {ι m n C c Ω Ω' : Type} [Fintype ι] [Fintype m] [Fintype n] [Fintype C] [Fintype c] [Fintype Ω] [Fintype Ω']
  [DecidableEq Ω]

/-- Let `U ⊗ I + Z` be the remainder. If its columns in the copies `x` are spanned by the combinations `V` of its columns, then
these copies of `U` are determined by `Z`, by `U * V`, and by a matrix `T` with few rows. -/
theorem copies_eq_mul [DecidableEq m] [DecidableEq n] [DecidableEq C] [DecidableEq Ω'] {U : Matrix m n F2}
    {Z : Matrix (m × Ω) (n × Ω) F2} {V : Matrix n c F2} {Q : Matrix Ω' Ω F2} {x : Matrix Ω Ω' F2}
    {T : Matrix (c × Ω) (n × Ω') F2} (one : Q * x = 1)
    (spanned : (U ⊗ₖ (1 : Matrix Ω Ω F2) + Z) * (1 : Matrix n n F2) ⊗ₖ x =
      (U ⊗ₖ (1 : Matrix Ω Ω F2) + Z) * V ⊗ₖ (1 : Matrix Ω Ω F2) * T) (read : Matrix (n × Ω') C F2) :
    U ⊗ₖ (1 : Matrix Ω' Ω' F2) * read = (1 : Matrix m m F2) ⊗ₖ Q *
      fromCols (Z * (1 : Matrix n n F2) ⊗ₖ x * read) ((U * V) ⊗ₖ (1 : Matrix Ω Ω F2) + Z * V ⊗ₖ (1 : Matrix Ω Ω F2)) *
        fromRows (1 : Matrix C C F2) (T * read) := by
  have shown : (U * V) ⊗ₖ (1 : Matrix Ω Ω F2) = U ⊗ₖ (1 : Matrix Ω Ω F2) * V ⊗ₖ (1 : Matrix Ω Ω F2) := by
    rw [← mul_kronecker_mul, Matrix.mul_one]
  rw [Matrix.mul_assoc (_ ⊗ₖ Q), fromCols_mul_fromRows, shown, ← Matrix.add_mul, ← Matrix.mul_assoc _ T, ← spanned,
    Matrix.mul_one, ← Matrix.add_mul, ← Matrix.add_mul, ← add_assoc, add_add_cancel_middle, ← Matrix.mul_assoc,
    ← mul_kronecker_mul, ← mul_kronecker_mul]
  simp only [Matrix.one_mul, Matrix.mul_one, one]

/-- The parts of a tall matrix, side by side. -/
def sideBySide (Y : Matrix (m × Ω') C F2) : Matrix m (C × Ω') F2 := .of fun i j => Y (i, j.2) j.1

omit [Fintype m] in
/-- A tall matrix is recovered by reading each of its parts from another copy. -/
theorem exists_read (c C Ω' : Type) [Fintype c] [Fintype C] [Fintype Ω'] [DecidableEq Ω'] :
    ∃ read : Matrix ((c ⊕ C × Ω') × Ω') C F2, ∀ (U : Matrix m c F2) (Y : Matrix (m × Ω') C F2),
      Y = fromCols U (sideBySide Y) ⊗ₖ (1 : Matrix Ω' Ω' F2) * read := by
  classical
  refine ⟨.of fun y j => if y.1 = .inr (j, y.2) then 1 else 0, fun U Y => ?_⟩
  ext i j
  simp [Matrix.mul_apply, sum_prod_type_right, sideBySide, Matrix.one_apply, -sum_sum_type]

/-- The columns of a tall matrix lie in the span of a few columns that are multilinear in three short secrets. -/
theorem hides_tall {r : ℕ} {ε δ : ℝ}
    (h : Hides ε fun (U : Matrix m (c ⊕ C × Ω') F2) (A : ι → Matrix (m × Ω) ((c ⊕ C × Ω') × Ω) F2) =>
      ∃ ψ, (U ⊗ₖ (1 : Matrix Ω Ω F2) + codeword A ψ).rank ≤ r * card Ω)
    (pos : 0 < r) (few : card Ω ≤ r) (many : 4 * r ≤ card c) (half : 2 * card Ω' ≤ card Ω)
    (rare : card Ω * (1 / 2 ^ r) ≤ δ) (small : δ < 1) :
    ∃ (ι' : Type) (_ : Fintype ι'), card ι' = (card Ω' * card Ω + 1) * ((card Ω * card Ω' + 1) * (card ι + 1)) ∧
      Hides (((dim (ι → Matrix (m × Ω) ((c ⊕ C × Ω') × Ω) F2) * dim (Matrix c (C × Ω') F2) : ℕ) + 1) * (δ + ε))
        fun (Y : Matrix (m × Ω') C F2) (A : ι' → Matrix (m × Ω') (C ⊕ c × Ω) F2) =>
          ∃ (ψ : ι' → F2) (T : Matrix (C ⊕ c × Ω) C F2), Y = codeword A ψ * T := by
  classical
  obtain ⟨read, recovers⟩ := exists_read (m := m) c C Ω'
  -- Hide `Y` beside a few uniform columns, which cover the random combinations that are published.
  let mix (V : Matrix c (C × Ω') F2) := (fromCols (1 : Matrix c c F2) V)ᵀ ⊗ₖ (1 : Matrix Ω Ω F2)
  have published := hides_with_coin (h.comap (fun U : Matrix m c F2 × _ => fromCols U.1 (sideBySide U.2)) fun _ _ => id)
    (fun U A V => ∃ (ψ : ι → F2) (Q : Matrix Ω' Ω F2) (x : Matrix Ω Ω' F2) (T : Matrix (c × Ω) ((c ⊕ C × Ω') × Ω') F2),
      let E := fromCols U.1 (sideBySide U.2) ⊗ₖ (1 : Matrix Ω Ω F2) + codeword A ψ
      Q * x = 1 ∧ E * (1 : Matrix (c ⊕ C × Ω') (c ⊕ C × Ω') F2) ⊗ₖ x = E * mix V * T)
    (fun Y V => sideBySide Y * Vᵀ) (fun U A ⟨ψ, low⟩ => by
      obtain ⟨Q, x, one, likely⟩ := exists_spanned_half _ low pos few many half
      exact (Law.pr_mono _ fun V bad ⟨T, eq⟩ => bad ⟨ψ, Q, x, T, one, eq⟩).trans (likely.trans rare)) small
  -- The spanning columns are affine in each of `ψ`, `x` and `Q`, so they are a codeword.
  let Pub := (ι → Matrix (m × Ω) ((c ⊕ C × Ω') × Ω) F2) × (ι → Matrix (m × Ω) (c × Ω) F2) × Matrix m c F2
  let columns (p : Pub) (ψ : ι → F2) (x : Matrix Ω Ω' F2) (Q : Matrix Ω' Ω F2) := (1 : Matrix m m F2) ⊗ₖ Q *
    fromCols (codeword p.1 ψ * (1 : Matrix (c ⊕ C × Ω') (c ⊕ C × Ω') F2) ⊗ₖ x * read)
      (p.2.2 ⊗ₖ (1 : Matrix Ω Ω F2) + codeword p.2.1 ψ)
  obtain ⟨list, linear, spans⟩ := Spans.extend (fun p (s : (Unit × _) × _) Q => columns p s.1.2 s.2 Q)
    (fun Q => .extend (fun p (s : Unit × _) x => columns p s.2 x Q)
      (fun x => .extend (fun p _ ψ => columns p ψ x Q) (fun ψ => .of_affine (by simp only [columns]; affine))
        (by simp only [columns]; affine)) (by simp only [columns]; affine)) (by simp only [columns]; affine)
  have products := Ands.biaffine (fun (A : ι → Matrix (m × Ω) ((c ⊕ C × Ω') × Ω) F2) V k => A k * mix V)
    (right := by simp only [mix]; affine)
  have circuit := ((products.pre fun p : _ × _ × Matrix m c F2 => (p.1, p.2.1)).share
    (.affine fun p => (p.1.1, p.2, p.1.2.2))).post list linear
  rw [Nat.zero_add] at circuit
  refine ⟨_, inferInstance, ?_, published.map_ands id circuit ?_⟩
  · simp
  rintro Y ⟨A, V, shown⟩ ⟨U, ⟨ψ, Q, x, T, one, spanned⟩, eq⟩
  obtain ⟨ψ', word⟩ := mem_code.1 (spans (A, fun k => A k * mix V, shown) ((((), ψ), x), Q))
  refine ⟨ψ', fromRows 1 (T * read), ((recovers U Y).trans (copies_eq_mul one spanned read)).trans
    (congrArg (· * _) (Eq.trans ?_ word.symm))⟩
  dsimp only [id, columns] at eq ⊢
  rw [codeword_comp (· * mix V) (fun _ _ => Matrix.add_mul _ _ _) A, eq]
  simp only [mix, transpose_fromCols, fromCols_mul_fromRows, transpose_one, Matrix.mul_one]

end

variable {l ω s ρ κ y : ℕ} {ε : ℝ}

/-- There is a pad on `2 ^ ω` copies of a matrix, with `2 ^ s` public matrices and a remainder of rank `2 ^ ρ`. -/
abbrev OnCopies (l ω s ρ : ℕ) (ε : ℝ) : Prop := Spanned (fun U : Square l => U ⊗ₖ (1 : Square ω)) s (2 ^ ρ) ε

theorem OnCopies.smaller (h : OnCopies l ω s ρ ε) (m n : Type) [Fintype m] [Fintype n] (rows : card m ≤ 2 ^ l)
    (columns : card n ≤ 2 ^ l) :
    Spanned (fun U : Matrix m n F2 => U ⊗ₖ (1 : Square ω)) s (2 ^ ρ) ε := by
  obtain ⟨L, R, store, -, eq⟩ := exists_extension (rows.trans (card_fin _).ge) (columns.trans (card_fin _).ge)
  exact h.sandwich store (L ⊗ₖ (1 : Square ω)) (R ⊗ₖ (1 : Square ω)) fun U => by
    simp only [← mul_kronecker_mul, Matrix.mul_one, ← eq]

/-- A matrix with `2 ^ (x + d)` columns and `2 ^ e` times as many rows can be hidden as a codeword times a secret matrix
that is `2 ^ d` times shorter. -/
def Tall (x e d s : ℕ) (ε : ℝ) : Prop :=
  ∀ (m C : Type) [Fintype m] [Fintype C], card m ≤ 2 ^ (x + d + e) → card C ≤ 2 ^ (x + d) →
    ∃ (k ι : Type) (_ : Fintype k) (_ : Fintype ι), card k ≤ 2 ^ (x + e) ∧ card ι ≤ 2 ^ s ∧
      Hides ε fun (Y : Matrix m C F2) (A : ι → Matrix m k F2) => ∃ (ψ : ι → F2) (T : Matrix k C F2), Y = codeword A ψ * T

/-- **Tall matrices** (Lemma 11.10). A pad on copies hides them exactly, with no remainder. -/
theorem OnCopies.tall {x d : ℕ} (h : OnCopies (x + d + ω + 1) (ω + 1) s (ρ + (ω + 1)) (loss κ y))
    (low : ρ + 3 ≤ x + ω) (few : ω < ρ) (gain : d ≤ 2 * ω) (pos : 0 < κ) (rare : ω + 1 + κ ≤ 2 ^ ρ) :
    Tall x (2 * ω + 1) d (s + 4 * ω + 5) (loss κ (y + s + 6 * (x + d + ω + 1) + 2)) := fun m C _ _ rows columns => by
  have sum_le {a b n} (ha : a ≤ 2 ^ n) (hb : b ≤ 2 ^ n) : a + b ≤ 2 ^ (n + 1) := by omega
  have succ_le {a n} (ha : a ≤ 2 ^ n) := sum_le ha (Nat.two_pow_pos n)
  have stored := mul_le_two_pow columns (le_refl (2 ^ ω))
  have wide := sum_le (two_pow_le (show ρ + 2 ≤ x + d + ω by omega)) stored
  obtain ⟨ι, _, short, h⟩ := h.smaller (Fin (2 ^ (x + d + ω + 1))) (Fin (2 ^ (ρ + 2)) ⊕ C × Fin (2 ^ ω))
    (by simp) (by simpa using wide)
  obtain ⟨ι', _, count, h⟩ := hides_tall (r := 2 ^ ρ) (δ := loss κ 0)
    (h.imp fun _ _ h => h.imp fun _ h => h.trans_eq (by rw [card_fin, pow_add]))
    (Nat.two_pow_pos ρ) (by simpa using two_pow_le few) (by rw [card_fin, pow_add]; omega) (by simp only [card_fin]; omega)
    (by
      rw [loss, card_fin, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      simpa [← pow_add] using pow_le_pow_right₀ (one_le_two (α := ℝ)) rare)
    ((div_lt_one (by positivity)).2 (pow_lt_pow_right₀ one_lt_two pos))
  have := Classical.decEq m
  obtain ⟨L, R, one⟩ := exists_retract (m := m) (n := Fin (2 ^ (x + d + ω + 1)) × Fin (2 ^ ω))
    (by simp only [card_prod, card_fin, ← pow_add]; exact rows.trans (two_pow_le (by omega)))
  refine ⟨C ⊕ Fin (2 ^ (ρ + 2)) × Fin (2 ^ (ω + 1)), ι', inferInstance, inferInstance, ?shorter, ?list,
    (h.map (fun Y : Matrix m C F2 => R * Y) (fun A k => L * A k) fun Y A ⟨ψ, T, eq⟩ => ⟨ψ, T, ?product⟩).mono ?advantage⟩
  case shorter =>
    simp only [card_sum, card_prod, card_fin, ← pow_add]
    exact sum_le (n := x + 2 * ω) (columns.trans (two_pow_le (by omega))) (two_pow_le (by omega))
  case list =>
    simp only [count, card_fin, ← pow_add]
    exact (mul_le_two_pow (succ_le le_rfl) (mul_le_two_pow (succ_le le_rfl) (succ_le short))).trans (two_pow_le (by omega))
  case product =>
    rw [codeword_comp (L * ·) (Matrix.mul_add L) A, Matrix.mul_assoc, ← eq, ← Matrix.mul_assoc, one, Matrix.one_mul]
  case advantage =>
    rw [← Nat.cast_succ]
    refine (mul_le_mul_of_nonneg_left loss_add_le (Nat.cast_nonneg _)).trans ?_
    simp only [dim_fun, dim_matrix, card_sum, card_prod, card_fin]
    exact (mul_loss_le (succ_le (mul_le_two_pow (mul_le_two_pow short (mul_le_two_pow (mul_le_two_pow le_rfl le_rfl)
      (mul_le_two_pow wide le_rfl))) (mul_le_two_pow le_rfl stored)))).trans (loss_mono (by omega))

end OneHardCode.Pads
