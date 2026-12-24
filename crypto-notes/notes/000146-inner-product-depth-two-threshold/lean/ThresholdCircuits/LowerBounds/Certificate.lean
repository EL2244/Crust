import ThresholdCircuits.LowerBounds.Denominators
import ThresholdCircuits.LowerBounds.Vanishing
import ThresholdCircuits.LowerBounds.Parameters

/-!
# The polynomial that certifies rigidity

Let `G(M)` be the auxiliary polynomial at three copies of `M`. At the Walsh–Hadamard matrix this is its value at the
crossing, a nonzero integer. If `M` is low rank plus sparse, the three copies are the sum of two thin operators, and `G`
vanishes to high order.
-/

noncomputable section

namespace ThresholdCircuits.LowerBounds

open Finset MvPolynomial

variable {n k N : ℕ}

/-- The properties of `G`, for blocks of size `2 ^ k`. Its denominators have `g` bits for each degree of `F`. -/
structure IsCertificate (n k g N : ℕ) (G : MvPolynomial (Entry n k) ℂ) : Prop where
  homogeneous : G.IsHomogeneous (3 * N)
  integral : IsIntPoly fun z => 2 ^ (g * N) * eval z G
  at_hadamard : ∃ z : ℤ, z ≠ 0 ∧ eval (entries (hadamardBlocks n k)) G = z
  bounded : ∀ (z : Entry n k → ℂ) (c : ℝ), 0 < c → (∀ x y, (blocks z x y).opNorm ≤ c) → ‖eval z G‖ ≤ (64 * c ^ 3) ^ N
  /-- `M` differs from a matrix `L` of low rank by blocks of rank `r` on the set `Z`, and arbitrarily outside `Z`. -/
  vanishes : ∀ (M L : Blocks n k) (R r : ℕ) (Z : Bits n → Bits n → Prop), LowRank ℂ L R → R ≤ (2 : ℝ) ^ (√(n : ℝ) / 3) →
    (∀ x y, Z x y → (M x y - L x y).rank ≤ r) → fraction (fun x y => ¬Z x y) + r / 2 ^ k ≤ sparsity →
    G.VanishesToOrder (entries M) ((N + 1) / 2)

/-- Sparsity lets the wires merge. -/
theorem sum_rank_le {E : Blocks n k} {r : ℕ} {Z : Bits n → Bits n → Prop} (h : ∀ x y, Z x y → (E x y).rank ≤ r) :
    ∑ p : Bits n × Bits n, ((E p.1 p.2).rank : ℝ) ≤
      (fraction (fun x y => ¬Z x y) + r / 2 ^ k) * Fintype.card (TwoWires n k) := by
  classical
  have (p : Bits n × Bits n) : (E p.1 p.2).rank ≤ (if ¬Z p.1 p.2 then 2 ^ k else 0) + r := by
    by_cases hp : Z p.1 p.2
    · simpa [hp] using h _ _ hp
    · exact (Matrix.rank_le_card_width _).trans (by simp [hp])
  have := sum_le_sum fun p (_ : p ∈ univ) => this p
  rw [sum_add_distrib, ← sum_filter] at this
  rw [← Nat.cast_sum, fraction_eq]
  refine (Nat.cast_le.2 this).trans_eq ?_
  simp
  field_simp

/-- The auxiliary polynomial vanishes to half its degree at the sum of two thin operators. -/
theorem vanishes_at_thin_sum {F} (hF : IsAuxiliary n k N F) {A S : Operator n k} {R : ℕ} (hS : SchmidtRankAtMost S R)
    (hR : R ≤ (2 : ℝ) ^ √(n : ℝ)) (thin : (A - S).rank * 2 ^ 256 ≤ Fintype.card (TwoWires n k)) :
    (map (Int.castRingHom ℂ) F).VanishesToOrder (fun p => A p.1 p.2) ((N + 1) / 2) := by
  have degree := degreeAlong_add (hF.along_low_schmidt_rank S R hR hS) (hF.along_low_rank _ 256 (by decide) thin)
  rw [add_sub_cancel] at degree
  refine (vanishesToOrder_of_degreeAlong (m := N / 4 + 64 * N / 256) (hF.homogeneous.map _) (fun a => ?_)
    (by omega)).mono (by omega)
  simp only [eval_map]
  exact degree (.of fun i j => a (i, j))

/-! ## The auxiliary polynomial, composed with the circuit -/

/-- Three copies of a matrix whose entries are variables. -/
def genericCopies (n k : ℕ) : Matrix (TwoWires n k) (TwoWires n k) (MvPolynomial (Entry n k) ℂ) :=
  circuit ((onUpper k (fourier n)).map C) ((onLower k (fourier n)).map C)
    (.of fun i j => if (blockPart n k i).2 = (blockPart n k j).2 then X ((i.1.1, i.2), i.1.2, j.1.2) else 0)

theorem genericCopies_map_eval (z : Entry n k → ℂ) :
    (genericCopies n k).map (eval z) = threeCopies (fourier n) (blocks z) := by
  have commute (A B D : Matrix (TwoWires n k) (TwoWires n k) (MvPolynomial (Entry n k) ℂ)) :
      (circuit A B D).map (eval z) = circuit (A.map (eval z)) (B.map (eval z)) (D.map (eval z)) := by
    simp only [circuit, Matrix.map_mul]
  have constant (A : Operator n k) : (A.map C).map (eval z) = A := by ext; simp
  rw [genericCopies, commute, constant, constant, threeCopies]
  refine congrArg _ (Matrix.ext fun i j => ?_)
  rw [operator, fibrewise_apply, Matrix.map_apply, Matrix.of_apply, apply_ite (eval z), eval_X, map_zero]
  rfl

/-- The polynomial `G`, whose value at `M` is the value of `F` at three copies of `M`. -/
def composite (F : MvPolynomial (TwoWires n k × TwoWires n k) ℤ) : MvPolynomial (Entry n k) ℂ :=
  bind₁ (fun p => genericCopies n k p.1 p.2) (map (Int.castRingHom ℂ) F)

variable {F : MvPolynomial (TwoWires n k × TwoWires n k) ℤ}

theorem eval_composite (z : Entry n k → ℂ) : eval z (composite F) = valueAt F (threeCopies (fourier n) (blocks z)) := by
  rw [← genericCopies_map_eval, composite, eval_bind₁, eval_map]
  rfl

theorem eval_smul_composite (hF : F.IsHomogeneous N) (u : ℂ) (z : Entry n k → ℂ) :
    eval (u • z) (composite F) = u ^ (3 * N) * eval z (composite F) := by
  rw [eval_composite, eval_composite, show blocks (u • z) = u • blocks z from rfl, threeCopies_smul, pow_mul]
  exact hF.eval₂_smul _ (u ^ 3) fun p => threeCopies (fourier n) (blocks z) p.1 p.2

/-- At the Walsh–Hadamard matrix, `G` is the value of `F` at the crossing, a nonzero integer. -/
theorem composite_at_hadamard (hF : IsAuxiliary n k N F) (even : Even n) :
    ∃ z : ℤ, z ≠ 0 ∧ eval (entries (hadamardBlocks n k)) (composite F) = z := by
  obtain ⟨z, value⟩ : ∃ z : ℤ, valueAt F (swapMatrix n k) = z := by
    refine ⟨eval (fun p => if p.1 = ((p.2.2, p.2.1.2), p.2.1.1) then 1 else 0) F, ?_⟩
    rw [← eq_intCast (Int.castRingHom ℂ), map_eval, eval_map, valueAt]
    congr 1; funext p; simp [swapMatrix]
  refine ⟨z, fun zero => hF.at_swap (by rw [value, zero, Int.cast_zero]), ?_⟩
  rw [← value, eval_composite, ← threeCopies_hadamard even]
  rfl

/-- The Fourier transform is unitary, so `G` inherits the bound on `F`. -/
theorem composite_bounded (hF : IsAuxiliary n k N F) (even : Even n) (z : Entry n k → ℂ) (c : ℝ) (hc : 0 < c)
    (le : ∀ x y, (blocks z x y).opNorm ≤ c) : ‖eval z (composite F)‖ ≤ (64 * c ^ 3) ^ N := by
  have scaled (x y) : (blocks ((c : ℂ)⁻¹ • z) x y).opNorm ≤ 1 := by
    rw [show blocks ((c : ℂ)⁻¹ • z) x y = (c : ℂ)⁻¹ • blocks z x y from rfl, Matrix.opNorm_smul]
    simpa [abs_of_pos hc, inv_mul_le_iff₀ hc] using le x y
  have unit := hF.bounded _ (opNorm_threeCopies_le _ _ (opNorm_fourier_le even) scaled)
  rw [← smul_inv_smul₀ (Complex.ofReal_ne_zero.2 hc.ne') z, eval_smul_composite hF.homogeneous, eval_composite,
    norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm, Complex.norm_real, Real.norm_of_nonneg hc.le]
  gcongr

/-- A zero of `F` at three copies of `M` is a zero of `G` at `M`, of the same order. -/
theorem composite_vanishes {M : Blocks n k} {m : ℕ}
    (zero : (map (Int.castRingHom ℂ) F).VanishesToOrder (fun p => threeCopies (fourier n) M p.1 p.2) m) :
    (composite F).VanishesToOrder (entries M) m := by
  refine vanishesToOrder_iff.2 fun y => ?_
  rw [show restrictLine (entries M) y (composite F) = _ from comp_aeval_apply _ _ _]
  refine X_pow_dvd_aeval ?_
  rw [show threeCopies (fourier n) M = _ from (genericCopies_map_eval (entries M)).symm] at zero
  simpa [eval_restrictLine] using zero

/-- If `M - L` is sparse, then three copies of `M` and of `L` differ by an operator that is thin from left to right. -/
theorem threeCopies_sub_thin (K : Matrix (Bits n) (Bits n) ℂ) {M L : Blocks n k} {r : ℕ} {Z : Bits n → Bits n → Prop}
    (close : ∀ x y, Z x y → (M x y - L x y).rank ≤ r) (sparse : fraction (fun x y => ¬Z x y) + r / 2 ^ k ≤ sparsity) :
    (threeCopies K M - threeCopies K L).rank * 2 ^ 256 ≤ Fintype.card (TwoWires n k) := by
  have three := rank_threeCopies_sub_le K K M L
  simp only [sub_self, Matrix.rank_zero, mul_zero, zero_add] at three
  have one := (sum_rank_le (E := fun x y => M x y - L x y) close).trans
    (mul_le_mul_of_nonneg_right sparse (Nat.cast_nonneg _))
  refine (Nat.mul_le_mul_right _ three).trans ((Nat.cast_le (α := ℝ)).1 ?_)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]
  rw [sparsity] at one
  linarith

/-- **The composite is a certificate,** with denominators of `O(√n)` bits for each degree. -/
theorem isCertificate_composite (hF : IsAuxiliary n k N F) (pos : 0 < n) (even : Even n) {s : ℕ} (hs : 2 * n ≤ s ^ 2) :
    IsCertificate n k (1542 * s) N (composite F) where
  homogeneous := isHomogeneous_of_eval_smul (eval_smul_composite hF.homogeneous)
  integral := by simpa only [eval_composite] using small_denominators hF pos hs
  at_hadamard := composite_at_hadamard hF even
  bounded := composite_bounded hF even
  vanishes M L R r Z hL hR close sparse := by
    have cube : (R ^ 3 : ℕ) ≤ (2 : ℝ) ^ √(n : ℝ) := by
      rw [Nat.cast_pow, ← div_mul_cancel₀ √(n : ℝ) three_ne_zero, Real.rpow_mul zero_le_two]
      exact_mod_cast pow_le_pow_left₀ R.cast_nonneg hR 3
    exact composite_vanishes <|
      vanishes_at_thin_sum hF (schmidt_threeCopies (fourier n) L hL) cube (threeCopies_sub_thin _ close sparse)

/-- With blocks of size 1, this is the polynomial of the statement `Certificate`. -/
theorem certificate (h : PolynomialExists) : Certificate := by
  intro n large even
  filter_upwards [h n large 0 (by omega)] with N ⟨F, hF⟩
  have hG := isCertificate_composite hF (by omega) even (s := n) (by nlinarith)
  generalize composite F = G at hG
  refine ⟨rename Prod.fst G, hG.homogeneous.rename_isHomogeneous, fun m => ?_, ?_, fun M hM => ?_, fun L E hL hE => ?_⟩
  · obtain ⟨p, hp⟩ := hG.integral.comp (a := fun z : Bits n × Bits n → ℂ => z ∘ Prod.fst) fun i => .var i.1
    have : C (2 ^ (1542 * n * N)) * rename Prod.fst G = map (Int.castRingHom ℂ) p :=
      MvPolynomial.funext fun z => by rw [eval_mul, eval_C, eval_rename, eval_map, ← hp]
    have := congrArg (·.coeff m) this
    rw [coeff_C_mul, coeff_map, mul_comm] at this
    exact ⟨p.coeff m, _, eq_div_of_mul_eq (pow_ne_zero _ two_ne_zero) this⟩
  · convert hG.at_hadamard using 4
    rw [eval_rename]
    congr 2; funext ⟨p, i, j⟩
    simp [entries, hadamardBlocks, Subsingleton.elim i j]
  · rw [eval_rename]
    simpa using hG.bounded (M ∘ Prod.fst) 1 one_pos fun x y =>
      Matrix.opNorm_le_of_row_col_sums zero_le_one (by simp [blocks, hM]) (by simp [blocks, hM])
  · have zero := hG.vanishes (blocks fun p => (L + E) p.1.1 p.1.2) (fun x y => L x y • .of fun _ _ => 1) L.rank 0
      (fun x y => E x y = 0) ((lowRank_iff_rank_le.2 le_rfl).smul_const _) hL
      (fun x y h => (Matrix.rank_eq_zero_iff.2 (by ext; simp [blocks, h])).le) (by simpa [sparsity] using hE)
    have half : ⌈(N / 2 : ℝ)⌉₊ ≤ (N + 1) / 2 :=
      Nat.ceil_le.2 ((div_le_iff₀ two_pos).2 (by exact_mod_cast (by omega : N ≤ (N + 1) / 2 * 2)))
    refine vanishesToOrder_iff.2 fun y => ?_
    rw [restrictLine, aeval_rename]
    exact vanishesToOrder_iff.1 (zero.mono half) (y ∘ Prod.fst)

end ThresholdCircuits.LowerBounds
