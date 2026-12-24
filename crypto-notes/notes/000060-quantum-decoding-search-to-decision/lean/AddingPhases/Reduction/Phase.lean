import AddingPhases.Circuits.Workspace
import AddingPhases.Reduction.Vote

/-!
# From a probability to a phase, and from phases to the error vector

These are the quantum steps of Section 2.
-/

noncomputable section
namespace AddingPhases
open Complexity Cryptography Matrix Finset Shared.Quantum
open scoped Kronecker

variable {N : Type} {kind : N → OracleKind} {n r c m s d k : ℕ}

/-- **One pass**, equation (4.2). The amplitude of the clean workspace is the mean of the vote, which is the gap. -/
theorem one_pass [NeZero c] {D : Tables kind → Test n r}
    (h : Samples kind (fun o (p : Instance n (r + c) × Str n) => vote (D o) p.1 p.2) s d) :
    Encodes kind (fun o => diagonal fun p : Instance n (r + c) × Str n => (gap (D o) p.1 p.2 : ℂ))
      (2 * s + len (Instance n (r + c) × Str n) + 1) (2 * d + 1) :=
  (h.pass (.phase (fun b => (bitSign b : ℂ)) fun b => by simp)).congr fun o => by simp only [Law.cex_ofReal, mean_vote]

/-- An eighth of a turn, in the direction of the vote. -/
def eighthTurn (b : F2) : ℂ := ((√2)⁻¹ : ℝ) * (1 + bitSign b * Complex.I)

theorem eighthTurn_mul_self (b : F2) : eighthTurn b * eighthTurn b = bitSign b * Complex.I := by
  have sign : (bitSign b : ℂ) * bitSign b = 1 := by exact_mod_cast bitSign_mul_self b
  rw [eighthTurn, mul_mul_mul_comm, invSqrtTwo_mul_self]
  linear_combination Complex.I * Complex.I / 2 * sign + 1 / 2 * Complex.I_mul_I

theorem norm_eighthTurn (b : F2) : ‖eighthTurn b‖ = 1 :=
  (mul_self_inj (norm_nonneg _) zero_le_one).1 (by rw [← norm_mul, eighthTurn_mul_self]; simp)

/-- **From a probability to a phase.** Make two passes, with an eighth of a turn in place of the sign of the vote, and reflect
about the clean workspace between them. The second pass cancels the garbage of the first up to the order of the gap `G`,
and leaves the amplitude `1 + i G - G²`. -/
private theorem two_passes [NeZero c] {D : Tables kind → Test n r}
    (h : Samples kind (fun o (p : Instance n (r + c) × Str n) => vote (D o) p.1 p.2) s d) (height : s ≤ 2 ^ k) :
    Encodes kind (fun o => diagonal fun p : Instance n (r + c) × Str n => turn (gap (D o) p.1 p.2))
      (8 * s + 2 * len (Instance n (r + c) × Str n) + 7) (4 * d + 2 * k + 5) := by
  obtain ⟨W, _, V, hV, dilates⟩ := h
  let Z : Op (F2 × W) := diagonal fun z => eighthTurn z.1
  have hZ : Encodes kind (fun _ => Z) 1 1 :=
    ((Encodes.phase _ norm_eighthTurn).kronecker Applies.one.encodes).congr fun _ => (diagonal_fst _).symm
  refine (((((hV.conjTranspose.mul hZ).mul (hV.reflection height)).mul hZ).mul hV).congr fun o => ?_).mono (by omega) (by omega)
  calc (V o)ᴴ * Z * ((2 : ℂ) • (V o * (V o)ᴴ) - 1) * Z * V o
      = (2 : ℂ) • (((V o)ᴴ * Z * V o) * ((V o)ᴴ * Z * V o)) - (V o)ᴴ * (Z * Z) * V o := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc]
    _ = diagonal fun p : Instance n (r + c) × Str n =>
          2 * ((vote (D o) p.1 p.2).cex eighthTurn * (vote (D o) p.1 p.2).cex eighthTurn) -
            (vote (D o) p.1 p.2).cex fun b => eighthTurn b * eighthTurn b := by
        rw [dilates o eighthTurn, diagonal_mul_diagonal, diagonal_mul_diagonal, dilates o fun b => eighthTurn b * eighthTurn b,
          ← diagonal_smul, diagonal_sub]
        rfl
    _ = diagonal fun p : Instance n (r + c) × Str n => turn (gap (D o) p.1 p.2) := congrArg _ <| funext fun p => by
        simp only [eighthTurn_mul_self]
        unfold eighthTurn turn
        simp only [Law.cex_const_mul, Law.cex_add, Law.cex_const, Law.cex_mul_const, Law.cex_ofReal, mean_vote]
        rw [mul_mul_mul_comm, invSqrtTwo_mul_self]
        linear_combination (gap (D o) p.1 p.2 : ℂ) ^ 2 * Complex.I_mul_I

/-- **Copies in parallel.** When `x` is fanned out to `m` copies their amplitudes multiply, so that their angles add. The
depth grows only by `2 log₂ m`. -/
theorem parallel_copies [NeZero m] {f : Fin m → Tables kind → Instance n (r + c) × Str n → ℂ}
    (h : ∀ j, Encodes kind (fun o => diagonal (f j o)) s d) (height : m ≤ 2 ^ k) :
    Encodes kind (fun o => diagonal fun p => ∏ j, f j o p)
      (m * (s + 4 * len (Instance n (r + c) × Str n)) + len (Instance n (r + c) × Str n)) (2 * k + d) := by
  have copies : Encodes kind (fun o => diagonal fun p : Fin m → Instance n (r + c) × Str n => ∏ j, f j o (p j)) _ d :=
    (Encodes.pi h).congr fun o => by ext x y; simp [tensorPi_apply, diagonal_apply, prod_ite_zero, funext_iff]
  exact ((Samples.pass (Computes.fanOut (k := k) (by simpa using height)) copies).congr fun o => by simp only [Law.cex_pure]).mono
    (le_of_eq (by rw [Fintype.card_fin]; ring)) le_rfl

/-! ## Reading all parities at once -/

theorem eq_readOut {f : Str n → ℂ} {μ : Law (Str n)} (h : ∀ y ≠ 0, μ.mass y = ‖amplitude f y‖ ^ 2) : μ = readOut f := by
  have some : ∃ μ : Law (Str n), ∀ y ≠ 0, μ.mass y = ‖amplitude f y‖ ^ 2 := ⟨μ, h⟩
  have same (y) (ne : y ≠ 0) : μ.mass y - (readOut f).mass y = 0 := by
    rw [readOut, dite_eq_left some, some.choose_spec y ne, h y ne, sub_self]
  refine Law.ext_mass fun y => sub_eq_zero.1 ((eq_or_ne y 0).elim (fun zero => ?_) (same y))
  rw [zero, ← Fintype.sum_eq_single 0 same, sum_sub_distrib, Law.sum_mass, Law.sum_mass, sub_self]

variable {f : Tables kind → Instance n (r + c) → Str n → ℂ}

/-- Hadamard gates on `x`, before and after. -/
theorem encodes_amplitude (h : Encodes kind (fun o => diagonal fun p : Instance n (r + c) × Str n => f o p.1 p.2) s d) :
    Encodes kind (fun o => of fun (p : Instance n (r + c) × Str n) I => if p.1 = I then amplitude (f o I) p.2 else 0)
      (s + 3 * n) (d + 2) := by
  have layer := (Applies.one (X := Instance n (r + c))).encodes.kronecker (encodes_hadamards (kind := kind) (Fin n))
  refine ((((layer.mul h).mul layer).mul (.fresh (Str n))).congr fun o => ?_).mono (by simp; omega) (by omega)
  ext ⟨J, y⟩ I
  rw [mul_basisMap, submatrix_apply, Matrix.mul_apply, Fintype.sum_prod_type, of_apply,
    Fintype.sum_eq_single I fun J ne => by simp [one_apply_ne ne]]
  split_ifs with same
  · rw [amplitude, cex_unif, sum_div]
    refine sum_congr rfl fun x _ => ?_
    rw [div_eq_mul_inv, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← hadamards_scale_sq]
    simp [hadamards, show J = I from same]; ring
  · simp [one_apply_ne same]

/-- **Reading the result**, as Bernstein and Vazirani do. The outcome is replaced by 0 if the workspace is not clean. -/
theorem samples_readOut [NeZero n] (h : Encodes kind (fun o => diagonal fun p : Instance n (r + c) × Str n => f o p.1 p.2) s d)
    (height : s + 3 * n + len (Instance n (r + c)) ≤ 2 ^ k) :
    Samples kind (fun o I => readOut (f o I)) (3 * s + 13 * n + 4 * len (Instance n (r + c)) + 2) (d + 2 * k + 5) := by
  obtain ⟨μ, samples, mass⟩ := (encodes_amplitude h).measure_clean height
  have mask := (Computes.wire (kind := kind) (fun p : (Instance n (r + c) × Str n) × F2 => (p.2, p.1.2))
    fun q => ((0, q.2), q.1)).andThen
    ((Computes.gate fun p : F2 × F2 => if p.1 = 0 then p.2 else 0).each (k := k) (by rw [Fintype.card_fin]; omega))
  refine ((samples.map mask).congr fun o I => eq_readOut fun y ne => ?_).mono (by simp; omega) (by omega)
  have masked (b : F2) (x : Str n) : (fun i => if b = 0 then x i else 0) = y ↔ b = 0 ∧ x = y := by
    by_cases clean : b = 0
    · simp [clean]
    · simpa [clean, Pi.zero_def] using ne.symm
  rw [Law.mass_map, Law.pr_eq_sum, sum_filter]
  simp [Fintype.sum_prod_type, masked, ite_and, mass, apply_ite]

/-! ## From the votes to the decoders

Sizes are counted in units of `G`, which is the paper's ĝ. The heights of the trees are `h` within a copy and `k` over the copies. -/

section
variable [NeZero n] [NeZero c] [NeZero m] {G h : ℕ} {D : Fin m → Tables kind → Test n r}
  (votes : ∀ j, Samples kind (fun o (p : Instance n (r + c) × Str n) => vote (D j o) p.1 p.2) (2 * G) d)
  (input : 6 * (len (Instance n (r + c)) + n) ≤ G) (height : G ≤ 2 ^ h) (copies : m ≤ 2 ^ k)

theorem len_with_parity {X : Type} [Bits X] (n : ℕ) : len (X × Str n) = len X + n := by simp

include votes input height copies

/-- The first decoder: two passes in each copy, all copies in parallel on the same `x`, and one reading. -/
theorem samples_addPhases :
    Samples kind (fun o => addPhases (c := c) (D · o)) (m * (58 * G)) (4 * d + 4 * h + 4 * k + 22) := by
  have turns := parallel_copies (fun j => two_passes (k := h + 1) (votes j) (by omega)) copies
  rw [len_with_parity] at turns
  have n_pos := NeZero.pos n
  have one : G ≤ m * G := Nat.le_mul_of_pos_left G (NeZero.pos m)
  have each := Nat.mul_le_mul_left m
    (by omega : 8 * (2 * G) + 2 * (len (Instance n (r + c)) + n) + 7 + 4 * (len (Instance n (r + c)) + n) ≤ 17 * G + 7)
  have six := Nat.mul_le_mul_left m (by omega : 6 ≤ G)
  have all : m * G ≤ 2 ^ (k + h) := pow_add 2 k h ▸ Nat.mul_le_mul copies height
  rw [mul_add m (17 * G), mul_left_comm m 17] at each
  rw [mul_left_comm m]
  exact (samples_readOut (f := fun o I x => ∏ j, turn (gap (D j o) I x)) (k := k + h + 5)
    turns (by rw [pow_add 2 _ 5]; omega)).mono (by omega) (by omega)

/-- The second decoder: one pass and one reading in each copy, and the OR of the outcomes. -/
theorem samples_singlePasses :
    Samples kind (fun o => singlePasses (c := c) (D · o)) (m * (16 * G)) (2 * d + 2 * h + 2 * k + 12) := by
  have n_pos := NeZero.pos n
  have copies : Fintype.card (Fin m) ≤ 2 ^ k := by simpa using copies
  have outcomes := Samples.all (fun j => samples_readOut (f := fun o I x => gap (D j o) I x) (k := h + 3)
    (one_pass (votes j)) (by rw [len_with_parity n, pow_add]; omega)) copies
  have or := (Computes.wire (kind := kind) (fun (y : Fin m → Str n) i j => y j i) fun y j i => y i j).andThen
    (((Computes.any copies).congr (f' := anyBit) fun _ => by unfold anyBit; congr).pi (Fin n))
  refine (outcomes.map or).mono ?_ (by omega)
  rw [len_with_parity n, Fintype.card_fin, Fintype.card_fin, zero_add, show n * (2 * m) = m * (2 * n) by ring, ← mul_add]
  exact Nat.mul_le_mul_left m (by omega)

end

end AddingPhases
