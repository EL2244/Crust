import OneHardCode.Stretch.Sums
import OneHardCode.Objects.Conditions
import Shared.LinearAlgebra.Rank
import Shared.Probability.RandomLinear

/-!
# From sparse pads to exact syndromes (Lemma 16.9)

Cut a wide pad into a top and a bottom half, and publish the bottom. If the noise has low rank, its top half is `T` times its
bottom half, for a square matrix `T`. So the top half of the pad is exactly bilinear in the sparse secret and in `T`, which is
much smaller than the pad. Hiding `T` in the same way, and so on, multiplies the lengths of the lists and their numbers of errors.

This is the transpose of the paper's argument. The halves are mixed by adding a random multiple of one to the other, where the
paper uses a random invertible matrix.
-/

noncomputable section
namespace OneHardCode.Stretch
open Complexity Cryptography Fintype Matrix

variable {V W ν m H : Type} [AddCommGroup V] [Module F2 V] [Finite V] [AddCommGroup W] [Module F2 W] [Finite W] [Fintype ν]
  [Fintype m] [Fintype H] {n u N w ρ : ℕ} {ε : ℝ} {b : Budget}

/-- Any element of `V` can be hidden as a sum of at most `u` out of `n` public elements. -/
def SparseCode (V : Type) [AddCommGroup V] [Module F2 V] (n u : ℕ) (ε : ℝ) : Prop :=
  Hides ε fun (x : V) (G : Fin n → V) => SumOf G u x

/-- The chain starts from a basis, with no bound on the number of errors. -/
theorem SparseCode.basis : SparseCode V (dim V) (dim V) 0 :=
  Hides.const (Module.finBasis F2 V) fun x =>
    ⟨coords V x, hammingNorm_le_card_fintype.trans (card_fin _).le, ((Module.finBasis F2 V).sum_equivFun x).symm⟩

theorem SparseCode.weaken {n' u' : ℕ} (h : SparseCode V n u ε) (fits : dim W ≤ dim V) (pos : 0 < n) (longer : n ≤ n')
    (more : u ≤ u') : SparseCode W n' u' ε := by
  have : Nonempty (Fin n) := ⟨⟨0, pos⟩⟩
  obtain ⟨embed, injective⟩ := finrank_le_iff_exists_linearMap.1 fits
  obtain ⟨φ, inverse⟩ := embed.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 injective)
  refine renumber (ι := Fin n) (R := fun x y : W => x = y) ?_ ((card_fin n).trans_le longer)
  exact Hides.map h embed (fun G i => φ (G i))
    fun x G sum => ⟨_, (sum.map φ (map_add φ)).mono more, (LinearMap.congr_fun inverse x).symm⟩

/-! ## Wide pads -/

/-- Any two matrices can be hidden as the sum of at most `w` out of `N` public pairs, up to rank `ρ` in each of the two. -/
def PairPad (ν m : Type) [Fintype ν] [Fintype m] (N w ρ : ℕ) (ε : ℝ) : Prop :=
  Hides ε fun (U : Matrix ν m F2 × Matrix ν m F2) (Ξ : Fin N → Matrix ν m F2 × Matrix ν m F2) =>
    ∃ Z, SumOf Ξ w Z ∧ (U.1 + Z.1).rank ≤ ρ ∧ (U.2 + Z.2).rank ≤ ρ

/-- Matrices side by side. -/
def beside (A : H → Matrix ν m F2) : Matrix ν (H × m) F2 := of fun i j => A j.1 i j.2

omit [Fintype ν] in
theorem rank_beside_le {A : H → Matrix ν m F2} (h : ∀ j, (A j).rank ≤ ρ) : (beside A).rank ≤ card H * ρ := by
  classical
  choose B C factors using fun j => rank_le_iff_exists_mul.1 (h j)
  refine (rank_le_card_iff_exists_mul.2 ⟨beside B, of fun k j => if k.1 = j.1 then C j.1 k.2 j.2 else 0, ?_⟩).trans (by simp)
  ext i j
  simp only [beside, factors, Matrix.mul_apply, of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp

/-- Lay out the members of a family in two rows. -/
theorem PairPad.of_sparsePad [Nonempty H] {Q l r : ℕ} (pad : SparsePad Q l N w r ε) (members : card H + card H ≤ Q) :
    PairPad (Fin (2 ^ l)) (H × Fin (2 ^ l)) N w (card H * r) ε := by
  obtain ⟨place, onto⟩ := exists_numbering (H ⊕ H) (n := Q) (by simpa using members)
  choose member inverse using onto
  refine Hides.map pad (fun U q => of fun x y => (place q).elim (fun j => U.1 x (j, y)) fun j => U.2 x (j, y))
    (fun Ξ k => (beside fun j => Ξ k (member (.inl j)), beside fun j => Ξ k (member (.inr j)))) fun U Ξ ⟨e, weight, low⟩ => ?_
  refine ⟨_, (SumOf.of_weight Ξ weight).map
    (fun Z => (beside fun j => Z (member (.inl j)), beside fun j => Z (member (.inr j)))) fun _ _ => rfl, ?_, ?_⟩
  · exact le_of_eq_of_le (congrArg rank (by simp only [inverse]; rfl)) (rank_beside_le fun j => low (member (.inl j)))
  · exact le_of_eq_of_le (congrArg rank (by simp only [inverse]; rfl)) (rank_beside_le fun j => low (member (.inr j)))

/-! ## Removing the noise -/

/-- After a random multiple of the top half is added to the bottom half, the bottom rows span the top ones. -/
theorem pr_not_spanned {E E' : Matrix ν m F2} (top : E.rank ≤ ρ) (bottom : E'.rank ≤ ρ) :
    ((unif (Matrix ν ν F2)).pr fun R => ¬∃ T : Matrix ν ν F2, E = T * (R * E + E')) ≤ 2 ^ (ρ + ρ) / 2 ^ card ν := by
  classical
  obtain ⟨B, C, rfl⟩ := rank_le_iff_exists_mul.1 top
  obtain ⟨B', C', rfl⟩ := rank_le_iff_exists_mul.1 bottom
  refine (Law.pr_mono _ fun R bad => ?_).trans ((Law.pr_exists_le_card_mul_const (unif (Matrix ν ν F2)) (p := 1 / 2 ^ card ν)
    (E := fun (y : Str ρ × Str ρ) R => B *ᵥ y.1 ≠ 0 ∧ R *ᵥ B *ᵥ y.1 = -(B' *ᵥ y.2)) fun y => ?_).trans_eq
    (by simp [pow_add, div_eq_mul_inv]))
  · by_contra none
    refine bad (ker_mulVecLin_le_iff.1 fun x zero => not_not.1 fun ne =>
      none ⟨(C *ᵥ x, C' *ᵥ x), ?_, eq_neg_of_add_eq_zero_left ?_⟩)
    · rw [mulVec_mulVec]; exact ne
    · simp only [mulVec_mulVec, ← add_mulVec]; exact zero
  by_cases zero : B *ᵥ y.1 = 0
  · exact (Law.pr_eq_zero _ fun _ h => h.1 zero).trans_le (by positivity)
  · exact (Law.pr_mono _ fun _ h => h.2).trans_eq ((pr_eq_of_unif (law_mulVec zero) _).trans (by simp))

/-- Any matrix can be hidden as an exact bilinear function of a square matrix `T` and of a sum of few public pairs. -/
def NoiselessPad (ν m : Type) [Fintype ν] (N w : ℕ) (ε : ℝ) : Prop :=
  Hides ε fun (U : Matrix ν m F2) (P : (Fin N → Matrix ν m F2 × Matrix ν m F2) × Matrix ν m F2) =>
    ∃ (T : Matrix ν ν F2) (Z : Matrix ν m F2 × Matrix ν m F2), SumOf P.1 w Z ∧ U = Z.1 + T * (P.2 + Z.2)

/-- Hide the input `U` in the top half, and a uniform `U'` in the bottom half. Mix the halves, and publish the bottom one. -/
theorem PairPad.noiseless {D : ℕ} (pad : PairPad ν m N w ρ ε) (pos : 0 < D) (room : ρ + ρ + D ≤ card ν) :
    NoiselessPad ν m N w (1 / 2 ^ D + ε) := by
  obtain ⟨dummy, pad⟩ := pad
  choose μ near holds using pad
  refine hides_of_mostly ((unif (Matrix ν ν F2)).bind fun R => (unif (Matrix ν m F2)).bind fun U' =>
      dummy.map fun Ξ => (fun i => ((Ξ i).1, R * (Ξ i).1 + (Ξ i).2), U'))
    ((one_div_pow_lt_one_div_pow_of_lt one_lt_two pos).trans_eq (by simp)) fun U => ?_
  refine ⟨(unif (Matrix ν ν F2)).bind fun R => (unif (Matrix ν m F2)).bind fun U' =>
    (μ (U, U')).map fun Ξ => (fun i => ((Ξ i).1, R * (Ξ i).1 + (Ξ i).2), U' + R * U), Near.bind _ fun R _ => ?_, ?_⟩
  · conv_rhs => rw [← law_add_right (R * U)]
    exact Near.bind (unif (Matrix ν m F2)) fun U' _ =>
      (near (U, U')).map fun Ξ => (fun i => ((Ξ i).1, R * (Ξ i).1 + (Ξ i).2), U' + R * U)
  -- The mixing matrix can be drawn last, when the noise is fixed.
  rw [show ((unif (Matrix ν ν F2)).bind fun R => (unif (Matrix ν m F2)).bind fun U' =>
      (μ (U, U')).map fun Ξ => (fun i => ((Ξ i).1, R * (Ξ i).1 + (Ξ i).2), U' + R * U)) =
    (unif (Matrix ν m F2)).bind fun U' => (μ (U, U')).bind fun Ξ =>
      (unif (Matrix ν ν F2)).map fun R => (fun i => ((Ξ i).1, R * (Ξ i).1 + (Ξ i).2), U' + R * U) from
    (Law.bind_comm _ _ _).trans (Law.bind_congr _ fun _ => Law.bind_comm _ _ _), Law.pr_bind]
  refine Law.ex_le_const _ fun U' => (Law.pr_bind _ _ _).trans_le (Law.ex_le_const_support _ fun Ξ mem => ?_)
  obtain ⟨Z, few, top, bottom⟩ := holds _ Ξ mem
  have rare : (2 : ℝ) ^ (ρ + ρ) / 2 ^ card ν ≤ 1 / 2 ^ D := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, one_mul]
    exact pow_le_pow_right₀ one_le_two room
  rw [Law.pr_map]
  refine le_trans (Law.pr_mono _ fun R bad ⟨T, eq⟩ => bad ⟨T, (Z.1, R * Z.1 + Z.2), ?_, ?_⟩)
    ((pr_not_spanned top bottom).trans rare)
  · exact few.map (fun Z => (Z.1, R * Z.1 + Z.2)) fun _ _ => by simp [Matrix.mul_add, add_add_add_comm]
  · dsimp only at eq ⊢
    rw [show U' + R * U + (R * Z.1 + Z.2) = R * (U + Z.1) + (U' + Z.2) by rw [Matrix.mul_add]; abel, ← eq, add_comm U,
      add_add_cancel_left]

/-! ## The chain -/

/-- A code for the square matrix `T` gives a code for the wide matrices. -/
theorem NoiselessPad.sparseCode {i : ℕ} (pad : NoiselessPad ν m N w b.ε) (code : SparseCode (Matrix ν ν F2) n u (b.after i))
    (pos : 0 < N) (hν : card ν ≤ b.Y) (hm : card m ≤ b.Y) (hN : N ≤ b.Y) (hn : n ≤ b.Y) :
    SparseCode (Matrix ν m F2) (N + (n + n * N)) (w + (u + u * w)) (b.after (i + 1)) := by
  have : Nonempty (Fin N) := ⟨⟨0, pos⟩⟩
  have half := Fits.matrix hν hm
  refine renumber (ι := Fin N ⊕ Fin n ⊕ Fin n × Fin N) (R := fun x y : Matrix ν m F2 => x = y) ?_ (by simp)
  refine combine (Hides.mono pad (b.le_after i)) code (((half.pair half).list ((card_fin N).trans_le hN)).pair half)
    ((Fits.matrix hν hν).list ((card_fin n).trans_le hn))
    (fun P G => Sum.elim (fun k => (P.1 k).1) (Sum.elim (fun j => G j * P.2) fun j => G j.1 * (P.1 j.2).2)) ?_
  rintro _ P T G ⟨Z, few, rfl⟩ inner
  have top := few.map Prod.fst fun _ _ => rfl
  have bottom := few.map Prod.snd fun _ _ => rfl
  have published := inner.map (fun T => T * P.2) fun _ _ => Matrix.add_mul _ _ _
  have product := inner.map₂ bottom (fun T Z => T * Z) (fun _ _ _ => Matrix.add_mul _ _ _) fun _ _ _ => Matrix.mul_add _ _ _
  exact ⟨_, top.append (published.append product), by rw [Matrix.mul_add]⟩

/-- One link of the chain: the matrices that can be hidden grow by `γ` index bits. -/
theorem SparseCode.grow {l γ Q r D i : ℕ} (h : SparseCode (Square l) n u (b.after i)) (pad : SparsePad Q l N w r ε)
    (members : 4 ^ γ + 4 ^ γ ≤ Q) (D0 : 0 < D) (room : 4 ^ γ * r + 4 ^ γ * r + D ≤ 2 ^ l) (error : 1 / 2 ^ D + ε ≤ b.ε)
    (pos : 0 < n ∧ 0 < u ∧ 0 < N ∧ 0 < w) (hl : 4 ^ γ * 2 ^ l ≤ b.Y) (hn : n * (3 * N) ≤ b.Y) :
    SparseCode (Square (l + γ)) (n * (3 * N)) (u * (3 * w)) (b.after (i + 1)) := by
  obtain ⟨n0, u0, N0, w0⟩ := pos
  have four : 0 < 4 ^ γ := by positivity
  have : Nonempty (Fin (4 ^ γ)) := ⟨⟨0, four⟩⟩
  have count {x y : ℕ} (x0 : 0 < x) (y0 : 0 < y) : y + (x + x * y) ≤ x * (3 * y) := by
    linarith only [Nat.le_mul_of_pos_left y x0, Nat.le_mul_of_pos_right x y0]
  have length := count n0 N0
  have noiseless := (PairPad.of_sparsePad (H := Fin (4 ^ γ)) pad (by simpa using members)).noiseless D0 (by simpa using room)
  have wide := NoiselessPad.sparseCode (Hides.mono noiseless error) h N0
    ((card_fin _).trans_le ((Nat.le_mul_of_pos_left _ four).trans hl)) (by simpa using hl) (by omega) (by omega)
  refine wide.weaken (le_of_eq ?_) (by omega) length (count u0 w0)
  simp only [dim_matrix, card_prod, card_fin, show 4 ^ γ = 2 ^ γ * 2 ^ γ from mul_pow 2 2 γ]
  ring

/-- **The chain** of `I` links. Each multiplies the length by `2 ^ (κ + 2)`, and the number of errors by `2 ^ (ν + 2)`. -/
theorem SparseCode.chain {l₀ γ κ ν : ℕ} (three : 3 ≤ γ) (start : 3 * γ ≤ l₀) (error : 1 / 2 ^ 2 ^ γ + ε ≤ b.ε) (I : ℕ)
    (pads : ∀ l, l₀ ≤ l → l ≤ l₀ + I * γ → SparsePad (2 ^ (3 * γ)) l (2 ^ κ) (2 ^ ν) (2 ^ (l - 3 * γ) + 2 ^ (l - 3 * γ)) ε)
    (side : 2 ^ (l₀ + I * γ + γ) ≤ b.Y) (length : 2 ^ (l₀ + l₀ + I * (κ + 2)) ≤ b.Y) :
    SparseCode (Square (l₀ + I * γ)) (2 ^ (l₀ + l₀ + I * (κ + 2))) (2 ^ (l₀ + l₀ + I * (ν + 2))) (b.after I) := by
  induction I with
  | zero =>
    exact Hides.mono ((basis (V := Square l₀)).weaken (by simp) (by simp) (by simp [pow_add]) (by simp [pow_add]))
      (b.nonneg.trans (b.le_after 0))
  | succ I ih =>
    have link (x) : 2 ^ (l₀ + l₀ + I * (x + 2)) * (3 * 2 ^ x) ≤ 2 ^ (l₀ + l₀ + (I + 1) * (x + 2)) :=
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (show 3 ≤ 4 by omega))).trans_eq (by ring)
    have next : (I + 1) * γ = I * γ + γ := Nat.succ_mul _ _
    have four : 4 ^ γ = 2 ^ (2 * γ) := (pow_mul 2 2 γ).symm
    have sum {x y z} (hx : x < z) (hy : y < z) : 2 ^ x + 2 ^ y ≤ 2 ^ z := by
      have := Nat.pow_le_pow_right two_pos (Nat.add_one_le_of_lt hx)
      have := Nat.pow_le_pow_right two_pos (Nat.add_one_le_of_lt hy)
      omega
    refine ((ih (fun l h h' => pads l h (by omega)) ((Nat.pow_le_pow_right two_pos (by omega)).trans side)
      ((Nat.le_mul_of_pos_right _ (by positivity)).trans ((link κ).trans length))).grow (γ := γ) (pads _ (by omega) (by omega))
      (four ▸ sum (by omega) (by omega)) (Nat.two_pow_pos γ) ?_ error ⟨by positivity, by positivity, by positivity, by positivity⟩
      (le_trans ?_ side) ((link κ).trans length)).weaken (by simp [next, add_assoc]) (by positivity) (link κ) (link ν)
    · rw [four, ← Nat.two_pow_succ, ← pow_add, ← Nat.two_pow_succ]
      exact sum (by omega) (by omega)
    · rw [four, ← pow_add]
      exact Nat.pow_le_pow_right two_pos (by omega)

end OneHardCode.Stretch
