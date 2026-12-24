import ThresholdCircuits.LowerBounds.Operator
import ThresholdCircuits.LowerBounds.Hadamard

/-!
# Three copies of the Walsh–Hadamard matrix make a crossing

Between two Fourier transforms on one wire, the operator of the Walsh–Hadamard matrix adds one string to the other.
Three such additions exchange the strings. This circuit, with any matrix in place of the Walsh–Hadamard matrix, is the
paper's `Φ`.
-/

noncomputable section

namespace ThresholdCircuits.LowerBounds

open Finset Matrix

variable {n k : ℕ}

/-- The shape of the circuit: three copies of `D`, each between two changes of basis. -/
def circuit {α : Type} [Mul α] (upper lower D : α) : α := lower * D * lower * (upper * D * upper) * (lower * D * lower)

/-- If a cost adds under products, the circuit costs six changes of basis and three copies of `D`. -/
theorem circuit_cost {α : Type} [Mul α] (P : α → ℕ → Prop) (mul : ∀ {x y a b}, P x a → P y b → P (x * y) (a + b))
    (upper lower D : α) (a b : ℕ) (hu : P upper a) (hl : P lower a) (hD : P D b) :
    P (circuit upper lower D) (6 * a + 3 * b) := by
  rw [show 6 * a + 3 * b = a + b + a + (a + b + a) + (a + b + a) by omega]
  exact mul (mul (mul (mul hl hD) hl) (mul (mul hu hD) hu)) (mul (mul hl hD) hl)

/-- Three copies of the operator of `M`, with the change of basis `K`. -/
def threeCopies (K : Matrix (Bits n) (Bits n) ℂ) (M : Blocks n k) : Operator n k :=
  circuit (onUpper k K) (onLower k K) (operator M)

/-- The Fourier transform, for even `n`. -/
def fourier (n : ℕ) : Matrix (Bits n) (Bits n) ℂ := .of fun x y => walshHadamard ℂ n x y / 2 ^ (n / 2)

/-- The Walsh–Hadamard matrix, with each entry written as a block. -/
def hadamardBlocks (n k : ℕ) : Blocks n k := fun x y => walshHadamard ℂ n x y • 1

/-- The matrix of the map `f`. -/
def mapMatrix {ι : Type} [DecidableEq ι] (f : ι → ι) : Matrix ι ι ℂ := .of fun i j => if i = f j then 1 else 0

theorem mapMatrix_mul {ι : Type} [Fintype ι] [DecidableEq ι] (f g : ι → ι) :
    mapMatrix f * mapMatrix g = mapMatrix (f ∘ g) := by
  ext i j; simp [mapMatrix, Matrix.mul_apply]

theorem sum_fourier_mul (even : Even n) (x x' : Bits n) :
    ∑ y, fourier n x y * fourier n x' y = if x = x' then 1 else 0 := by
  have : n / 2 + n / 2 = n := by obtain ⟨m, rfl⟩ := even; omega
  simp only [fourier, of_apply, div_mul_div_comm, ← sum_div, sum_hadamard_mul, ← pow_add, this]
  split_ifs <;> simp

/-- The Fourier transform turns multiplication by a row of the Walsh–Hadamard matrix into an addition. -/
theorem fourier_conj (even : Even n) (x : Bits n) :
    fourier n * diagonal (fun y => walshHadamard ℂ n x y) * fourier n = mapMatrix (x + ·) := by
  ext a b
  refine (sum_congr rfl fun y _ => ?_).trans (sum_fourier_mul even a (x + b))
  simp only [mul_diagonal, fourier, of_apply, hadamard_add_left, hadamard_comm y b]
  ring

theorem opNorm_fourier_le (even : Even n) : (fourier n).opNorm ≤ 1 := by
  refine opNorm_le_one_of_isometry ?_
  ext a b
  refine (sum_congr rfl fun y _ => ?_).trans (sum_fourier_mul even a b)
  simp only [conjTranspose_apply, fourier, of_apply, hadamard_comm y, ← starRingEnd_apply, map_div₀, map_pow,
    map_ofNat, map_hadamard]

/-- **Three copies of the Walsh–Hadamard matrix exchange the two strings.** -/
theorem threeCopies_hadamard (even : Even n) : threeCopies (fourier n) (hadamardBlocks n k) = swapMatrix n k := by
  have (e : TwoWires n k ≃ Bits n × (Bits n × Bits k)) (he : e = lowerPart n k ∨ e = upperPart n k) :
      fibrewise e (fun _ => fourier n) * operator (hadamardBlocks n k) * fibrewise e (fun _ => fourier n) =
        mapMatrix fun j => e.symm ((e j).2.1 + (e j).1, (e j).2) := by
    have : operator (hadamardBlocks n k) = fibrewise e fun p => diagonal fun y => walshHadamard ℂ n p.1 y := by
      ext ⟨⟨x, s⟩, y⟩ ⟨⟨x', s'⟩, y'⟩
      rcases he with rfl | rfl <;> by_cases hx : x = x' <;> by_cases hy : y = y' <;>
        simp [operator, fibrewise_apply, blockPart, lowerPart, upperPart, hadamardBlocks, Matrix.one_apply, hx, hy,
          hadamard_comm y' x']
    simp only [this, fibrewise_mul, fourier_conj even]
    ext i j
    simp only [fibrewise_apply, mapMatrix, of_apply, Equiv.eq_symm_apply]
    obtain ⟨a, p⟩ := e i
    by_cases h : p = (e j).2 <;> simp [h]
  rw [threeCopies, circuit, onLower, onUpper, this _ (.inl rfl), this _ (.inr rfl), mapMatrix_mul, mapMatrix_mul]
  refine congrArg mapMatrix (a₂ := fun j : TwoWires n k => ((j.2, j.1.2), j.1.1)) (funext fun ⟨⟨x, s⟩, y⟩ => ?_)
  have cancel (a b : Bits n) : a + b + a = b := add_sub_cancel_left a b
  simp [lowerPart, upperPart, cancel, ← add_assoc y]

variable (K K' : Matrix (Bits n) (Bits n) ℂ) (M M' : Blocks n k)

theorem opNorm_threeCopies_le (hK : K.opNorm ≤ 1) (hM : ∀ x y, (M x y).opNorm ≤ 1) : (threeCopies K M).opNorm ≤ 1 :=
  circuit_cost (fun (A : Operator n k) _ => A.opNorm ≤ 1) opNorm_mul_le_one _ _ _ 0 0
    (opNorm_fibrewise_le _ _ zero_le_one fun _ => hK) (opNorm_fibrewise_le _ _ zero_le_one fun _ => hK)
    (opNorm_fibrewise_le _ _ zero_le_one fun _ => hM _ _)

theorem threeCopies_smul (u : ℂ) : threeCopies K (u • M) = u ^ 3 • threeCopies K M := by
  have : operator (u • M) = u • operator M := by ext i j; simp [operator, fibrewise_apply]
  simp only [threeCopies, circuit, this, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  congr 1; ring

/-- Three copies of a matrix of low rank still keep the wires apart. -/
theorem schmidt_threeCopies {R : ℕ} (h : LowRank ℂ M R) : SchmidtRankAtMost (threeCopies K M) (R ^ 3) :=
  circuit_cost (fun (A : Operator n k) a => SchmidtRankAtMost A (R ^ a))
    (fun h h' => pow_add R _ _ ▸ schmidt_mul h h') _ _ _ 0 1 (schmidt_onUpper K) (schmidt_onLower K)
    ((pow_one R).symm ▸ schmidt_operator h)

/-- Changes of small rank in the nine factors make a change of small rank in the product. -/
theorem rank_threeCopies_sub_le : (threeCopies K M - threeCopies K' M').rank ≤
    6 * (2 ^ n * 2 ^ k * (K - K').rank) + 3 * ∑ p : Bits n × Bits n, (M p.1 p.2 - M' p.1 p.2).rank := by
  refine circuit_cost (fun (A : Operator n k × Operator n k) a => (A.1 - A.2).rank ≤ a) (fun {A B _ _} hA hB => ?_)
    (onUpper k K, onUpper k K') (onLower k K, onLower k K') (operator M, operator M') _ _
    ((rank_fibrewise_sub _ _ _).trans_le (by simp)) ((rank_fibrewise_sub _ _ _).trans_le (by simp))
    (rank_fibrewise_sub _ _ _).le
  rw [show (A * B).1 - (A * B).2 = (A.1 - A.2) * B.1 + A.2 * (B.1 - B.2) by simp [sub_mul, mul_sub]]
  exact (rank_add_le _ _).trans (Nat.add_le_add ((rank_mul_le_left _ _).trans hA) ((rank_mul_le_right _ _).trans hB))

end ThresholdCircuits.LowerBounds
