import ThresholdCircuits.LowerBounds.Patchwork

/-!
# A stronger form of rigidity

There is no short search, by questions that are nearly quotients of matrices of low rank, after which the Walsh–Hadamard
matrix is nearly such a quotient. For it would be close to a patchwork, at which the certificate vanishes to high order,
and the value of the certificate would be an integer strictly between 0 and 1.
-/

noncomputable section

namespace ThresholdCircuits.LowerBounds

open Finset Matrix Filter

variable {n k g : ℕ} {α : Type} {Z : Bits n → Bits n → Prop}

/-- The certificate has no zero of order a quarter of `N` near the Walsh–Hadamard matrix. -/
theorem not_vanishes_near_hadamard {m : ℕ} {G} (hG : IsCertificate n k g (4 * m) G) (pos : m ≠ 0) {Y : Blocks n k}
    (small : ∀ x y, (Y x y).opNorm ≤ (1 / 2) ^ 48) : ¬G.VanishesToOrder (entries (hadamardBlocks n k + Y)) m := by
  intro zero
  obtain ⟨z, nonzero, value⟩ := hG.at_hadamard
  have line (u : ℂ) (hu : ‖u‖ * (1 / 2) ^ 48 ≤ 1) (x y) : (hadamardBlocks n k x y + Y x y - u • Y x y).opNorm ≤ 3 := by
    have unit : (hadamardBlocks n k x y).opNorm = 1 := by
      rcases hadamard_eq (F := ℂ) x y with h | h <;> simp [hadamardBlocks, h, opNorm_neg, opNorm_one]
    refine (opNorm_sub_le _ _).trans ?_
    rw [opNorm_smul]
    linarith [opNorm_add_le (hadamardBlocks n k x y) (Y x y), small x y,
      mul_le_mul_of_nonneg_left (small x y) (norm_nonneg u)]
  have le := norm_eval_le_of_vanishes (b := entries (hadamardBlocks n k)) (ρ := (1 / 2) ^ 48) zero (by positivity)
    (by norm_num) fun u hu => hG.bounded _ 3 three_pos fun x y =>
      le_of_eq_of_le (congrArg opNorm (by ext; simp [blocks, entries]; ring)) (line u hu x y)
  rw [value, Complex.norm_intCast, pow_mul _ 4, ← mul_pow] at le
  have one : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs nonzero
  exact (one.trans le).not_gt (pow_lt_one₀ (by positivity) (by norm_num) pos)

/-- A search of `ℓ` questions that works on the set `Z`. Before question `j`, the entry `(x, y)` has the label
`label j x y`. Each answer is within `ε` of a quotient of matrices of rank `2 ^ e`. -/
structure IsSearch (Z : Bits n → Bits n → Prop) (label : ℕ → Bits n → Bits n → α) (ℓ e : ℕ) (ε : ℝ) : Prop where
  start : ∃ root, ∀ x y, label 0 x y = root
  question : ∀ j < ℓ, IsQuestion Z (label j) (label (j + 1)) e ε

/-- What the certificate can afford: `ℓ` questions, each with a division in blocks of size `2 ^ k`, and ranks up to
`2 ^ E`. -/
structure Budget (Z : Bits n → Bits n → Prop) (k g ℓ E : ℕ) : Prop where
  pos : 0 < ℓ
  sparse : fraction (fun x y => ¬Z x y) + (ℓ + 1 : ℕ) / 2 ^ k ≤ sparsity
  low : E ≤ √(n : ℝ) / 3
  size : k + E + ℓ + 9 ≤ g

variable {ℓ e₁ e₂ E : ℕ} {label : ℕ → Bits n → Bits n → α}

private theorem Budget.norm_le (budget : Budget Z k g ℓ E) {a d : ℕ} (ha : a ≤ E) (hd : d ≤ ℓ) :
    2 ^ k * (2 ^ a + (d + 1) + 1 + 2) ≤ 2 ^ g := by
  have room : d + 5 ≤ 2 ^ (ℓ + 9) := le_trans (by omega) Nat.lt_two_pow_self.le
  refine le_trans ?_ (Nat.pow_le_pow_right two_pos (by have := budget.size; omega : k + (E + (ℓ + 9)) ≤ g))
  rw [pow_add 2 k, pow_add 2 E]
  refine Nat.mul_le_mul_left _ ?_
  linarith only [Nat.pow_le_pow_right two_pos ha, Nat.mul_le_mul_left (2 ^ E) room,
    Nat.mul_le_mul_right (d + 4) (Nat.one_le_two_pow (n := E))]

private theorem rank_step (a c d : ℕ) :
    2 ^ (a + (c + 2) * d) + (2 ^ (a + (c + 2) * d) + 2 ^ (a + (c + 2) * d)) * 2 ^ c ≤ 2 ^ (a + (c + 2) * (d + 1)) := by
  rw [mul_add_one, ← add_assoc, pow_add 2 (_ + _) (_ + 2), pow_add 2 c]
  generalize 2 ^ (a + (c + 2) * d) = R
  linarith only [Nat.mul_le_mul_left R (Nat.one_le_two_pow (n := c)), R.zero_le]

/-- **Induction on the depth.** The certificate vanishes on the patchworks that depend on the first `j` answers. The
order starts at `N / 2`, and each question lowers it by `κ = N / (4 ℓ)`. -/
theorem IsSearch.vanishes {κ a : ℕ} {G} (search : IsSearch Z label ℓ e₁ ((1 / 2) ^ (20 * g * ℓ + g + 2)))
    (hG : IsCertificate n k g (4 * (ℓ * κ)) G) (budget : Budget Z k g ℓ E)
    (cost : a + (divisionCost k e₁ + 2) * ℓ ≤ E) {j d : ℕ} (left : j + d = ℓ) (M : Blocks n k)
    (patchwork : IsPatchwork Z (label j) (2 ^ (a + (divisionCost k e₁ + 2) * d)) (d + 1) M) :
    G.VanishesToOrder (entries M) (ℓ * κ + d * κ) := by
  induction j generalizing d M with
  | zero =>
    -- With no questions, a patchwork is a matrix of low rank plus a sparse matrix.
    obtain rfl : d = ℓ := by omega
    obtain ⟨root, start⟩ := search.start
    obtain ⟨L, rank, close⟩ := patchwork
    refine (hG.vanishes M (L root) _ _ Z (rank _) ?_ (fun x y h => start x y ▸ close x y h) budget.sparse).mono
      (by omega)
    rw [Nat.cast_pow, ← Real.rpow_natCast, Nat.cast_ofNat]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two ((Nat.cast_le.2 cost).trans budget.low)
  | succ j ih =>
    have le : d + 1 ≤ ℓ := by omega
    have nine : 9 ≤ g := le_of_add_le_right budget.size
    have pos : 0 < 20 * g * ℓ := by linarith only [Nat.mul_le_mul nine budget.pos]
    have size := budget.norm_le (d := d)
      ((Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_of_succ_le le)) _).trans cost) (by omega)
    refine vanishes_after_question (κ := κ) hG (search.question j (by omega)) size pos ?_ ?_ M patchwork
    · linarith only [Nat.mul_le_mul_right (ℓ * κ) nine, Nat.mul_le_mul_right κ le, (ℓ * κ).zero_le]
    · rintro M ⟨L, rank, close⟩
      exact (ih (d := d + 1) (by omega) M ⟨L, fun v => (rank v).mono (rank_step ..), close⟩).mono (le_of_eq (by ring))

/-- **Stronger rigidity.** After a short search, the Walsh–Hadamard matrix cannot be nearly a quotient of matrices of
low rank on each leaf. -/
theorem IsSearch.not_nearRatio (search : IsSearch Z label ℓ e₁ ((1 / 2) ^ (20 * g * ℓ + g + 2)))
    (certificates : ∀ᶠ N in atTop, ∃ G, IsCertificate n k g N G) (budget : Budget Z k g ℓ E)
    (cost : divisionCost k e₂ + (divisionCost k e₁ + 2) * ℓ ≤ E) :
    ¬∀ v, IsNearRatio (fun x y => Z x y ∧ label ℓ x y = v) (fun x y => walshHadamard ℝ n x y) e₂ ((1 / 2) ^ 49) := by
  classical
  intro leaves
  have pos := budget.pos
  obtain ⟨κ, hκ, G, hG⟩ : ∃ κ, 0 < ℓ * κ ∧ ∃ G, IsCertificate n k g (4 * (ℓ * κ)) G := by
    obtain ⟨N, h⟩ := eventually_atTop.1 certificates
    exact ⟨N + 1, by positivity, h _ (by have := Nat.le_mul_of_pos_left (N + 1) pos; omega)⟩
  -- Dividing on each leaf gives a patchwork close to the Walsh–Hadamard matrix.
  choose L rank near using fun v => (leaves v).divide (by positivity) k
  choose! B one near using fun x y (hZ : Z x y) => near (label ℓ x y) x y ⟨hZ, rfl⟩
  let Y : Blocks n k := fun x y => if Z x y then L (label ℓ x y) x y + B x y - hadamardBlocks n k x y else 0
  have patchwork : IsPatchwork Z (label ℓ) (2 ^ divisionCost k e₂) 1 (hadamardBlocks n k + Y) :=
    ⟨L, rank, fun x y hZ => by simpa [Y, hZ] using one x y hZ⟩
  have small (x y) : (Y x y).opNorm ≤ (1 / 2) ^ 48 := by
    dsimp only [Y]
    split_ifs with hZ
    · rw [hadamardBlocks, ← map_hadamard Complex.ofRealHom]
      exact (near x y hZ).trans (by norm_num)
    · rw [opNorm_zero]; positivity
  exact not_vanishes_near_hadamard hG hκ.ne' small
    ((search.vanishes hG budget cost (add_zero ℓ) _ patchwork).mono (by omega))

end ThresholdCircuits.LowerBounds
