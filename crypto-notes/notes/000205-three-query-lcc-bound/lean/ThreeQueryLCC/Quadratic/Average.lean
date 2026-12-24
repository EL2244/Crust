import ThreeQueryLCC.Quadratic.Product

/-!
# More copies, less noise (Lemma 7.3(a))

If two operators act on separate states, then their noises are orthogonal, so the squared lengths add. The sum of `l`
copies of one operator therefore has `l` times the noise, and their average has `1 / l` of it.
-/

noncomputable section

namespace ThreeQueryLCC

open Matrix Finset
open scoped Kronecker

variable {X m m' : Type} {M M' : X → Matrix m m' ℝ}

namespace Realization

variable {U U' : Type} [Fintype U] [Fintype U'] [DecidableEq U] [DecidableEq U']
  (G : Realization M U) (G' : Realization M' U')

/-- The sum of two operators, each acting on its own state. -/
def add : Realization (fun x => M x + M' x) (U × U') where
  state x := tensor (G.state x) (G'.state x)
  block i j := G.block i j ⊗ₖ (1 : Matrix U' U' ℝ) + (1 : Matrix U U ℝ) ⊗ₖ G'.block i j
  unit x := by rw [tensor_dotProduct, G.unit, G'.unit, mul_one]
  symm i j := (isSymm_kronecker (G.symm i j) isSymm_one).add (isSymm_kronecker isSymm_one (G'.symm i j))
  entry x i j := by
    simp only [add_mulVec, dotProduct_add, kronecker_mulVec_tensor, tensor_dotProduct, one_mulVec, G.entry, G'.entry,
      G.unit, G'.unit, mul_one, one_mul, Matrix.add_apply]

theorem slice_add (x : X) (k : U × U') :
    (G.add G').slice x k = G'.state x k.2 • G.slice x k.1 + G.state x k.1 • G'.slice x k.2 := by
  ext i j
  simp only [slice, add, of_apply, add_mulVec, kronecker_mulVec_tensor, one_mulVec]
  simp only [Pi.add_apply, tensor, Matrix.add_apply, Matrix.smul_apply, of_apply, smul_eq_mul]
  ring

theorem noise_add [Fintype m] [Fintype m'] (x : X) (v : m' → ℝ) :
    (G.add G').noise x v = G.noise x v + G'.noise x v := by
  have cross : ∑ k, ∑ k', (G'.state x k' • G.slice x k *ᵥ v) ⬝ᵥ (G.state x k • G'.slice x k' *ᵥ v) =
      M x *ᵥ v ⬝ᵥ M' x *ᵥ v := by
    rw [← G.sum_state_smul_slice x, ← G'.sum_state_smul_slice x, sum_mulVec, sum_dotProduct]
    simp only [sum_mulVec, dotProduct_sum, smul_mulVec, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have total := (G.add G').sum_sq_slice x v
  simp only [Fintype.sum_prod_type, slice_add, add_mulVec, smul_mulVec, l2Norm_add_sq_real, l2Norm_real_smul, mul_pow,
    sq_abs, sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, cross, sum_state_sq, sum_sq_slice] at total
  linarith

end Realization

variable [Fintype m] [Fintype m'] {L L' ω ω' : ℝ}

theorem IsQuadratic.add (h : IsQuadratic M L ω) (h' : IsQuadratic M' L' ω') :
    IsQuadratic (fun x => M x + M' x) (L + L') (ω + ω') := by
  classical
  obtain ⟨U, _, G, size, small⟩ := h
  obtain ⟨U', _, G', size', small'⟩ := h'
  refine ⟨_, _, G.add G', log_card_prod_le size size', fun x v => ?_⟩
  linarith [G.noise_add G' x v, small x v, small' x v]

/-- **Lemma 7.3(a).** Averaging over `l` copies of the state divides the noise by `l`. -/
theorem IsQuadratic.average (h : IsQuadratic M L ω) {l : ℕ} (hl : 1 ≤ l) : IsQuadratic M (l * L) (ω / l) := by
  have copies (l : ℕ) : IsQuadratic (fun x => (l : ℝ) • M x) (l * L) (l * ω) := by
    induction l with
    | zero => simpa using isQuadratic_const (X := X) (0 : Matrix m m' ℝ)
    | succ l ih => simpa only [Nat.cast_succ, add_smul, one_smul, add_mul, one_mul] using ih.add h
  have : (l : ℝ) ≠ 0 := by positivity
  have mean := (copies l).smul (l : ℝ)⁻¹
  simp only [smul_smul, inv_mul_cancel₀ this, one_smul] at mean
  exact mean.mono le_rfl (le_of_eq (by field_simp))

/-- The same for a real number `t` of copies, rounded up. -/
theorem IsQuadratic.average_real (h : IsQuadratic M L ω) (hω : 0 ≤ ω) {t : ℝ} (ht : 1 ≤ t) :
    IsQuadratic M (2 * t * L) (ω / t) := by
  have lower := Nat.le_ceil t
  have upper := Nat.ceil_lt_add_one (zero_le_one.trans ht)
  exact (h.average (l := ⌈t⌉₊) (by exact_mod_cast ht.trans lower)).mono
    (mul_le_mul_of_nonneg_right (by linarith) h.nonneg) (div_le_div_of_nonneg_left hω (by linarith) lower)

end ThreeQueryLCC
