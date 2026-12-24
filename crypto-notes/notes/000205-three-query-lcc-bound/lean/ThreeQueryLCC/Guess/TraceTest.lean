import ThreeQueryLCC.Guess.Balance
import ThreeQueryLCC.Quadratic.Basic

/-!
# The trace of a square is a test on two copies

Encode a matrix `M = H * H'` by a state `ψ` that lists the entries of `H` and `H'`. Then `tr M² = tr (H' H H' H)` is the
value of a test on two copies of `ψ`, one for each half of the loop. The test treats the copies alike because the trace
is cyclic, and its effect on one copy is to apply `M` to each column of `H`.
-/

noncomputable section

namespace ThreeQueryLCC.Guess

open Matrix Finset

variable {X m k : Type} [Fintype m] [Fintype k]

/-- The coordinates of the state: the columns of `H`, the rows of `H'`, and one number that makes it a unit vector. -/
abbrev Slot (m k : Type) := (k × m) ⊕ (k × m) ⊕ Unit

/-- The state that encodes the matrix `H * H'`. -/
def encode (H : Matrix m k ℝ) (H' : Matrix k m ℝ) : Slot m k → ℝ
  | .inl p => H p.2 p.1 / 2
  | .inr (.inl p) => H' p.1 p.2 / 2
  | .inr (.inr _) => √(1 - (‖H‖² + ‖H'‖²) / 4)

theorem encode_unit {H : Matrix m k ℝ} {H' : Matrix k m ℝ} (h : H.frobeniusNorm ≤ 1) (h' : H'.frobeniusNorm ≤ 1) :
    encode H H' ⬝ᵥ encode H H' = 1 := by
  have h := (frob_self H).trans_le (pow_le_one₀ H.frobeniusNorm_nonneg h)
  have h' := (frob_self H').trans_le (pow_le_one₀ H'.frobeniusNorm_nonneg h')
  simp only [dotProduct, Fintype.sum_sum_type, encode, Fintype.sum_prod_type, div_mul_div_comm, ← sum_div]
  rw [Fintype.sum_unique (ι := Unit), Real.mul_self_sqrt (by linarith), frob, frob, sum_comm (s := (univ : Finset m))]
  ring

variable [DecidableEq k]

variable (k) in
/-- Apply `M` to each column of `H`, and write the results in the place of `H'`. -/
def halfLoop {α : Type} [Zero α] (M : m → m → α) : Slot m k → Slot m k → α
  | .inr (.inl p), .inl q => if p.1 = q.1 then M p.2 q.2 else 0
  | _, _ => 0

/-- Column `j` of the first matrix that is encoded in `v`. -/
def column (v : Slot m k → ℝ) (j : k) : m → ℝ := fun i => v (.inl (j, i))

theorem halfLoop_mulVec (M : Matrix m m ℝ) (v : Slot m k → ℝ) :
    of (halfLoop k M) *ᵥ v = Sum.elim (0 : k × m → ℝ) (Sum.elim (fun p => (M *ᵥ column v p.1) p.2) 0) := by
  funext p
  rcases p with p | p | p <;>
    simp [mulVec, dotProduct, halfLoop, column, Fintype.sum_sum_type, Fintype.sum_prod_type_right]

theorem halfLoop_norm (M : Matrix m m ℝ) (v : Slot m k → ℝ) :
    of (halfLoop k M) *ᵥ v ⬝ᵥ of (halfLoop k M) *ᵥ v = ∑ j, M *ᵥ column v j ⬝ᵥ M *ᵥ column v j := by
  simp [halfLoop_mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type]

/-- The case of **Lemma 7.3(b)** that is needed here: `M ⊗ Id`, padded with zeros, is again quadratic. -/
theorem isQuadratic_halfLoop {M : X → Matrix m m ℝ} {L ω : ℝ} (h : IsQuadratic M L ω) (hω : 0 ≤ ω) :
    IsQuadratic (fun x => of (halfLoop k (M x))) L ω := by
  obtain ⟨U, _, G, size, noise⟩ := h
  let G' : Realization (fun x => of (halfLoop k (M x))) U :=
    { state := G.state
      block := halfLoop k G.block
      unit := G.unit
      symm := by
        rintro (p | p | p) (q | q) <;> simp [halfLoop, IsSymm, apply_ite transpose, (G.symm _ _).eq]
      entry := by
        rintro x (p | p | p) (q | q) <;> simp [halfLoop, apply_ite (G.state x ⬝ᵥ · *ᵥ G.state x), G.entry] }
  refine ⟨U, _, G', size, fun x v => ?_⟩
  have image : G'.image x v = Sum.elim (0 : k × m → U → ℝ) (Sum.elim (fun p => G.image x (column v p.1) p.2) 0) := by
    funext p
    rcases p with p | p | p <;> simp [Realization.image, G', halfLoop, column, Fintype.sum_sum_type,
      Fintype.sum_prod_type_right, apply_ite (fun B : Matrix U U ℝ => B *ᵥ G.state x)]
  calc G'.noise x v = ∑ j, G.noise x (column v j) := by
        simp [Realization.noise, halfLoop_norm, image, Fintype.sum_sum_type, Fintype.sum_prod_type]
    _ ≤ ∑ j, ω * (column v j ⬝ᵥ column v j) := sum_le_sum fun j _ => noise x _
    _ ≤ ω * (v ⬝ᵥ v) := by
        rw [← mul_sum, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (dotProduct_self_nonneg _)) hω

/-- The matrix with the entry `σ` at each position `(f t, g t)`. -/
theorem exists_matching_matrix {T I : Type} [Fintype T] [Fintype I] (f g : T → I) (σ : ℝ) :
    ∃ τ : Matrix I I ℝ, ∀ v v', v ⬝ᵥ τ *ᵥ v' = ∑ t, σ * (v (f t) * v' (g t)) := by
  classical
  refine ⟨∑ t, single (f t) (g t) σ, fun v v' => ?_⟩
  rw [sum_mulVec, dotProduct_sum]
  exact sum_congr rfl fun t _ => by simp [single_mulVec_eq]; ring

/-- The trace test, with a sign `σ`. -/
theorem exists_trace_test (H : X → Matrix m k ℝ) (H' : X → Matrix k m ℝ) {σ : ℝ} (hσ : σ ^ 2 = 1) :
    ∃ τ, IsTest τ (fun x => encode (H x) (H' x)) fun x => of (halfLoop k ((σ / 4) • (H x * H' x))) := by
  -- The test matches the entries `H' j i`, `H' j' i'` on the left with the entries `H i' j`, `H i j'` on the right.
  let left : (k × m) × (k × m) ↪ Slot m k × Slot m k :=
    ⟨fun t => (.inr (.inl t.1), .inr (.inl t.2)), fun _ _ => by grind⟩
  let right : (k × m) × (k × m) ↪ Slot m k × Slot m k :=
    ⟨fun t => (.inl (t.1.1, t.2.2), .inl (t.2.1, t.1.2)), fun _ _ => by grind⟩
  obtain ⟨τ, hτ⟩ := exists_matching_matrix left right σ
  refine ⟨τ, fun v v' => ?_, fun v v' => ?_, fun x v v' => ?_⟩
  · have part (f : (k × m) × (k × m) ↪ Slot m k × Slot m k) (v : _ → ℝ) : ∑ t, v (f t) * v (f t) ≤ v ⬝ᵥ v :=
      (sum_map univ f fun p => v p * v p).ge.trans
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => mul_self_nonneg _)
    refine le_trans ?_ (add_le_add (part left v) (part right v'))
    rw [hτ, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun t _ => by
      nlinarith [sq_nonneg (σ * v (left t) - v' (right t)), congrArg (· * v (left t) ^ 2) hσ]
  · rw [hτ, hτ]
    exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun _ => rfl
  · rw [hτ, halfLoop_mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, sum_const_zero, zero_add, add_zero]
    refine sum_congr rfl fun p _ => ?_
    simp only [Fintype.sum_prod_type_right, mulVec, dotProduct, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul,
      mul_sum, sum_mul]
    refine sum_congr rfl fun i' _ => sum_congr rfl fun j' _ => ?_
    show σ * (v (.inr (.inl p)) * (H' x j' i' / 2) * (column v' p.1 i' * (H x p.2 j' / 2))) = _
    ring

/-- The value of the test is the trace. -/
theorem trace_test_value (H : Matrix m k ℝ) (H' : Matrix k m ℝ) (M : Matrix m m ℝ) :
    encode H H' ⬝ᵥ of (halfLoop k M) *ᵥ encode H H' = (M * (H * H')).trace / 4 := by
  rw [halfLoop_mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type, ← Matrix.mul_assoc, trace_mul_comm]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, sum_const_zero, zero_add, add_zero,
    Fintype.sum_prod_type, trace, diag_apply, Matrix.mul_apply, mulVec, dotProduct, mul_sum, sum_div, encode, column]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end ThreeQueryLCC.Guess
