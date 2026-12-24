import RefutingSat.Spectral.Trace
import RefutingSat.Circuits.Counting
import Shared.LinearAlgebra.OperatorNormBounds
import Shared.LinearAlgebra.SingularValues

/-!
# Certifying that a random matrix has a small norm

The test computes the trace of a high even power, which bounds the norm. A random matrix passes by the trace method. A
matrix that is not symmetric is first placed in a symmetric one of twice the size.
-/

noncomputable section
namespace RefutingSat.Spectral
open Finset Matrix Complexity

variable {R A V : Type} [Fintype V] [DecidableEq V] [Fintype R] [Fintype A] [Nonempty A] {Z : R → A → Matrix V V ℝ}
  {c Δ θ δ : ℝ}

omit [DecidableEq V] in
theorem Scattered.double (h : Scattered Z c Δ) (h' : Scattered (fun ρ a => (Z ρ a)ᵀ) c Δ) :
    Scattered (fun ρ a => fromBlocks 0 (Z ρ a) (Z ρ a)ᵀ 0) c Δ where
  centered ρ := by rintro (i | i) (j | j) <;> simp [h.centered]
  column ρ a := by
    rintro (j | j)
    · simpa [Fintype.sum_sum_type] using h'.column ρ a j
    · simpa [Fintype.sum_sum_type] using h.column ρ a j
  total := by
    rintro (j | j)
    · simpa [Fintype.sum_sum_type] using h'.total j
    · simpa [Fintype.sum_sum_type] using h.total j

variable [Bits A] [Faithful A] {K N t : ℕ}

/-- The matrices have integer entries, and `K` bounds all sizes. -/
structure Tabulated (Z : R → A → Matrix V V ℝ) (c : ℝ) (K : ℕ) : Prop where
  integral (ρ : R) (a : A) (i j : V) : ∃ z : ℤ, z = Z ρ a i j
  indices : Fintype.card R ≤ K
  samples : Fintype.card A ≤ K
  short : len A ≤ K
  entries : c ≤ K

omit [Nonempty A] [Faithful A] in
theorem Tabulated.integral_trace (tab : Tabulated Z c K) (l : List R) (ω : R → A) : ∃ z : ℤ, z = (chain Z l ω).trace :=
  have product : chain Z l ω ∈ (Int.castRingHom ℝ).range.matrix :=
    list_prod_mem (List.forall_mem_map.2 fun ρ _ => tab.integral ρ (ω ρ))
  (Int.castRingHom ℝ).range.sum_mem fun i _ => product i i

/-- The trace of a power is a sum of small integers, each of which depends on `ℓ` samples. -/
theorem Scattered.easy_trace (h : Scattered Z c Δ) (tab : Tabulated Z c K) (nonneg : 0 ≤ c) (two : 2 ≤ K)
    (size : Fintype.card V ≤ K) {ℓ : ℕ} (room : K ^ (ℓ + 1) ≤ N) :
    Easy N 3 fun ω : R → A => ((∑ ρ, Z ρ (ω ρ)) ^ ℓ).trace := by
  have words {a : ℕ} (le : a ≤ K) : a ^ ℓ ≤ N :=
    ((Nat.pow_le_pow_left le ℓ).trans (Nat.pow_le_pow_right (by omega) ℓ.le_succ)).trans room
  have exact (l ω) : (⌊(chain Z l ω).trace⌋ : ℝ) = (chain Z l ω).trace := by
    obtain ⟨z, hz⟩ := tab.integral_trace l ω
    rw [← hz, Int.floor_intCast]
  refine ((Easy.sum_int (d := 0) (s := univ) (f := fun (w : Fin ℓ → R) ω => ⌊(chain Z (List.ofFn w) ω).trace⌋)
    (by simpa using words tab.indices) (fun w _ ω => ?_) fun w _ => ?_).map fun z : ℤ => (z : ℝ)).congr fun ω => ?_
  · have : |(⌊(chain Z (List.ofFn w) ω).trace⌋ : ℝ)| ≤ N := by
      rw [exact]
      refine (abs_trace_le_mass _).trans ((h.mass_chain_le nonneg _ ω).trans (le_trans ?_ (Nat.cast_le.2 room)))
      rw [List.length_ofFn, Nat.cast_pow, pow_succ]
      exact mul_le_mul (pow_le_pow_left₀ nonneg tab.entries ℓ) (Nat.cast_le.2 size) (by positivity) (by positivity)
    exact_mod_cast this
  · have read : Easy N 0 fun (ω : R → A) (i : Fin ℓ) => ω (w i) := by
      refine .proj (.pi fun _ => .apply _) (le_add_right (by simpa using words tab.samples)) (le_add_right ?_)
      rw [len_fun, Fintype.card_fin]
      exact (Nat.mul_le_mul (Nat.lt_pow_self two).le tab.short).trans room
    exact (read.map fun a => ⌊(List.ofFn fun i => Z (w i) (a i)).prod.trace⌋).congr fun ω => by
      simp only [chain, List.map_ofFn, Function.comp_def]
  · simp only [sum_pow_eq, trace_sum, Int.cast_sum, exact]

/-- **The spectral test.** It accepts with probability `1 - δ`, and certifies that the norm is `O(t √(θ Δ))`. -/
theorem exists_norm_test [Nonempty V] (h : Scattered Z c Δ) (h' : Scattered (fun ρ a => (Z ρ a)ᵀ) c Δ)
    (tab : Tabulated Z c K) (c_pos : 0 < c) (one : 1 ≤ Δ) (θ_pos : 0 < θ) (t_pos : 0 < t)
    (root : 2 * Fintype.card V ≤ δ * θ ^ t) (size : 2 * Fintype.card V ≤ K) (room : K ^ (2 * t + 1) ≤ N) :
    ∃ Test : (R → A) → Prop, Easy N 3 Test ∧ (unif _).pr (¬Test ·) ≤ δ ∧
      ∀ ω, Test ω → (∑ ρ, Z ρ (ω ρ)).opNorm ^ 2 ≤ θ * ((2 * t * c) ^ 2 * Δ) := by
  let _ := Classical.decEq R
  let Y (ρ a) : Matrix (V ⊕ V) (V ⊕ V) ℝ := fromBlocks 0 (Z ρ a) (Z ρ a)ᵀ 0
  have scattered : Scattered Y c Δ := h.double h'
  have tab' : Tabulated Y c K := by
    refine ⟨fun ρ a => ?_, tab.indices, tab.samples, tab.short, tab.entries⟩
    rintro (i | i) (j | j)
    exacts [⟨0, by simp [Y]⟩, tab.integral ρ a i j, tab.integral ρ a j i, ⟨0, by simp [Y]⟩]
  have bounds (ω : R → A) : ((∑ ρ, Z ρ (ω ρ)).opNorm ^ 2) ^ t ≤ ((∑ ρ, Y ρ (ω ρ)) ^ (2 * t)).trace := by
    have symm : (∑ ρ, Y ρ (ω ρ)).IsHermitian := by simp [IsHermitian, transpose_sum, Y, fromBlocks_transpose]
    have corner : ∑ ρ, Z ρ (ω ρ) = (∑ ρ, Y ρ (ω ρ)).submatrix .inl .inr := by ext; simp [Matrix.sum_apply, Y]
    rw [← pow_mul, corner]
    exact (pow_le_pow_left₀ (opNorm_nonneg _) (opNorm_submatrix_le _ Sum.inl_injective Sum.inr_injective) _).trans
      (symm.opNorm_pow_le_re_trace t_pos.ne')
  have typical : 0 < (2 * t * c) ^ 2 * Δ := by positivity
  have some := Fintype.card_pos (α := V)
  refine ⟨_, (scattered.easy_trace tab' c_pos.le (by omega) (by rw [Fintype.card_sum]; omega) room).map
    (· ≤ (θ * ((2 * t * c) ^ 2 * Δ)) ^ t), ?_, fun ω small => ?_⟩
  · have bound_pos := pow_pos (mul_pos θ_pos typical) t
    simp only [not_le]
    refine (Law.pr_gt_le _ (fun ω => le_trans (by positivity) (bounds ω)) bound_pos).trans
      ((div_le_iff₀ bound_pos).2 ((scattered.ex_trace_pow_le c_pos.le one t).trans ?_))
    rw [mul_pow θ, ← mul_assoc, mul_comm, Fintype.card_sum, Nat.cast_add, ← two_mul]
    exact mul_le_mul_of_nonneg_right root (pow_pos typical t).le
  · exact le_of_pow_le_pow_left₀ t_pos.ne' (by positivity) ((bounds ω).trans small)

end RefutingSat.Spectral
