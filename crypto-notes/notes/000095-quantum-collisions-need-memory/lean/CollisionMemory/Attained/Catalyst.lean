import CollisionMemory.Attained.Statements
import CollisionMemory.Tests.Unitaries
import Shared.Quantum.Algorithms.Gram

/-!
# From witnesses to an algorithm

Suppose that each input has a witness: a vector that the query fixes if the answer is yes, and negates if it is no. An
algorithm that holds a small multiple of the witness beside its answer qubit can then turn that qubit a little with each
query, and gets the witness back unchanged. It cannot prepare this catalyst, but loses little by running without it. The
idea is due to Belovs and Yolcu. It suits us because the memory is just the space in which the witnesses live.
-/

noncomputable section
namespace CollisionMemory
open Matrix hiding gram
open Shared.Quantum Finset Function
variable {X Y L I : Type} [Fintype X] [Fintype L]

/-- Some algorithm with `T` queries, space `S` and no record tells `yes` from `no` with an error of at most `0.001`. -/
def Separable (T S : ℝ) (yes no : (X → Y) → Prop) : Prop :=
  ∃ A : Algorithm X Y Bool, A.Within ⌈T⌉₊ ⌈S⌉₊ ∧ A.KeepsNoRecord ∧
    (∀ f, yes f → 0.999 ≤ A.acceptance f) ∧ ∀ f, no f → A.acceptance f ≤ 0.001

theorem Separable.mono {T S S' : ℝ} {yes no : (X → Y) → Prop} (h : Separable T S yes no) (le : S ≤ S') :
    Separable T S' yes no :=
  let ⟨A, within, decides⟩ := h
  ⟨A, ⟨within.1, fun P hP => (within.2 P hP).trans (Nat.pow_le_pow_right two_pos (Nat.ceil_mono le))⟩, decides⟩

namespace Catalyst

/-- The answer qubit `a |false⟩ + b |true⟩`, beside `c` times the witness `w`. -/
def state (a b c : ℝ) (w : L → ℝ) : Ket (Bool ⊕ L) := fun z => (z.elim (cond · b a) (c * w ·) : ℝ)

theorem braket_state (a b c a' b' c' : ℝ) (w w' : L → ℝ) :
    braket (state a b c w) (state a' b' c' w') = (b * b' + a * a' + c * c' * ∑ l, w l * w' l : ℝ) := by
  simp [braket_def, state, Fintype.sum_sum_type, Finset.mul_sum, mul_mul_mul_comm]

theorem normSq_state (a b c : ℝ) (w : L → ℝ) : normSq (state a b c w) = b ^ 2 + a ^ 2 + c ^ 2 * ∑ l, w l * w l := by
  simp only [normSq_eq_re, braket_state, Complex.ofReal_re, sq]

variable [DecidableEq L]

/-- Leaving out the catalyst changes the state by its length. -/
theorem norm_ket_sub_state (b : Bool) (c : ℝ) (w : L → ℝ) :
    ‖ket (Sum.inl b : Bool ⊕ L) - state (cond b 0 1) (cond b 1 0) c w‖₂ = √(c ^ 2 * ∑ l, w l * w l) := by
  have : ket (Sum.inl b : Bool ⊕ L) - state (cond b 0 1) (cond b 1 0) c w = state 0 0 (-c) w := by
    funext z
    rcases z with (_ | _) | l <;> cases b <;> simp [state, ket_def]
  rw [this, norm₂_eq_sqrt, normSq_state]
  exact congrArg _ (by ring)

/-- If each query takes the inner products of the family `φ t` to those of `φ (t + 1)`, then unitaries that do not depend on
the input can do the rest. An algorithm that starts near `φ 0` then ends near `φ T`. -/
theorem exists_algorithm_along (Q : Query X Y L) (input : I → X → Y) (φ : ℕ → I → Ket L) {T S : ℕ}
    (path : ∀ t < T, gram (fun i => Q.op (input i) *ᵥ φ t i) = gram (φ (t + 1))) (first : L) (out : L → Bool)
    (space : Fintype.card L ≤ 2 ^ S) : ∃ A : Algorithm X Y Bool, A.Within T S ∧ A.KeepsNoRecord ∧ ∀ i last,
      |A.acceptance (input i) - if out last then 1 else 0| ≤ ‖ket first - φ 0 i‖₂ + ‖ket last - φ T i‖₂ := by
  have each (t : ℕ) : ∃ U : Op L, IsUnitary U ∧ (t < T → ∀ i, U *ᵥ Q.op (input i) *ᵥ φ t i = φ (t + 1) i) := by
    by_cases lt : t < T
    · exact (exists_unitary_of_gram_eq (path t lt)).imp fun U h => ⟨h.1, fun _ => h.2⟩
    · exact ⟨1, isUnitary_one, fun h => absurd h lt⟩
  choose U unitary moves using each
  obtain ⟨A, within, noRecord, prob⟩ := Q.exists_algorithm (isState_ket first) unitary out T space
  refine ⟨A, within, noRecord, fun i last => ?_⟩
  have run := isUnitary_evolve (fun t => (unitary t).mul (Q.isUnitary_op (input i))) T
  have follows (t : ℕ) (le : t ≤ T) : evolve (fun t => U t * Q.op (input i)) t *ᵥ φ 0 i = φ t i := by
    induction t with
    | zero => rw [evolve_zero, one_mulVec]
    | succ t ih => rw [evolve_succ_mulVec, ih (by omega), ← mulVec_mulVec, moves t le]
  rw [Algorithm.acceptance, prob, ← outcomeProb_ket last (out · = true), ← run.norm₂_mulVec, mulVec_sub, follows T le_rfl,
    norm₂_sub_comm (ket last)]
  exact (abs_outcomeProb_sub_le (run.isState_mulVec (isState_ket _)) (isState_ket _) _).trans (norm₂_triangle _ _ _)

/-- A query can permute the basis states that ask for each position, in a way that depends on the value there. -/
theorem exists_reflection [Nonempty X] (position : L → X) (σ : Y → L → L) (involutive : ∀ y, Involutive (σ y))
    (keeps : ∀ y l, position (σ y l) = position l) : ∃ Q : Query X Y (Bool ⊕ L), ∀ f a b c w,
      Q.op f *ᵥ state a b c w = state a b c fun l => w (σ (f (position l)) l) := by
  let τ (f : X → Y) : Bool ⊕ L → Bool ⊕ L := Sum.map id fun l => σ (f (position l)) l
  have twice (f : X → Y) : Involutive (τ f) := by
    rintro (b | l)
    · rfl
    · simp only [τ, Sum.map_inr, keeps, involutive _ _]
  obtain ⟨Q, op⟩ := exists_query (Sum.elim (fun _ : Bool => Classical.arbitrary X) position) (fun f => basisMap (τ f))
    (fun f => isIsometry_basisMap (twice f).injective)
    (fun f z z' ne => ite_eq_right fun eq => ne (by rcases z' with b | l <;> simp [eq, τ, keeps]))
    (by rintro f z (b | l) <;> rfl)
  refine ⟨Q, fun f a b c w => funext fun z => ?_⟩
  rw [op, ← twice f z, basisMap_mulVec_image (twice f).injective, twice f z]
  cases z <;> rfl

end Catalyst

open Catalyst in
/-- **Witnesses of squared length `B` give an algorithm with `O(B)` queries,** if those for yes and for no have inner
product 1. After `t` of its `K` queries, the answer qubits for yes and for no have inner product `1 - t / K`. -/
theorem separable_of_witnesses [Nonempty X] {yes no : (X → Y) → Prop} {B S : ℝ} (B_pos : 0 < B) (position : L → X)
    (σ : Y → L → L) (involutive : ∀ y, Involutive (σ y)) (keeps : ∀ y l, position (σ y l) = position l)
    (u : Subtype yes → L → ℝ) (v : Subtype no → L → ℝ)
    (fixed : ∀ f l, u f (σ (f.1 (position l)) l) = u f l) (negated : ∀ g l, v g (σ (g.1 (position l)) l) = -v g l)
    (u_short : ∀ f, ∑ l, u f l * u f l ≤ B) (v_short : ∀ g, ∑ l, v g l * v g l ≤ B)
    (overlap : ∀ f g, ∑ l, u f l * v g l = 1) (space : 2 + Fintype.card L ≤ (2 : ℝ) ^ S) :
    Separable (2 * 10 ^ 6 * B) S yes no := by
  have := Classical.decEq L
  obtain ⟨Q, query⟩ := exists_reflection position σ involutive keeps
  have many := Nat.le_ceil (2 * 10 ^ 6 * B)
  unfold Separable
  generalize ⌈2 * 10 ^ 6 * B⌉₊ = K at many ⊢
  have K_pos : (0 : ℝ) < K := by linarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ, 2 * c ^ 2 * K = 1 := ⟨√(1 / (2 * K)), by rw [Real.sq_sqrt (by positivity)]; field_simp⟩
  let x (t : ℕ) : ℝ := 1 - 2 * c ^ 2 * t
  have circle {t : ℕ} (le : t ≤ K) : √(1 - x t ^ 2) * √(1 - x t ^ 2) + x t * x t = 1 := by
    have below := mul_le_mul_of_nonneg_left (Nat.cast_le.2 le : (t : ℝ) ≤ K) (sq_nonneg c)
    have above := mul_nonneg (sq_nonneg c) (t.cast_nonneg : (0 : ℝ) ≤ t)
    rw [Real.mul_self_sqrt (sub_nonneg.2 (pow_le_one₀ (by simp only [x]; linarith) (by simp only [x]; linarith)))]
    ring
  obtain ⟨A, within, noRecord, near⟩ := exists_algorithm_along (T := K) (S := ⌈S⌉₊) Q
    (Sum.elim (Subtype.val : Subtype yes → _) (Subtype.val : Subtype no → _))
    (fun t => Sum.elim (fun f => state (x t) √(1 - x t ^ 2) c (u f)) fun g => state 1 0 c (v g))
    (fun t lt => by
      funext i j
      rcases i with f | g <;> rcases j with f' | g' <;>
        simp only [gram, Sum.elim_inl, Sum.elim_inr, query, fixed, negated, braket_state, circle lt.le,
          circle (t := t + 1) lt, mul_neg, neg_mul, neg_neg, sum_neg_distrib, mul_comm (v _ _) (u _ _), overlap] <;>
        exact congrArg _ (by simp only [x, Nat.cast_succ]; ring))
    (.inl false) (Sum.elim id fun _ => false) (by
      have := space.trans (Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.le_ceil S))
      rw [Real.rpow_natCast] at this
      rw [Fintype.card_sum, Fintype.card_bool]
      exact_mod_cast this)
  have small (b : Bool) {w : L → ℝ} (short : ∑ l, w l * w l ≤ B) :
      ‖ket (Sum.inl b : Bool ⊕ L) - state (cond b 0 1) (cond b 1 0) c w‖₂ ≤ 0.0005 := by
    rw [norm_ket_sub_state]
    exact Real.sqrt_le_iff.2 ⟨by norm_num, by
      linarith [mul_le_mul_of_nonneg_left short (sq_nonneg c), mul_le_mul_of_nonneg_left many (sq_nonneg c)]⟩
  refine ⟨A, within, noRecord, fun f hf => ?_, fun g hg => ?_⟩
  · have close : |A.acceptance f - 1| ≤ 0.0005 + 0.0005 := (near (.inl ⟨f, hf⟩) (.inl true)).trans
      (add_le_add (by simpa [x] using small false (u_short ⟨f, hf⟩)) (by simpa [x, hc] using small true (u_short ⟨f, hf⟩)))
    linarith [(abs_le.1 close).1]
  · have close : |A.acceptance g - 0| ≤ 0.0005 + 0.0005 := (near (.inr ⟨g, hg⟩) (.inl false)).trans
      (add_le_add (small false (v_short _)) (small false (v_short _)))
    linarith [(abs_le.1 close).2]

end CollisionMemory
