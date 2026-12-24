import ShannonKEM.Quantum.Watching.Strengths
/-!
# Running a watched circuit backwards

Without a detection, a watched circuit applies a linear map. Its adjoint is the same circuit run
backwards, and watched in the same way. Changing the strength one query at a time then changes an
amplitude `⟨φ| circuit |ψ⟩` by at most the detections from `ψ` forwards and from `φ` backwards.
-/
noncomputable section
namespace ShannonKEM.KEM.Watching
open Classical Shared.Quantum
variable {I : QuantumInterface} {W Q : Type}

def inverseGate (g : Gate Q) : Gate Q :=
  { g with
    matrix := g.matrix.conjTranspose
    unitary := by
      have := g.unitary
      simp only [IsUnitary, IsIsometry, Matrix.conjTranspose_conjTranspose] at this ⊢
      exact mul_eq_one_comm.1 this }

theorem inverseGate_inverseGate (g : Gate Q) : inverseGate (inverseGate g) = g := by
  cases g; simp [inverseGate]

theorem inverseGate_apply (g : Gate Q) (ψ : Ket (Bits Q)) : (inverseGate g).apply (g.apply ψ) = ψ := by
  funext z
  have read (x : Bits (Fin g.arity)) : Function.extend g.qubits x z ∘ g.qubits = x :=
    funext fun a => g.qubits.injective.extend_apply _ _ a
  have unit (y) : ∑ x, g.matrix.conjTranspose (z ∘ g.qubits) x * g.matrix x y =
      if z ∘ g.qubits = y then 1 else 0 := by
    rw [← Matrix.mul_apply, show g.matrix.conjTranspose * g.matrix = 1 from g.unitary,
      Matrix.one_apply]
  show ∑ x, g.matrix.conjTranspose (z ∘ g.qubits) x * g.apply ψ (Function.extend g.qubits x z) = _
  simp only [Gate.apply, read, extend_extend, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, unit]
  simp [extend_comp_self]

/-- Queries and renamings are their own inverses. -/
def inverse : Instruction I W Q → Instruction I W Q
  | .gates layer disjoint => .gates (layer.map fun g => (g.1, inverseGate g.2)).reverse (by
      rw [List.pairwise_reverse, List.pairwise_map]
      exact disjoint.imp fun h a b => (h b a).symm)
  | i => i

@[simp] theorem inverse_inverse (i : Instruction I W Q) : inverse (inverse i) = i := by
  cases i <;> simp [inverse, Function.comp_def, inverseGate_inverseGate]

def backwards (l : List (Instruction I W Q)) : List (Instruction I W Q) := (l.map inverse).reverse

theorem queryCount_backwards (l : List (Instruction I W Q)) :
    ((backwards l).map Instruction.queryCount).sum = (l.map Instruction.queryCount).sum := by
  rw [backwards, List.map_reverse, List.sum_reverse, List.map_map]
  exact congrArg (fun w => (l.map w).sum) (funext fun i => by cases i <;> rfl)

variable [Fintype Q] [DecidableEq Q] (O : I.Oracles) (wires : Bits W) (S : I.QuerySet) {z z' : ℝ}

/-! ## A watched circuit and its adjoint -/

/-- What an instruction of a circuit does if it is not watched. -/
def plain : Instruction I W Q → Ket (Bits Q) → Ket (Bits Q)
  | .gates layer _ => applyGates wires layer
  | .queries _ registers => applyQueries (O I.hash) registers
  | .rename w a b => applyRename (wires w) a b
  | _ => id

/-- The amplitude with which it goes undetected. -/
def unseen (z : ℝ) : Instruction I W Q → Bits Q → ℝ
  | .queries _ registers => passing z (S I.hash) registers
  | _ => fun _ => 1

/-- What a circuit does to a state, if nothing is detected. -/
def through (z : ℝ) (l : List (Instruction I W Q)) (ψ : Ket (Bits Q)) : Ket (Bits Q) :=
  l.foldl (fun ψ i => plain O wires i (damp (unseen S z i) ψ)) ψ

/-- The probability that something is detected. -/
def lost (z : ℝ) (l : List (Instruction I W Q)) (ψ : Ket (Bits Q)) : ℝ :=
  normSq ψ - normSq (through O wires S z l ψ)

variable (i : Instruction I W Q) (l : List (Instruction I W Q)) (ψ φ : Ket (Bits Q))

theorem plain_unitary : ActsUnitarily (plain O wires i) := by
  cases i with
  | gates => exact actsUnitarily_applyGates _ _
  | queries => exact actsUnitarily_applyQueries _ _
  | rename => exact actsUnitarily_applyRename _ _ _
  | _ => exact .id

theorem plain_adjoint : braket φ (plain O wires i ψ) = braket (plain O wires (inverse i) φ) ψ := by
  refine ((plain_unitary O wires (inverse i)).braket_eq _ _).symm.trans (congrArg _ ?_)
  cases i with simp only [plain, inverse, id]
  | gates layer disjoint =>
    clear disjoint
    induction layer generalizing ψ with
    | nil => rfl
    | cons g layer ih =>
      simp only [applyGates, List.map_cons, List.reverse_cons, List.foldl_append, List.foldl_cons,
        List.foldl_nil] at ih ⊢
      rw [ih]
      split_ifs <;> simp [inverseGate_apply]
  | rename w a b => unfold applyRename; split_ifs <;> simp [Function.comp_def]
  | queries n registers => exact applyQueries_applyQueries _ registers ψ

omit [Fintype Q] [DecidableEq Q] in
theorem unseen_one : unseen S 1 i = fun _ => 1 := by
  cases i with
  | queries => exact funext fun _ => one_pow _
  | _ => rfl

omit [Fintype Q] [DecidableEq Q] in
theorem unseen_between (hz : 0 ≤ z ∧ z ≤ 1) (y : Bits Q) :
    (0 ≤ unseen S z i y ∧ unseen S z i y ≤ 1) ∧ 1 - unseen S z i y ≤ i.queryCount * (1 - z) := by
  cases i with
  | queries => exact passing_between hz ..
  | _ => simp [unseen, Instruction.queryCount]

theorem through_cons : through O wires S z (i :: l) ψ =
    through O wires S z l (plain O wires i (damp (unseen S z i) ψ)) := rfl

/-- A query commutes with its weak measurement. -/
theorem through_backwards_cons : through O wires S z (backwards (i :: l)) φ =
    damp (unseen S z i) (plain O wires (inverse i) (through O wires S z (backwards l) φ)) := by
  simp only [through, backwards, List.map_cons, List.reverse_cons, List.foldl_append, List.foldl_cons,
    List.foldl_nil]
  generalize List.foldl _ φ _ = χ
  cases i with simp only [inverse, unseen, plain, damp_one]
  | queries n registers =>
    funext y; simp only [applyQueries_apply, damp, passing, hits, queryInput_answered]

theorem lost_cons : lost O wires S z (i :: l) ψ =
    detected (unseen S z i) ψ + lost O wires S z l (plain O wires i (damp (unseen S z i) ψ)) := by
  rw [lost, lost, through_cons, (plain_unitary O wires i).normSq_eq, normSq_damp]; ring

theorem lost_backwards_cons : lost O wires S z (backwards (i :: l)) φ = lost O wires S z (backwards l) φ +
    detected (unseen S z i) (plain O wires (inverse i) (through O wires S z (backwards l) φ)) := by
  rw [lost, lost, through_backwards_cons, normSq_damp, (plain_unitary O wires _).normSq_eq]; ring

theorem detected_unseen_nonneg (hz : 0 ≤ z ∧ z ≤ 1) : 0 ≤ detected (unseen S z i) ψ := by
  cases i with
  | queries => exact detected_nonneg hz ..
  | _ => exact (detected_one ψ).ge

theorem lost_nonneg (hz : 0 ≤ z ∧ z ≤ 1) : 0 ≤ lost O wires S z l ψ := by
  induction l generalizing ψ with
  | nil => exact (sub_self _).ge
  | cons i l ih => rw [lost_cons]; exact add_nonneg (detected_unseen_nonneg S i ψ hz) (ih _)

theorem through_adjoint :
    braket φ (through O wires S z l ψ) = braket (through O wires S z (backwards l) φ) ψ := by
  induction l generalizing ψ with
  | nil => rfl
  | cons i l ih =>
    rw [through_cons, ih, plain_adjoint, through_backwards_cons]
    exact Finset.sum_congr rfl fun y _ => by simp [damp]; ring

/-! ## Changing the strength -/

theorem braket_damp_sub_le {t t' t'' : Bits Q → ℝ} {c c' : ℝ}
    (h : ∀ y (a b : ℝ),
      (t' y - t y) * (a * b) ≤ c * ((1 - t y ^ 2) * a ^ 2) + c' * ((1 - t'' y ^ 2) * b ^ 2)) :
    |(braket φ (damp t ψ)).re - (braket φ (damp t' ψ)).re| ≤ c * detected t ψ + c' * detected t'' φ := by
  simp only [detected, braket_def, Complex.re_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    Finset.mul_sum, norm_sq_parts]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  simp only [damp, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  refine abs_le.2 ⟨?_, ?_⟩
  · linarith [h y (ψ y).re (φ y).re, h y (ψ y).im (φ y).im]
  · linarith [h y (-(ψ y).re) (φ y).re, h y (-(ψ y).im) (φ y).im]

/-- **From one strength to the next.** The true bound is a geometric mean of the two probabilities. The
weights 7/4 and 4/7 suit the case that the second is three times the first. -/
theorem Neighbors.through_sub_le (h : Neighbors z z') :
    |(braket φ (through O wires S z l ψ)).re - (braket φ (through O wires S z' l ψ)).re| ≤
      4161 / 47600 * (7 / 4 * lost O wires S z l ψ + 4 / 7 * lost O wires S z' (backwards l) φ) := by
  induction l generalizing ψ with
  | nil => simp [lost, through, backwards]
  | cons i l ih =>
    have neighbors (y) : Neighbors (unseen S z i y) (unseen S z' i y) := by
      cases i with
      | queries => exact h.pow _
      | _ => simpa [unseen] using h.pow 0
    have now := abs_le.1 <| braket_damp_sub_le ψ
      (plain O wires (inverse i) (through O wires S z' (backwards l) φ))
      (t := unseen S z i) (t' := unseen S z' i) (t'' := unseen S z' i)
      (c := 4161 / 47600 * (7 / 4)) (c' := 4161 / 47600 * (4 / 7))
      fun y a b => by linarith [(neighbors y).gap a (4 / 7 * b)]
    simp only [← plain_adjoint, ← through_adjoint] at now
    have later := abs_le.1 (ih (plain O wires i (damp (unseen S z i) ψ)))
    rw [lost_cons, lost_backwards_cons, through_cons, through_cons, abs_le]
    constructor <;> linarith

private theorem abs_re_braket_le {a b a' b' : ℝ} {ψ φ : Ket (Bits Q)} (h : normSq ψ ≤ a * b)
    (h' : normSq φ ≤ a' * b') (left : 0 ≤ a' * b) (right : 0 ≤ a * b') :
    |(braket ψ φ).re| ≤ (a' * b + a * b') / 2 := by
  have schwarz : |(braket ψ φ).re| ^ 2 ≤ normSq ψ * normSq φ := by
    rw [← norm₂_sq, ← norm₂_sq, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_re_le_norm _).trans (norm_braket_le ψ φ)) 2
  linarith [two_mul_le_of_sq_le (p := |(braket ψ φ).re|) left right
    (by linarith [mul_le_mul h h' (normSq_nonneg φ) ((normSq_nonneg ψ).trans h)])]

theorem normSq_damp_sub_self (hz : 0 ≤ z ∧ z ≤ 1) :
    normSq (damp (unseen S z i) ψ - ψ) ≤ i.queryCount * (1 - z) * detected (unseen S z i) ψ := by
  simp only [normSq, detected, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  have := mul_le_mul_of_nonneg_right (faint (unseen_between S i hz y)) (sq_nonneg ‖ψ y‖)
  simp only [norm_sq_parts, damp, Pi.sub_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at this ⊢
  linarith

theorem through_one_unitary : ActsUnitarily (through O wires S 1 l) := by
  induction l with
  | nil => exact .id
  | cons i l ih =>
    rw [show through O wires S 1 (i :: l) = fun ψ => through O wires S 1 l (plain O wires i ψ) from
      funext fun ψ => by rw [through_cons, unseen_one, damp_one]]
    exact ih.comp (plain_unitary O wires i)

/-- Very weak measurements hardly move the state, unless they detect something. -/
theorem normSq_through_sub_le (hz : 0 ≤ z ∧ z ≤ 1) :
    normSq (through O wires S z l ψ - through O wires S 1 l ψ) ≤
      ((l.map Instruction.queryCount).sum : ℕ) * (1 - z) * lost O wires S z l ψ := by
  have weak (n : ℕ) : 0 ≤ n * (1 - z) := mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.2 hz.2)
  induction l generalizing ψ with
  | nil => simp [through]
  | cons i l ih =>
    have now := normSq_damp_sub_self S i ψ hz
    rw [← (plain_unitary O wires i).normSq_eq, ← (through_one_unitary O wires S l).normSq_eq,
      (plain_unitary O wires i).map_sub, (through_one_unitary O wires S l).map_sub] at now
    have later := ih (plain O wires i (damp (unseen S z i) ψ))
    have cross := le_of_abs_le <| abs_re_braket_le later now
      (mul_nonneg (weak _) (lost_nonneg O wires S l _ hz))
      (mul_nonneg (weak _) (detected_unseen_nonneg S i ψ hz))
    rw [lost_cons, through_cons, through_cons, unseen_one, damp_one, List.map_cons, List.sum_cons,
      Nat.cast_add, ← sub_add_sub_cancel _ (through O wires S 1 l (plain O wires i (damp (unseen S z i) ψ))),
      normSq_add]
    linarith

/-- **From a very weak measurement to none.** -/
theorem through_sub_one_le (hz : 0 ≤ z ∧ z ≤ 1) :
    |(braket φ (through O wires S z l ψ)).re - (braket φ (through O wires S 1 l ψ)).re| ≤
      (1 / 4 + ((l.map Instruction.queryCount).sum : ℕ) * (1 - z) / 2) *
        (lost O wires S z l ψ + lost O wires S z (backwards l) φ) := by
  have weak (n : ℕ) : 0 ≤ n * (1 - z) := mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.2 hz.2)
  induction l generalizing ψ with
  | nil => simp [lost, through, backwards]
  | cons i l ih =>
    -- The change at the first instruction, seen from the watched backward run ...
    have now := abs_le.1 <| braket_damp_sub_le ψ
      (plain O wires (inverse i) (through O wires S z (backwards l) φ))
      (t := unseen S z i) (t' := fun _ => 1) (t'' := unseen S z i)
      (c := 1 / 4 + i.queryCount * (1 - z) / 2) (c' := 1 / 4 + i.queryCount * (1 - z) / 2) fun y a b => by
        obtain ⟨⟨t0, t1⟩, close⟩ := unseen_between S i hz y
        generalize unseen S z i y = t at t0 t1 close
        have size : 0 ≤ a ^ 2 + b ^ 2 := by positivity
        linarith [mul_le_mul_of_nonneg_right close (mul_nonneg (sub_nonneg.2 (pow_le_one₀ (n := 2) t0 t1)) size),
          mul_nonneg (sub_nonneg.2 t1) (sq_nonneg (a - b)), mul_nonneg (sq_nonneg (1 - t)) size,
          mul_nonneg t0 (mul_nonneg (sq_nonneg (1 - t)) size)]
    -- ... and the correction for that run's distance from the plain one.
    have moved := normSq_damp_sub_self S i ψ hz
    rw [← (plain_unitary O wires i).normSq_eq, (plain_unitary O wires i).map_sub] at moved
    have correction := abs_le.1 <| abs_re_braket_le (normSq_through_sub_le O wires S (backwards l) φ hz) moved
      (mul_nonneg (weak _) (lost_nonneg O wires S _ _ hz))
      (mul_nonneg (weak _) (detected_unseen_nonneg S i ψ hz))
    simp only [braket_sub_left, braket_sub_right, Complex.sub_re, damp_one, ← plain_adjoint,
      ← through_adjoint, queryCount_backwards] at now correction
    have later := abs_le.1 (ih (plain O wires i (damp (unseen S z i) ψ)))
    have spare := mul_nonneg (weak i.queryCount)
      (lost_nonneg O wires S l (plain O wires i (damp (unseen S z i) ψ)) hz)
    have spare' := mul_nonneg (weak (l.map Instruction.queryCount).sum)
      (detected_unseen_nonneg S i (plain O wires (inverse i) (through O wires S z (backwards l) φ)) hz)
    rw [lost_cons, lost_backwards_cons, through_cons, through_cons, unseen_one, damp_one, List.map_cons,
      List.sum_cons, Nat.cast_add, abs_le]
    constructor <;> linarith

end ShannonKEM.KEM.Watching
