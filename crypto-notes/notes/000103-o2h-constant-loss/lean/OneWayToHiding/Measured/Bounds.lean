import OneWayToHiding.Measured.Potential
import OneWayToHiding.Measured.Run

/-! # Two bounds on her advantage (Theorem 12.2)

We carry the potential through her circuit. Before each layer we remove the crucial parts of φ and χ, so that both oracles
treat them alike, and pay for the move. -/

noncomputable section
namespace OneWayToHiding
open Matrix Shared.Quantum
variable {a b : ℕ} {A : Attacker a b}

theorem normSq_sub_one_sub_proj {ι : Type} [Fintype ι] [DecidableEq ι] (E : ι → Prop) (ψ : Ket ι) :
    normSq (ψ - (1 - proj E) *ᵥ ψ) = outcomeProb ψ E := by
  rw [sub_mulVec, one_mulVec, sub_sub_cancel, outcomeProb_eq_normSq]

theorem normSq_sub_rev {ι : Type} [Fintype ι] (φ ψ : Ket ι) : normSq (φ - ψ) = normSq (ψ - φ) := by rw [← normSq_neg, neg_sub]

namespace Setting
variable (s : Setting A) {C : Circuit a b A.Qubit} {d : ℕ} (x₀ x₁ φ χ : Ket (A.Qubit → Bool))

/-- Her advantage for one value of the random variables. -/
def gap : ℝ := |A.accepts s.start s.O₀ s.side - A.accepts s.start s.O₁ s.side|

theorem gap_eq : s.gap =
    gapBetween (signFlip A.output) (A.circuit.op s.O₀ s.side *ᵥ s.start) (A.circuit.op s.O₁ s.side *ᵥ s.start) := by
  have sign (x : Ket (A.Qubit → Bool)) :
      (braket (signFlip A.output *ᵥ x) x).re = normSq x - 2 * outcomeProb x fun z => z A.output = true := by
    have : signFlip A.output = 1 - proj (· A.output = true) - proj (· A.output = true) := by
      simp only [signFlip, proj, ← diagonal_one, diagonal_sub]
      congr 1; ext z; split_ifs <;> simp
    rw [this, re_braket_comm, outcomeProb_eq_normSq, normSq_projection_mulVec (isProjection_proj _), normSq_eq_re]
    simp only [sub_mulVec, one_mulVec, braket_sub_right, Complex.sub_re]; ring
  have unit (O) : normSq (A.circuit.op O s.side *ᵥ s.start) = 1 :=
    IsIsometry.isState_mulVec (Circuit.isUnitary_op ..) s.start_isState
  rw [gapBetween, sign, sign, unit, unit, sub_sub_sub_cancel_left, ← mul_sub, abs_mul, abs_two,
    mul_div_cancel_left₀ _ two_ne_zero]
  rfl

/-- The potential after her two states have passed through the piece `C` of her circuit. -/
abbrev potentialAfter (C : Circuit a b A.Qubit) (x₀ x₁ φ χ : Ket (A.Qubit → Bool)) : ℝ :=
  potential (C.op s.O₀ s.side *ᵥ x₀) (C.op s.O₁ s.side *ᵥ x₁) φ χ

theorem gap_le_potential : s.gap ≤ s.potentialAfter A.circuit s.start s.start φ (signFlip A.output *ᵥ φ) :=
  s.gap_eq ▸ gapBetween_le_potential _ _ _ (isUnitary_signFlip _) (conjTranspose_signFlip _)

theorem potentialAfter_append (C C' : Circuit a b A.Qubit) : s.potentialAfter (C ++ C') x₀ x₁ φ χ =
    s.potentialAfter C' (C.op s.O₀ s.side *ᵥ x₀) (C.op s.O₁ s.side *ᵥ x₁) φ χ := by
  simp only [potentialAfter, Circuit.op_append, mulVec_mulVec]

/-- Gates are free. -/
theorem potentialAfter_gates (h : C.queries = 0) :
    s.potentialAfter C x₀ x₁ (C.op s.O s.side *ᵥ φ) (C.op s.O s.side *ᵥ χ) = potential x₀ x₁ φ χ := by
  have same (O ψ) : C.op O s.side *ᵥ ψ = C.op s.O s.side *ᵥ ψ := by rw [Circuit.op_of_no_queries h O s.O]
  exact potential_step _ _ (C.isUnitary_op ..) (C.isUnitary_op ..) (same ..) (same ..) (same ..) (same ..)

/-- So is a layer, once φ and χ have no crucial part. -/
theorem potentialAfter_layer {L : List (Fin a ⊕ Fin b ↪ A.Qubit)} (hL : IsLayer L) :
    s.potentialAfter (L.map .query) x₀ x₁ (Circuit.watched s.O s.side s.S (L.map .query) *ᵥ φ)
        (Circuit.watched s.O s.side s.S (L.map .query) *ᵥ χ) =
      potential x₀ x₁ ((1 - proj (Crucial s.S L)) *ᵥ φ) ((1 - proj (Crucial s.S L)) *ᵥ χ) := by
  have zero := hL.agree (fun x hx => (s.agree x hx).1) s.side
  have one := hL.agree (fun x hx => (s.agree x hx).2) s.side
  refine potential_step _ _ (Circuit.isUnitary_op ..) (Circuit.isUnitary_op ..) ?_ ?_ ?_ ?_ <;>
    simp only [mulVec_mulVec, hL.watched, zero, one]

/-! ## The measured run -/

/-- The measured run through `d` layers makes `d + 1` moves: each joins a measurement on the way out with the measurement of the
previous layer on the way back. Here we make all of them but the last, which takes χ' to χ. -/
theorem exists_potential_watched (h : C.HasQueryDepth d) : ∃ χ' m, 0 ≤ m ∧
    m + normSq (χ - χ') = C.caught s.O s.side s.S φ + C.inv.caught s.O s.side s.S χ ∧
    √(s.potentialAfter C x₀ x₁ (C.watched s.O s.side s.S *ᵥ φ) χ') ≤
      √(potential x₀ x₁ φ (C.inv.watched s.O s.side s.S *ᵥ χ)) + √(d * m) := by
  have back (C : Circuit a b A.Qubit) (χ) : ∃ ξ, χ = C.op s.O s.side *ᵥ ξ :=
    ⟨(C.op s.O s.side)ᴴ *ᵥ χ, by rw [mulVec_mulVec, IsIsometry.mul_conjTranspose (C.isUnitary_op ..), one_mulVec]⟩
  have undo (C : Circuit a b A.Qubit) (ξ) : (C.op s.O s.side)ᴴ *ᵥ C.op s.O s.side *ᵥ ξ = ξ := by
    rw [mulVec_mulVec, IsIsometry.conjTranspose_mul (C.isUnitary_op ..), one_mulVec]
  have length (C : Circuit a b A.Qubit) := IsIsometry.normSq_mulVec (C.isUnitary_op s.O s.side)
  induction d generalizing C χ with
  | zero =>
    have none := h.queries_eq_zero rfl
    obtain ⟨ξ, rfl⟩ := back C χ
    refine ⟨C.op s.O s.side *ᵥ ξ, 0, le_rfl, ?_⟩
    simp only [Circuit.caught, Circuit.watched_inv, Circuit.watched_of_no_queries _ _ _ none, undo, length,
      s.potentialAfter_gates _ _ _ _ none]
    simp
  | succ d ih =>
    obtain ⟨C, L, G, hC, hL, hG, rfl⟩ := h.last rfl
    obtain ⟨χ, rfl⟩ := back G χ
    obtain ⟨ξ, rfl⟩ := back (L.map .query) χ
    obtain ⟨χ', m, hm, total, bound⟩ := ih ((1 - proj (Crucial s.S L)) *ᵥ ξ) hC
    have move := sqrt_potential_move (C.op s.O₀ s.side *ᵥ x₀) (C.op s.O₁ s.side *ᵥ x₁) (C.watched s.O s.side s.S *ᵥ φ) χ'
      ((1 - proj (Crucial s.S L)) *ᵥ C.watched s.O s.side s.S *ᵥ φ) ((1 - proj (Crucial s.S L)) *ᵥ ξ)
    rw [normSq_sub_one_sub_proj, normSq_sub_rev] at move
    have he := add_nonneg (outcomeProb_nonneg (C.watched s.O s.side s.S *ᵥ φ) (Crucial s.S L))
      (normSq_nonneg ((1 - proj (Crucial s.S L)) *ᵥ ξ - χ'))
    refine ⟨G.op s.O s.side *ᵥ Circuit.watched s.O s.side s.S (L.map .query) *ᵥ ξ, _, add_nonneg hm he, ?_, ?_⟩
    · simp only [Circuit.caught, Circuit.watched_inv, Circuit.watched_append, Circuit.watched_of_no_queries _ _ _ hG, hL.watched,
        conjTranspose_mul, conjTranspose_sub, conjTranspose_one, conjTranspose_proj, ← mulVec_mulVec, ← mulVec_sub, undo,
        length, normSq_sub_one_sub_proj, normSq_one_sub_proj] at total ⊢
      linarith
    · have sum := sqrt_mul_add_sqrt_mul_le (Nat.cast_nonneg d) zero_le_one hm he
      simp only [Circuit.watched_inv, Circuit.watched_append, Circuit.watched_of_no_queries _ _ _ hG, conjTranspose_mul,
        ← mulVec_mulVec, potentialAfter_append, s.potentialAfter_gates _ _ _ _ hG, s.potentialAfter_layer _ _ _ _ hL] at bound ⊢
      simp only [hL.watched, conjTranspose_mul, conjTranspose_sub, conjTranspose_one, conjTranspose_proj, ← mulVec_mulVec, undo,
        Nat.cast_succ, one_mul] at sum ⊢
      linarith

/-- **Lemma 12.3(a),** for the measured run through a piece of her circuit with any states φ and χ entering at its two ends. -/
theorem sqrt_potential_watched (h : C.HasQueryDepth d) :
    √(s.potentialAfter C x₀ x₁ (C.watched s.O s.side s.S *ᵥ φ) χ) ≤ √(potential x₀ x₁ φ (C.inv.watched s.O s.side s.S *ᵥ χ)) +
      √((d + 1) * (C.caught s.O s.side s.S φ + C.inv.caught s.O s.side s.S χ)) := by
  obtain ⟨χ', m, hm, total, bound⟩ := s.exists_potential_watched x₀ x₁ φ χ h
  have move := sqrt_potential_move (C.op s.O₀ s.side *ᵥ x₀) (C.op s.O₁ s.side *ᵥ x₁) (C.watched s.O s.side s.S *ᵥ φ) χ'
    (C.watched s.O s.side s.S *ᵥ φ) χ
  have sum := sqrt_mul_add_sqrt_mul_le (Nat.cast_nonneg d) zero_le_one hm (normSq_nonneg (χ - χ'))
  rw [sub_self, normSq_zero, zero_add, normSq_sub_rev] at move
  rw [total, one_mul] at sum
  linarith

/-- **Theorem 12.2(a).** -/
theorem gap_le_caught (h : A.circuit.HasQueryDepth d) : s.gap ≤ √(d * (d + 1)) * A.thereAndBack.caught s.O s.side s.S s.start := by
  rcases d.eq_zero_or_pos with rfl | pos
  · simp [gap, Attacker.accepts, Circuit.op_of_no_queries (h.queries_eq_zero rfl) s.O₀ s.O₁]
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 pos
  set φ := A.circuit.watched s.O s.side s.S *ᵥ s.start
  obtain ⟨χ', m, hm, total, bound⟩ := s.exists_potential_watched s.start s.start s.start (signFlip A.output *ᵥ φ) h
  rw [potential_start, Real.sqrt_zero, zero_add, Real.sqrt_le_sqrt_iff (by positivity), ← div_le_iff₀' hd] at bound
  rw [s.gap_eq, A.caught_thereAndBack, ← total]
  exact (gapBetween_le_potential_add _ _ φ χ' (isUnitary_signFlip _) (conjTranspose_signFlip _) hd).trans
    (mul_le_mul_of_nonneg_left (add_le_add bound le_rfl) (Real.sqrt_nonneg _))

/-! ## The run without measurements -/

/-- Here we put the crucial parts back after each layer, so we pay for them twice. -/
theorem sqrt_potential_unwatched (h : C.HasQueryDepth d) :
    √(s.potentialAfter C x₀ x₁ (C.op s.O s.side *ᵥ φ) (C.op s.O s.side *ᵥ χ)) ≤
      √(potential x₀ x₁ φ χ) + 2 * √(d * (C.weight s.O s.side s.S φ + C.weight s.O s.side s.S χ)) := by
  induction h generalizing x₀ x₁ φ χ with
  | gates h => rw [s.potentialAfter_gates _ _ _ _ h]; simp
  | @layer L hL =>
    replace hL : IsLayer L := hL
    set U := Circuit.op s.O s.side (L.map .query)
    have remove := sqrt_potential_move x₀ x₁ φ χ ((1 - proj (Crucial s.S L)) *ᵥ φ) ((1 - proj (Crucial s.S L)) *ᵥ χ)
    have restore : √(s.potentialAfter (L.map .query) x₀ x₁ (U *ᵥ φ) (U *ᵥ χ)) ≤ √(s.potentialAfter (L.map .query) x₀ x₁
        (Circuit.watched s.O s.side s.S (L.map .query) *ᵥ φ) (Circuit.watched s.O s.side s.S (L.map .query) *ᵥ χ)) + _ :=
      sqrt_potential_move ..
    have moved (ψ) : normSq (Circuit.watched s.O s.side s.S (L.map .query) *ᵥ ψ - U *ᵥ ψ) = outcomeProb ψ (Crucial s.S L) := by
      rw [hL.watched, ← mulVec_mulVec, ← mulVec_sub, IsIsometry.normSq_mulVec (Circuit.isUnitary_op ..), normSq_sub_rev,
        normSq_sub_one_sub_proj]
    rw [s.potentialAfter_layer _ _ _ _ hL, moved, moved] at restore
    rw [normSq_sub_one_sub_proj, normSq_sub_one_sub_proj] at remove
    have := Real.sqrt_le_sqrt (add_le_add (hL.le_weight s.O s.side s.S φ) (hL.le_weight s.O s.side s.S χ))
    rw [Nat.cast_one, one_mul]
    linarith
  | @append C C' d d' _ _ ih ih' =>
    have nonneg (C : Circuit a b A.Qubit) (φ χ) :=
      add_nonneg (C.weight_nonneg s.O s.side s.S φ) (C.weight_nonneg s.O s.side s.S χ)
    have sum := sqrt_mul_add_sqrt_mul_le (Nat.cast_nonneg d) (Nat.cast_nonneg d') (nonneg C φ χ)
      (nonneg C' (C.op s.O s.side *ᵥ φ) (C.op s.O s.side *ᵥ χ))
    rw [potentialAfter_append, Circuit.op_append, ← mulVec_mulVec, ← mulVec_mulVec, Circuit.weight_append,
      Circuit.weight_append, add_add_add_comm, Nat.cast_add]
    refine (ih' ..).trans ?_
    linarith [ih x₀ x₁ φ χ]

/-- **Theorem 12.2(b).** -/
theorem gap_le_weight (h : A.circuit.HasQueryDepth d) : s.gap ≤ 4 * d * A.thereAndBack.weight s.O s.side s.S s.start := by
  set U := A.circuit.op s.O s.side
  obtain ⟨χ, hχ⟩ : ∃ χ, U *ᵥ χ = signFlip A.output *ᵥ U *ᵥ s.start :=
    ⟨Uᴴ *ᵥ signFlip A.output *ᵥ U *ᵥ s.start,
      by rw [mulVec_mulVec, IsIsometry.mul_conjTranspose (Circuit.isUnitary_op ..), one_mulVec]⟩
  have total : A.circuit.weight s.O s.side s.S s.start + A.circuit.weight s.O s.side s.S χ =
      A.thereAndBack.weight s.O s.side s.S s.start := by
    rw [← Circuit.weight_inv _ _ _ _ χ, hχ]
    simp [Attacker.thereAndBack, Circuit.weight_append, Circuit.weight, Operation.Crucial, Operation.op,
      (isGate_signFlip _).op_gateOf, U]
  have bound := s.sqrt_potential_unwatched s.start s.start s.start χ h
  rw [potential_start, Real.sqrt_zero, zero_add, total, hχ, Real.sqrt_le_iff, mul_pow,
    Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg d) (Circuit.weight_nonneg ..))] at bound
  linarith [s.gap_le_potential (U *ᵥ s.start), bound.2]

end Setting
end OneWayToHiding
