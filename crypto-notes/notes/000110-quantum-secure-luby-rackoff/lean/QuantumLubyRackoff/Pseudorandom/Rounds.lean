import QuantumLubyRackoff.Pseudorandom.Substitution

/-! # One query to the network, from calls to its round functions

The circuit computes all rounds but the last in place. It adds the result and the value of the last round function to the
response register, and then it undoes the rounds. So r + 1 rounds take 2r + 1 calls. The direction of the query determines
only the order of the round functions. -/

noncomputable section
namespace QuantumLubyRackoff.Reduction
open Function Shared.Quantum
open Complexity (Bits Idx len Faithful LinearBits)
variable {gates : Set QGate} {G I P : Type} [AddCommGroup G]

/-- The round with the number `k`, counting from 0. -/
def nthRound (k : ℕ) (f : G → G) : Equiv.Perm (G × G) := if k % 2 = 0 then leftRound f else rightRound f

theorem feistel_succ {r : ℕ} (f : Fin (r + 1) → G → G) (x : G × G) :
    feistel f x = nthRound r (f (.last r)) (feistel (fun k => f k.castSucc) x) := rfl

variable [Bits G] [LinearBits G] [Bits I]

theorem nthRound_symm (k : ℕ) (f : G → G) : (nthRound k f).symm = nthRound k f := by
  have neg (a : G) : -a = a := neg_eq_of_add_eq_zero_left (LinearBits.add_self a)
  unfold nthRound
  split <;> simp [leftRound, rightRound, comp_def, neg]

variable (G) in
/-- A round gets a word from the half `source` of the qubits, and adds a word to the other half, `target`. -/
structure Halves (k : ℕ) where
  (source target : Idx G ↪ Idx (G × G))
  get : G × G → G
  put : G → G × G
  round : ∀ f x, nthRound k f x = x + put (f (get x))
  apart : ∀ i j, source i ≠ target j
  reads : ∀ x i, toBools x (source i) = toBools (get x) i
  adds : ∀ w i, toBools (put w) (target i) = toBools w i
  keeps : ∀ w j, (∀ i, target i ≠ j) → toBools (put w) j = false

variable (G) in
def halves (k : ℕ) : Halves G k :=
  have zero (i : Idx G) : toBools (0 : G) i = false := by simp [toBools, Complexity.bit_zero]
  if even : k % 2 = 0 then
    { source := Embedding.inr, target := Embedding.inl, get := Prod.snd, put := (·, 0)
      round := fun _ _ => by rw [nthRound, ite_eq_left even]; exact Prod.ext rfl (add_zero _).symm
      apart := fun _ _ => Sum.inr_ne_inl, reads := fun _ _ => rfl, adds := fun _ _ => rfl
      keeps := fun | _, .inl i, h => (h i rfl).elim | _, .inr i, _ => zero i }
  else
    { source := Embedding.inl, target := Embedding.inr, get := Prod.fst, put := (0, ·)
      round := fun _ _ => by rw [nthRound, ite_eq_right even]; exact Prod.ext (add_zero _).symm rfl
      apart := fun _ _ => Sum.inl_ne_inr, reads := fun _ _ => rfl, adds := fun _ _ => rfl
      keeps := fun | _, .inl i, _ => zero i | _, .inr i, h => (h i rfl).elim }

/-! ## The steps of the circuit -/

variable (G I) in
/-- The qubits hold the query, the response, the direction, and the number of a round function. -/
abbrev Qubits : Type := (Idx (G × G) ⊕ Idx (G × G)) ⊕ Unit ⊕ Idx I

variable (G I) in
/-- The number of gates that go with one call. -/
def stepSize : ℕ := 16 * len G + 4 * len I + 5

omit [AddCommGroup G] [LinearBits G] in
theorem stepSize_eq : stepSize G I = 4 * Fintype.card (Qubits G I) + 1 := by
  simp only [stepSize, Fintype.card_sum, Complexity.card_idx, Complexity.len_prod, Fintype.card_unit]
  omega

/-- The contents of the qubits in the situation `p`. Between the steps, the number is a fixed one, called `idle` below. -/
def holding (direction : P → Bool) (number : Bool → I) (x y : P → G × G) (p : P) : Qubits G I → Bool :=
  Sum.elim (Sum.elim (toBools (x p)) (toBools (y p))) (Sum.elim (fun _ => direction p) (toBools (number (direction p))))

section Steps
variable (hG : IsGateSet gates) (F : P → I × G → G) (direction : P → Bool) (idle : Bool → I) (x y : P → G × G)
include hG

/-- Add the query register to the response register. -/
theorem takes_copy :
    Takes gates F 0 (stepSize G I) (holding direction idle x y) (holding direction idle x fun p => y p + x p) := by
  refine (Takes.layer hG ?_).mono le_rfl (by rw [stepSize_eq]; omega)
  rintro ((j | j) | j)
  · exact ⟨.inr (.inl ()), fun _ => false, by simp [holding]⟩
  · exact ⟨.inl (.inl j), id, by simp [holding, toBools_add]⟩
  · exact ⟨.inr (.inl ()), fun _ => false, by simp [holding]⟩

omit [AddCommGroup G] [LinearBits G] in
/-- Write the number of a round function, which may depend on the direction, make a call, and erase the number. -/
theorem takes_selected {x y x' y' : P → G × G} (number : Bool → I)
    (call : Takes gates F 1 1 (holding direction number x y) (holding direction number x' y')) :
    Takes gates F 1 (stepSize G I) (holding direction idle x y) (holding direction idle x' y') := by
  have select (i i' : Bool → I) (x y : P → G × G) :
      Takes gates F 0 (2 * Fintype.card (Qubits G I)) (holding direction i x y) (holding direction i' x y) := by
    refine .layer hG fun j => ⟨.inr (.inl ()), ?_⟩
    rcases j with j | j | j
    · exact ⟨fun _ => false, by simp [holding]⟩
    · exact ⟨fun _ => false, by simp [holding]⟩
    · exact ⟨fun d => xor (toBools (i d) j) (toBools (i' d) j), by simp [holding]⟩
  exact (((select _ _ _ _).trans call).trans (select _ _ _ _)).mono le_rfl (by rw [stepSize_eq]; omega)

variable [Faithful I]

/-- One call applies a round in place, or adds to the response the change that the round would make. -/
theorem takes_round (k : ℕ) (number : Bool → I) :
    let x' p := nthRound k (fun w => F p (number (direction p), w)) (x p)
    Takes gates F 1 (stepSize G I) (holding direction idle x y) (holding direction idle x' y) ∧
    Takes gates F 1 (stepSize G I) (holding direction idle x y) (holding direction idle x fun p => y p + (x' p - x p)) := by
  obtain ⟨source, target, get, put, round, apart, reads, adds, keeps⟩ := halves G k
  let question : Idx I ⊕ Idx G → Qubits G I := Sum.elim (fun i => .inr (.inr i)) fun i => .inl (.inl (source i))
  have distinct : Injective question := by rintro (i | i) (j | j) <;> simp [question]
  have asks (p : P) : ∀ i, holding direction number x y p (question i) = toBools (number (direction p), get (x p)) i
    | .inl _ => rfl
    | .inr i => reads _ i
  simp only [round, add_sub_cancel_left]
  constructor <;> apply takes_selected hG F direction idle number
  · refine .call (X := I × G) _ question (fun i => .inl (.inl (target i)))
      (distinct.sumElim (fun _ _ => by simp) (by simp [question, apart])) asks (by simp [holding, toBools_add, adds]) ?_
    rintro p ((j | j) | j) h
    · simp [holding, toBools_add, keeps _ j (by simpa using h)]
    all_goals rfl
  · refine .call (X := I × G) _ question (fun i => .inl (.inr (target i)))
      (distinct.sumElim (fun _ _ => by simp) (by simp [question])) asks (by simp [holding, toBools_add, adds]) ?_
    rintro p ((j | j) | j) h
    · rfl
    · simp [holding, toBools_add, keeps _ j (by simpa using h)]
    · rfl

/-- Computing `r` rounds in place takes `r` calls, and so does undoing them. -/
theorem takes_rounds {r : ℕ} (order : Bool → Fin r → I) :
    let x' p := feistel (fun k w => F p (order (direction p) k, w)) (x p)
    Takes gates F r (r * stepSize G I) (holding direction idle x y) (holding direction idle x' y) ∧
    Takes gates F r (r * stepSize G I) (holding direction idle x' y) (holding direction idle x y) := by
  induction r with
  | zero => exact ⟨.of_eq rfl, .of_eq rfl⟩
  | succ r ih =>
    intro x'
    obtain ⟨compute, undo⟩ := ih fun d k => order d k.castSucc
    have last (x) := (takes_round hG F direction idle x y r (order · (.last r))).1
    have twice (f : G → G) (z : G × G) : nthRound r f (nthRound r f z) = z := by
      rw [← Equiv.eq_symm_apply, nthRound_symm]
    have back := last x'
    simp only [x', feistel_succ, twice] at back
    exact ⟨(compute.trans (last _)).mono le_rfl (by linarith), (back.trans undo).mono (by omega) (by linarith)⟩

/-- The whole circuit: compute, copy, add the last round, and undo. -/
theorem takes_query {r : ℕ} (order : Bool → Fin (r + 1) → I) :
    Takes gates F (2 * r + 1) ((2 * r + 2) * stepSize G I) (holding direction idle x y)
      (holding direction idle x fun p => y p + feistel (fun k w => F p (order (direction p) k, w)) (x p)) := by
  have compute (y) := (takes_rounds hG F direction idle x y fun d k => order d (Fin.castSucc k)).1
  have undo (y) := (takes_rounds hG F direction idle x y fun d k => order d (Fin.castSucc k)).2
  have copy := takes_copy hG F direction idle
  have last (x y) := (takes_round hG F direction idle x y r (order · (.last r))).2
  have all := (((compute y).trans (copy _ _)).trans (last _ _)).trans (undo _)
  simp only [add_add_sub_cancel] at all
  exact all.mono (by omega) (by linarith)

end Steps

/-! ## Forward queries, and queries in both directions -/

theorem toBools_zero {r : ℕ} : toBools (0 : Fin (r + 1)) = fun _ => false :=
  funext fun (i : Fin _) => show decide (((0 / 2 ^ i.val : ℕ) : ZMod 2) = 1) = false by simp

theorem answers_forward (hG : IsGateSet gates) (r : ℕ) [Faithful (Fin (r + 1))] :
    Answers gates (fun F : Fin (r + 1) × G → G => feistel (curry F)) (2 * r + 1)
      ((2 * r + 3) * stepSize G (Fin (r + 1))) := by
  refine ⟨Unit ⊕ Idx (Fin (r + 1)), inferInstance, inferInstance, _, ?_,
    (takes_query hG _ (fun _ => false) (fun _ => 0) (·.2.1) (·.2.2) fun _ k => k).rename (.refl _) ?_ ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_unit, Complexity.card_idx, stepSize]
    linarith [Nat.zero_le (len G)]
  all_goals
    simp only [holding, toBools_zero]
    rintro p (j | j | j) <;> rfl

/-- Five rounds are inverted by taking the round functions in reverse order. -/
theorem bothWays_five (f : Fin 5 → G → G) : ∀ z, bothWays (feistel f) z = feistel (fun k => f (if z.1 then k.rev else k)) z.2
  | (false, _) => rfl
  | (true, x) => by
    change (nthRound 0 (f 0)).symm ((nthRound 1 (f 1)).symm ((nthRound 2 (f 2)).symm ((nthRound 3 (f 3)).symm
      ((nthRound 4 (f 4)).symm x)))) = _
    simp only [nthRound_symm]
    rfl

theorem answers_bothWays (hG : IsGateSet gates) [Faithful (Fin 5)] :
    Answers gates (fun F : Fin 5 × G → G => bothWays (feistel (curry F))) 9 (11 * stepSize G (Fin 5)) := by
  -- Here the direction is a qubit of the query, and not a spare one.
  let names : Qubits G (Fin 5) ≃ ((Unit ⊕ Idx (G × G)) ⊕ Idx (G × G)) ⊕ Idx (Fin 5) :=
    (Equiv.sumAssoc _ _ _).symm.trans (((Equiv.sumComm _ _).trans (Equiv.sumAssoc _ _ _).symm).sumCongr (.refl _))
  refine ⟨Idx (Fin 5), inferInstance, inferInstance, _, ?_,
    (takes_query hG _ (·.2.1.1) (fun _ => 0) (·.2.1.2) (·.2.2) fun d (k : Fin 5) => if d then k.rev else k).rename
      (ι := (Idx (Bool × G × G) ⊕ Idx (G × G)) ⊕ Idx (Fin 5)) names ?_ ?_⟩
  · simp only [Complexity.card_idx, stepSize]
    omega
  all_goals
    simp only [holding, toBools_zero, bothWays_five]
    rintro p ((j | j) | j | j)
    · rfl
    · rfl
    · exact toBools_bool _ j
    · rfl

end QuantumLubyRackoff.Reduction
