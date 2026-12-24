import Shared.Quantum.Programs.Phase

/-! # Rotations, and arbitrary states of a small register -/

noncomputable section
namespace Shared.Quantum
open Matrix Function Complexity

/-- The rotation that takes |0⟩ to cos θ |0⟩ + sin θ |1⟩. -/
def rotation (θ : ℝ) : Op Bool := of fun y x => ((if y = x then Real.cos θ else if y then Real.sin θ else -Real.sin θ : ℝ) : ℂ)

variable [Model] {α ι : Type} [Register α] [Fintype ι] [DecidableEq ι] {c : ℝ}

/-- A rotation is a pair of phases in another basis. -/
theorem reads_rotation (θ : Bool → ℝ) : Reads (2 ^ 17) fun _ b => rotation (θ b) := by
  have phases := reads_phases (z := fun b x => Complex.exp ((if x then θ b else -θ b : ℝ) * Complex.I))
    fun _ _ => Complex.norm_exp_ofReal_mul_I _
  have S := (runs_oneQubit Model.phase).reads (X := Bool)
  refine (((((S.conjTranspose.andThen runs_hadamard.reads).andThen phases).andThen runs_hadamard.reads).andThen S).mono
    (by norm_num)).congr fun _ b => Matrix.ext fun y x => ?_
  have half := inv_sqrt_two_mul_self
  simp only [hadamardOp, Complex.exp_mul_I]
  generalize (((√2)⁻¹ : ℝ) : ℂ) = r at half
  cases y <;> cases x <;> simp [mul_apply, rotation, oneQubit, diagonal_apply]
  · linear_combination 2 * Complex.cos (θ b) * half
  · linear_combination -2 * Complex.sin (θ b) * half + 2 * r * r * Complex.sin (θ b) * Complex.I_mul_I
  · linear_combination 2 * Complex.sin (θ b) * half - 2 * r * r * Complex.sin (θ b) * Complex.I_mul_I
  · linear_combination 2 * Complex.cos (θ b) * half - 2 * r * r * Complex.cos (θ b) * Complex.I_mul_I

theorem runs_rotation (θ : ℝ) : Runs (2 ^ 17) fun _ => rotation θ :=
  (reads_rotation fun _ => θ).at_blank (qubits_bool false)

/-- If the control is set, a blank qubit is turned in the direction of any given vector `v`. -/
theorem exists_turn (v : Ket Bool) : ∃ (V : Bool → Op Bool) (r : ℂ), Reads (2 ^ 18) (fun _ => V) ∧
    ∀ y, V false y false = ket false y ∧ V true y false * r = v y := by
  let w : ℂ := ⟨‖v false‖, ‖v true‖⟩
  have phases := reads_phases (z := fun b y => if b then Complex.exp ((v y).arg * Complex.I) else 1) fun b y => by
    split_ifs; exacts [Complex.norm_exp_ofReal_mul_I _, norm_one]
  refine ⟨_, ‖w‖, ((reads_rotation fun b => if b then w.arg else 0).andThen phases).mono (by norm_num), fun y => ⟨?_, ?_⟩⟩
  · cases y <;> simp [rotation, ket_apply]
  · have : rotation w.arg y false * ‖w‖ = ‖v y‖ := by
      rw [rotation, of_apply, mul_comm, ← Complex.ofReal_mul]
      cases y; exacts [congrArg _ (Complex.norm_mul_cos_arg w), congrArg _ (Complex.norm_mul_sin_arg w)]
    simp only [diagonal_mul, ite_true]
    rw [mul_assoc, this, mul_comm, Complex.norm_mul_exp_arg_mul_I]

section OneHot
variable (w : α ≃ Idx α) (hot : ∀ a i, qubits a (w i) = decide (a = i))
include hot

/-- In a register with one qubit for each value, one gate turns a flagged `i` into an unflagged `j`. -/
theorem runs_move {i j : α} (hij : i ≠ j) : Runs 1 fun _ => basisMap (Equiv.swap (i, true) (j, false)) := by
  let bits (p : α × Bool) : α ⊕ Unit → Bool := Sum.elim (fun k => decide (p.1 = k)) fun _ => p.2
  have named (f : α × Bool → α × Bool) : Recodes 0 (fun p => bits (f p)) fun p => qubits (f p) :=
    .rename (w.sumCongr (.refl Unit)) fun | _, .inl k => hot _ k | _, .inr k => qubits_bool _ k
  refine Recodes.runs ((((named id).symm.trans (.gate (i := .inl i) (j := .inl j) (k := .inr ()) (by simpa) (by simp) (by simp)
    _ (Equiv.swap (true, false, true) (false, true, false)).injective ?_ ?_)).trans (named _)).mono (by simp))
  · rintro ⟨a, b⟩
    by_cases hi : a = i <;> by_cases hj : a = j <;> cases b <;> simp [bits, Equiv.swap_apply_def, hi, hj, hij, hij.symm]
  · rintro ⟨a, b⟩ (k | k) hi hj hk
    · simp only [bits, Sum.elim_inl, Equiv.swap_apply_def, id, decide_eq_decide]; grind
    · exact (hk rfl).elim

/-- Each step moves the right share of the amplitude from `a₀` to one more value. -/
theorem creates_on (a₀ : α) (s : Finset α) {u : Ket α} (hu : IsState u) (support : ∀ a ∉ s, a ≠ a₀ → u a = 0) :
    Creates (len α + 2 ^ 17 + 2 ^ 19 * s.card) u := by
  induction s using Finset.induction_on generalizing u with
  | empty =>
    have e : u = u a₀ • ket a₀ := funext fun a => by by_cases h : a = a₀ <;> simp [ket_apply, h, support]
    have norm : ‖u a₀‖ = 1 := by rw [← hu.norm₂_eq, congrArg l2Norm e, norm₂_smul, (isState_ket a₀).norm₂_eq, mul_one]
    have phase := (creates_ket false).andThen ((reads_phases fun _ _ => norm).at_blank (qubits_bool false))
    refine (Creates.hide (((creates_ket a₀).tensor phase).congr fun p => ?_) (qubits_bool false)).mono ?_
    · rw [tensor_apply, tensor_apply, mulVec_diagonal, congrFun e p.1, Pi.smul_apply, smul_eq_mul]; ring
    · rw [len_bool]; norm_num
  | insert j s hj ih =>
    have card : ((insert j s).card : ℝ) = s.card + 1 := by simp [hj]
    rcases eq_or_ne a₀ j with rfl | hne
    · exact (ih hu fun a ha h => support a (by simp [ha, h]) h).mono (by linarith)
    obtain ⟨V, r, hV, turn⟩ := exists_turn fun y => if y then u j else u a₀
    let u' : Ket α := fun a => if a = a₀ then r else if a = j then 0 else u a
    have flag : HasCirc (fun a : α => decide (a = a₀)) 0 :=
      (IsProj.hasCirc (IsProj.toBool (IsProj.bit (w a₀) .id))).congr fun a => (hot a a₀).symm
    have step := Runs.andThen (hV.comap flag) (runs_move w hot hne)
    have result : (basisMap (Equiv.swap (a₀, true) (j, false)) * controlled fun a : α => V (decide (a = a₀))) *ᵥ
        tensor u' (ket false) = tensor u (ket false) := by
      have : (controlled fun a : α => V (decide (a = a₀))) *ᵥ tensor u' (ket false) =
          fun p => V (decide (p.1 = a₀)) p.2 false * u' p.1 := funext fun p => by
        rw [controlled_mulVec]; simp [mulVec, dotProduct, ket_apply]
      rw [← mulVec_mulVec, this, basisMap_equiv_mulVec]
      ext ⟨a, b⟩
      by_cases h₀ : a = a₀ <;> by_cases h₁ : a = j <;> cases b <;>
        simp [Equiv.swap_apply_def, u', turn, ket_apply, h₀, h₁, hne, hne.symm]
    have state : IsState u' := by
      have := (step.isIsometry (Classical.arbitrary _)).normSq_mulVec (tensor u' (ket false))
      rw [result] at this
      simpa [IsState, normSq_tensor, hu.normSq_eq] using this.symm
    have := ((ih state fun a ha h => by by_cases h₁ : a = j <;> simp [u', h, h₁, hne.symm, support, ha]).tensor
      (creates_ket false)).andThen step
    rw [result] at this
    exact (this.hide (qubits_bool false)).mono (by rw [len_bool]; push_cast; linarith)

end OneHot

theorem creates_hot [Nonempty ι] {u : Ket (Hot ι)} (hu : IsState u) : Creates (2 ^ 20 * Fintype.card ι) u := by
  have pos : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  refine (creates_on (α := Hot ι) (.refl ι) (fun a i => ?_) (Classical.arbitrary _) Finset.univ hu (by simp)).mono ?_
  · by_cases e : a = i
    · exact (congrArg F2.toBool (ite_eq_left e)).trans (decide_eq_true e).symm
    · exact (congrArg F2.toBool (ite_eq_right e)).trans (decide_eq_false e).symm
  · rw [len_hot, show (Finset.univ : Finset (Hot ι)).card = Fintype.card ι from rfl]; linarith

theorem creates_any [Nonempty ι] {u : Ket (Hot ι)} (hu : IsState u) : Creates (2 ^ 21 * Fintype.card ι) u :=
  (creates_hot hu).mono (by linarith [(Fintype.card ι).cast_nonneg (α := ℝ)])

theorem creates_uniform [Nonempty ι] : Creates (2 ^ 20 * Fintype.card ι) (uniformKet (Hot ι)) :=
  creates_hot isState_uniformKet

end Shared.Quantum
