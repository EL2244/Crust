import OneWayToHiding.Memory.AtQuery

/-! # Part (1) of a step: the queries, the mirror and the two ends of the line -/

noncomputable section
namespace OneWayToHiding.Memory
open Matrix Shared.Quantum Function
open scoped Kronecker
variable {a b m h n : ℕ} {A : Attacker a b} (B : Blocks A h n) (code : ClockCode n m)

/-! ## The two mirrors -/

/-- Flip the flag of an active state if `raise` is set, then reflect the qubit *inactive*. -/
def mirror (u : ℝ) (raise : Bool) : Op (Bool × Bool) :=
  of fun y x => if y.2 = xor x.2 (raise && !x.1) then reflection u y.1 x.1 else 0

theorem reflection_zero (v z : Bool) : reflection 0 v z = if v = z then (if z then -1 else 1) else 0 := by
  cases v <;> cases z <;> norm_num [reflection_apply]

theorem mirror_false (u : ℝ) : mirror u false = reflection u ⊗ₖ 1 := by
  ext ⟨v, f⟩ ⟨z, g⟩; simp [mirror, Matrix.one_apply]

theorem mirror_true : mirror 0 true = flagMirror := by
  ext ⟨_ | _, _ | _⟩ ⟨_ | _, _ | _⟩ <;> simp [mirror, flagMirror, controlled_apply, reflection_zero, basisMap_apply]

theorem storedAt_mirror {Q : Type} (u : ℝ) (raise : Bool) (c : Clock) (φ : Bool × Bool → Ket (Q → Bool)) :
    code.storedAt a b c (onQubits (mirror u raise) φ) =
      ∑ x, ∑ v, reflection u v x.1 • held b (code.registers a c (v, xor x.2 (raise && !x.1))) (φ x) := by
  simp only [ClockCode.storedAt, onQubits, held_sum, held_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => (Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun v _ => ?_)
  simp only [mirror, of_apply]
  cases xor x.2 (raise && !x.1) <;> simp

/-! ## One value of the clock -/

section OneClock
variable (O side : Oracle a b) (S : Set (Bits a)) (u : ℝ) (raise : Bool) {c : Clock}

theorem atQuery_held (hc : c ∈ clocks n) (x : Bool × Bool) (ψ : Ket (A.Qubit → Bool)) :
    (atQuery B code u raise).op O side S *ᵥ held b (code.registers a c x) ψ =
      ∑ v, reflection u v x.1 •
        held b (code.registers a c (v, xor x.2 (raise && !x.1))) (proj (Junction.Crucial S (adjacent B c)) *ᵥ ψ) +
      ∑ v, reflection (slopeAt n u false (isStart c)) v x.1 • held b (code.registers a (if x.1 then c else across n c) (v, x.2))
        ((if x.1 then 1 else basisMap (Junction.apply O side (adjacent B c))) *ᵥ
          (1 - proj (Junction.Crucial S (adjacent B c))) *ᵥ ψ) := by
  classical
  rw [← sum_smul_ket ψ]
  induction (Finset.univ : Finset (A.Qubit → Bool)) using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, mulVec_zero, held_zero, smul_zero, Finset.sum_const_zero, add_zero]
  | insert z s hz ih =>
    rw [Finset.sum_insert hz]
    simp only [held_add, held_smul, mulVec_add, mulVec_smul, ih, smul_add, Finset.sum_add_distrib]
    rw [add_add_add_comm, atQuery_ket B code O side S u raise hc]
    congr 1
    simp only [smul_comm (reflection _ _ _) (ψ z), ← Finset.smul_sum, ← smul_add, one_sub_proj, proj_mulVec_ket]
    congr 1
    by_cases crucial : Junction.Crucial S (adjacent B c) z
    · simp [crucial, slopeAt]
    · cases x.1 <;> simp [crucial, basisMap_mulVec_ket, -mulVec_ket]

/-- What stays at the clock `c`. -/
def stays (c : Clock) (φ : Bool × Bool → Ket (A.Qubit → Bool)) : Bool × Bool → Ket (A.Qubit → Bool) :=
  if isStart c then onQubits (mirror √(2 * n + 1) false) φ
  else onQubits (mirror u raise) (fun x => proj (Junction.Crucial S (adjacent B c)) *ᵥ φ x) +
    fun x => if x.1 then -((1 - proj (Junction.Crucial S (adjacent B c))) *ᵥ φ x) else 0

/-- What moves from there across the query. -/
def moves (c : Clock) (φ : Bool × Bool → Ket (A.Qubit → Bool)) : Bool × Bool → Ket (A.Qubit → Bool) := fun x =>
  if isStart c || x.1 then 0
  else basisMap (Junction.apply O side (adjacent B c)) *ᵥ (1 - proj (Junction.Crucial S (adjacent B c))) *ᵥ φ x

theorem proj_crucial_none {Q : Type} [Fintype Q] : proj (Junction.Crucial S (none : Junction a b Q)) = 0 := by
  simp [proj, Junction.Crucial]

theorem atQuery_storedAt (hc : c ∈ clocks n) (φ : Bool × Bool → Ket (A.Qubit → Bool)) :
    (atQuery B code u raise).op O side S *ᵥ code.storedAt a b c φ =
      code.storedAt a b c (stays B S u raise c φ) + code.storedAt a b (across n c) (moves B O side S c φ) := by
  rw [ClockCode.storedAt, mulVec_sum]
  simp only [atQuery_held B code O side S u raise hc]
  cases start : isStart c
  · simp only [stays, start, Bool.false_eq_true, ite_false, code.storedAt_add, storedAt_mirror]
    rw [Finset.sum_add_distrib, add_assoc, ClockCode.storedAt, ClockCode.storedAt]
    refine congrArg _ ((Finset.sum_congr rfl ?_).trans Finset.sum_add_distrib)
    rintro ⟨_ | _, flag⟩ _ <;> simp [slopeAt, reflection_zero, moves, start, held_neg]
  · obtain rfl : c = .startOf 0 := by rcases c with (_ | i) | i <;> first | rfl | cases start
    simp only [stays, start, ite_true, storedAt_mirror]
    rw [ClockCode.storedAt, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by simp [slopeAt, moves, start, adjacent, across, proj_crucial_none, Junction.apply]

end OneClock

/-! ## The whole line -/

def isEnd (n : ℕ) : Clock → Bool
  | .startOf _ => false
  | .endOf i => !decide (i + 1 < n)

def crossQueries (u : ℝ) (raise : Bool) : Program a b (A.Qubit ⊕ Work a b m) :=
  signIf code.short (fun address => isEnd n address.1 && !address.2) A.output ++ atQuery B code u raise

theorem crossQueries_stored (u : ℝ) (raise : Bool) (s : Setting A) (Ψ : WalkState (A.Qubit → Bool)) :
    (crossQueries B code u raise).op s.O s.side s.S *ᵥ code.stored a b Ψ =
      code.stored a b ((B.setting s).crossQueries n (mirror u raise) Ψ) := by
  let signed : WalkState (A.Qubit → Bool) := fun c x => if isEnd n c && !x.1 then signFlip A.output *ᵥ Ψ c x else Ψ c x
  refine code.mulVec_stored pairs_across (fun c => stays B s.S u raise c (signed c)) (fun c => moves B s.O s.side s.S c (signed c))
    (fun c hc => ?_) fun c hc => funext fun x => ?_
  · rw [crossQueries, Program.op_append, ← mulVec_mulVec, ← atQuery_storedAt B code s.O s.side s.S u raise hc]
    congr 1
    simp only [ClockCode.storedAt, mulVec_sum, signIf_held, code.read_short, code.decode_encode c hc, signed]
  -- It remains to compare with the definition of the walk: at the start, on both sides of a query, and at the end.
  have query (i : ℕ) (here there : Bool × Bool → Ket (A.Qubit → Bool)) :
      (B.setting s).atQuery (mirror u raise) i ((B.setting s).O i) here there x =
        onQubits (mirror u raise) (fun x => proj (Junction.Crucial s.S (B.query i)) *ᵥ here x) x +
        (if x.1 then -((1 - proj (Junction.Crucial s.S (B.query i))) *ᵥ here x) else 0) +
        if x.1 then 0 else
          basisMap (Junction.apply s.O s.side (B.query i)) *ᵥ (1 - proj (Junction.Crucial s.S (B.query i))) *ᵥ there x := by
    simp only [BlockSetting.atQuery, Blocks.setting, onQubits, mulVec_sum, mulVec_smul]
    split_ifs
    · rw [mulVec_neg, add_zero]
    · simp only [add_zero, mulVec_mulVec, mul_sub, sub_mul, (Junction.isQuery s.S s.O s.side (B.query i)).2, mul_one, one_mul]
  have back (i : ℕ) : ((B.setting s).O i)ᴴ = (B.setting s).O i :=
    conjTranspose_basisMap_of_involutive (Junction.apply_involutive _ _ _)
  have sign : 1 - 2 • proj (B.setting s).accepting = signFlip A.output := by
    simp only [two_smul, proj, signFlip, Blocks.setting, ← diagonal_one, diagonal_add, diagonal_sub]
    refine congrArg diagonal (funext fun z => ?_)
    by_cases h : z A.output = true <;> simp [h]
  rcases c with (_ | i) | i
  · simp [BlockSetting.crossQueries, stays, moves, isStart, across, signed, isEnd, mirror_false]
  · simp [BlockSetting.crossQueries, query, stays, moves, isStart, across, adjacent, signed, isEnd, startOf_mem_clocks.1 hc]
  · by_cases inside : i + 1 < n
    · simp [BlockSetting.crossQueries, back, query, stays, moves, isStart, across, adjacent, signed, isEnd, inside]
    · simp only [BlockSetting.crossQueries, ite_eq_right inside, sign]
      cases active : x.1 <;>
        simp [stays, moves, isStart, across, adjacent, signed, isEnd, inside, active, proj_crucial_none, Junction.apply, onQubits]

end OneWayToHiding.Memory
