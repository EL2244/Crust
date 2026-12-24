import AaronsonAmbainis.KeyAgreement
import AaronsonAmbainis.Simulation

/-!
# Three protocols that meet the hypotheses of Section 10

The oracle is a function `H : X → Y`, queried in the standard way. In each protocol Alice announces a random position `i`, and
the key is `H i`. In the first, both parties look it up. In the second only Bob does, and he sends his register to Alice as
a quantum last message. In the third both do, and the last message is empty. The model gives every outcome the probability
that it should have. Two more protocols test the hypotheses: in one the keys can differ, and in the other the executions have
fewer queries than the circuits.
-/

noncomputable section
namespace AaronsonAmbainis.Example
open Matrix Shared.Quantum
open scoped Kronecker

/-! ## Measuring a whole register -/

/-- The state `|r⟩⟨r|`. -/
def basisState {R : Type} [DecidableEq R] (r : R) : Op R := ketbra (ket r) (ket r)

@[simp] theorem trace_basisState {R : Type} [Fintype R] [DecidableEq R] (r : R) : (basisState r).trace = 1 :=
  (isState_ket r).isDensity.trace_eq_one

section
variable {Ω : ProductSpace} {O : QuantumAccess Ω} {Out : Type} (prepare : O.Query × Unit → O.Query × Unit)
  (next : O.Query × Unit → Procedure O Unit Out)

/-- Measure the register. If the outcome is `r`, set the register to `prepare r` and go on with `next r`. -/
def measureAll : Procedure O Unit Out :=
  let r := (Fintype.equivFin (O.Query × Unit)).symm
  .operate (fun e => ketbra (ket (prepare (r e))) (ket (r e)))
    (by
      rw [Equiv.sum_comp r fun r => (ketbra (ket (prepare r)) (ket r))ᴴ * ketbra (ket (prepare r)) (ket r)]
      simp only [conjTranspose_ketbra, mul_ketbra, ketbra_mulVec, (isState_ket _).braket_self, one_smul]
      ext s s'
      simp [Matrix.sum_apply, ketbra_apply, ket_apply, Matrix.one_apply])
    fun e => next (r e)

theorem run_measureAll (H : Ω) (o : Out) (ρ : Op (O.Query × Unit)) :
    (measureAll prepare next).run H o ρ = ∑ r, ρ r r • (next r).run H o (basisState (prepare r)) := by
  have collapse (r) : conjugate (ketbra (ket (prepare r)) (ket r)) ρ = ρ r r • basisState (prepare r) := by
    rw [conjugate, conjTranspose_ketbra, mul_ketbra, ← mulVec_mulVec, ketbra_mulVec, braket_ket_left, mulVec_ket]
    exact Matrix.ext fun _ _ => mul_assoc _ _ _
  simp only [measureAll, Procedure.run, collapse, (Procedure.hasKraus_run _ _ _).map_smul]
  exact Equiv.sum_comp _ fun r => ρ r r • (next r).run H o (basisState (prepare r))

theorem queries_measureAll_le {q : ℕ} (h : ∀ r, (next r).queries ≤ q) : (measureAll prepare next).queries ≤ q :=
  Finset.sup_le fun _ _ => h _

end

variable {X Y Out OutA OutB : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]

/-! ## Looking up a value -/

/-- Prepare `|i, 0⟩`, make one query of the given kind, measure the answer `y` and return `out y`. -/
def lookUp (isClassical : Bool) (out : Y → Out) (i : X) : Procedure (standardAccess X Y) Unit Out :=
  let readAnswer := measureAll id fun r => .result (out r.1.2)
  measureAll (fun _ => ((i, 0), ())) fun _ => bif isClassical then .classicalQuery fun _ => readAnswer else .query readAnswer

theorem queries_lookUp_le (isClassical : Bool) (out : Y → Out) (i : X) : (lookUp isClassical out i).queries ≤ 1 := by
  have last := queries_measureAll_le (O := standardAccess X Y) (q := 0) id (fun r => .result (out r.1.2))
    fun _ => Nat.le_refl 0
  simp only [lookUp]
  refine queries_measureAll_le (O := standardAccess X Y) _ _ fun _ => ?_
  cases isClassical
  · exact Nat.add_le_add_left last 1
  · exact Nat.add_le_add_left (Finset.sup_le (s := (Finset.univ : Finset X)) fun _ _ => last) 1

theorem run_lookUp [DecidableEq Out] (isClassical : Bool) (out : Y → Out) (i : X) (H : X → Y) (o : Out)
    (ρ : Op ((X × Y) × Unit)) :
    (lookUp isClassical out i).run H o ρ = ρ.trace • if out (H i) = o then basisState ((i, H i), ()) else 0 := by
  have asked : ((standardAccess X Y).oracle H ⊗ₖ (1 : Op Unit)) *ᵥ ket ((i, 0), ()) = ket ((i, H i), ()) := by
    rw [← tensor_ket, kronecker_mulVec_tensor, standardAccess_oracle, standardOracle, basisMap_mulVec_ket, one_mulVec,
      tensor_ket, zero_add]
  have position (j : X) : proj (fun r : (X × Y) × Unit => r.1.1 = j) *ᵥ ket ((i, 0), ()) =
      if i = j then ket ((i, 0), ()) else 0 := by
    funext r
    by_cases h : r = ((i, 0), ()) <;> split_ifs <;> simp_all [proj_mulVec, ket_apply]
  have answer (r : (X × Y) × Unit) :
      (measureAll (O := standardAccess X Y) id fun r => .result (out r.1.2)).run H o (ketbra (ket r) (ket r)) =
        if out r.1.2 = o then basisState r else 0 := by
    rw [run_measureAll, Fintype.sum_eq_single r fun s h => by simp [ketbra_apply, ket_apply, h]]
    by_cases h : out r.1.2 = o <;> simp [ketbra_apply, Procedure.run, h]
  rw [lookUp, run_measureAll, ← Finset.sum_smul]
  refine congrArg (ρ.trace • ·) ?_
  cases isClassical
  · rw [Bool.cond_false, Procedure.run, conjugate, basisState, conj_ketbra, asked, answer]
  · rw [Bool.cond_true, Procedure.run, Fintype.sum_eq_single i fun j h => ?_]
    · rw [conjugate, basisState, conj_ketbra, ← mulVec_mulVec, position, ite_eq_left rfl, asked, answer]
    · rw [conjugate, basisState, conj_ketbra, ← mulVec_mulVec, position, ite_eq_right h.symm]
      simp [run_measureAll, ketbra_apply]

/-! ## Announcing a position -/

variable [Nonempty X] (alice : X → Procedure (standardAccess X Y) Unit OutA) (bob : X → Procedure (standardAccess X Y) Unit OutB)

/-- The registers start out uniformly random. Alice measures hers and sends the position `i` that it holds. Then the parties
run `alice i` and `bob i`. -/
abbrev announce : Protocol (standardAccess X Y) OutA OutB where
  WorkA := Unit
  WorkB := Unit
  Message := X
  startA := _
  startA_isDensity := isDensity_maximallyMixed
  startB := _
  startB_isDensity := isDensity_maximallyMixed
  conversation := .aliceSends (measureAll id fun r => .result r.1.1) fun i => .finish (alice i) (bob i)

theorem announce_queries {qA qB : ℕ} (hA : ∀ i, (alice i).queries ≤ qA) (hB : ∀ i, (bob i).queries ≤ qB) :
    ∀ t, (announce alice bob).conversation.aliceQueries t ≤ qA ∧ (announce alice bob).conversation.bobQueries t ≤ qB := by
  have first := Nat.le_zero.1 <|
    queries_measureAll_le (O := standardAccess X Y) id (fun r => .result r.1.1) fun _ => Nat.le_refl 0
  rintro (_ | ⟨i, _ | _⟩) <;> simp [Conversation.aliceQueries, Conversation.bobQueries, first, hA, hB]

/-- The transcript is one position. -/
theorem announce_transcript (H : X → Y) (a : OutA) : ∀ t, (∃ i, t = [i]) ∨ (announce alice bob).aliceState t a H = 0
  | [i] => .inl ⟨i, rfl⟩
  | [] | _ :: _ :: _ => .inr rfl

/-- Each position has probability `1 / |X|`. -/
theorem announce_states (H : X → Y) (i : X) (a : OutA) (b : OutB) :
    ∃ ρ σ : Op ((X × Y) × Unit), ρ.trace = ((Fintype.card X : ℝ)⁻¹ : ℝ) ∧ σ.trace = 1 ∧
      (announce alice bob).aliceState [i] a H = (alice i).run H a ρ ∧
      (announce alice bob).bobState [i] b H = (bob i).run H b σ := by
  refine ⟨_, _, ?_, (announce alice bob).startB_isDensity.trace_eq_one, rfl, rfl⟩
  simp [run_measureAll, Procedure.run, Fintype.sum_prod_type]

/-! ## The protocols -/

variable (X Y)

/-- Both parties look up the key, Alice by a classical query. -/
abbrev bothLookUp : Protocol (standardAccess X Y) (Option Y) (Option Y) := announce (lookUp true some) (lookUp false some)

theorem bothLookUp_prob (H : X → Y) (i : X) (a b : Option Y) :
    (bothLookUp X Y).prob H [i] a b = if some (H i) = a ∧ some (H i) = b then (Fintype.card X : ℝ)⁻¹ else 0 := by
  obtain ⟨ρ, σ, hρ, hσ, alice, bob⟩ := announce_states (lookUp true some) (lookUp false some) H i a b
  rw [Protocol.prob_eq, alice, bob, run_lookUp, run_lookUp, trace_smul, trace_smul, hρ, hσ]
  by_cases ha : some (H i) = a <;> by_cases hb : some (H i) = b <;> simp_all

/-- The hypotheses of all three parts of Theorem 10.1 can be met, by a protocol that never aborts. -/
theorem bothLookUp_hypotheses : (bothLookUp X Y).QueriesAtMost 1 1 ∧ (bothLookUp X Y).KeysNeverDiffer ∧
    (bothLookUp X Y).conversation.AliceQueriesClassically := by
  refine ⟨Protocol.queriesAtMost_of_circuits _ (announce_queries _ _ (queries_lookUp_le _ _) (queries_lookUp_le _ _)),
    fun H t k j differ => ?_, fun _ => trivial, fun _ _ _ _ => trivial⟩
  obtain ⟨i, rfl⟩ | zero := announce_transcript (lookUp true some) (lookUp false some) H (some k) t
  · exact (bothLookUp_prob X Y H i _ _).trans (ite_eq_right (by grind))
  · exact (Protocol.prob_eq_zero_iff ..).2 (.inl zero)

/-- The conclusion of Theorem 10.1 demands what it should: an eavesdropper who finds this key must query the position that
Alice announced. -/
theorem bothLookUp_forces_query [Nontrivial Y] {eve : List X → QueryTree (.uniform X Y) Y}
    (finds : (bothLookUp X Y).KeyIsFoundBy eve) (H : X → Y) (i : X) : i ∈ (eve [i]).queried H := by
  have key (H : X → Y) : (eve [i]).eval H = H i := finds H [i] (H i) (H i) <| by
    rw [bothLookUp_prob, ite_eq_left ⟨rfl, rfl⟩]
    exact inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
  obtain ⟨y, other⟩ := exists_ne (H i)
  by_contra unread
  have same := QueryTree.eval_eq_of_mem_leaf (t := eve [i]) (x := H) (z := Function.update H i y)
    fun j hj => Function.update_of_ne (ne_of_mem_of_not_mem hj unread) _ _
  exact other (by simpa using (key _).symm.trans (same.trans (key H)))

/-- The queries are counted: neither party can be said to make none. -/
theorem bothLookUp_makes_queries [Nontrivial Y] :
    ¬(bothLookUp X Y).QueriesAtMost 0 1 ∧ ¬(bothLookUp X Y).QueriesAtMost 1 0 := by
  obtain ⟨-, agree, classically⟩ := bothLookUp_hypotheses X Y
  obtain ⟨i⟩ := ‹Nonempty X›
  have many {qA qB : ℕ} (zero : qA * qB = 0) : ¬(bothLookUp X Y).QueriesAtMost qA qB := fun few => by
    obtain ⟨eve, finds, cost⟩ := eavesdropper_for_classical_alice _ _ Y (bothLookUp X Y) qA qB classically few agree
    have read := Finset.card_pos.2 ⟨i, bothLookUp_forces_query X Y finds 0 i⟩
    have := (eve [i]).card_queried_le (0 : X → Y)
    have := (cost [i] (0 : X → Y)).1
    omega
  exact ⟨many rfl, many rfl⟩

/-- If Bob outputs a fixed key and does not look it up, the keys can differ. -/
theorem bobGuesses_keys_differ [Nontrivial Y] :
    ¬(announce (X := X) (lookUp true some) fun _ => .result (some (0 : Y))).KeysNeverDiffer := fun agree => by
  obtain ⟨i⟩ := ‹Nonempty X›
  obtain ⟨y, other⟩ := exists_ne (0 : Y)
  obtain ⟨ρ, σ, hρ, hσ, alice, bob⟩ :=
    announce_states (lookUp true some) (fun _ : X => .result (some (0 : Y))) (fun _ => y) i (some y) (some 0)
  have zero := agree (fun _ => y) [i] y 0 other
  rw [Protocol.prob_eq, alice, bob, run_lookUp, trace_smul, hρ] at zero
  simp [Procedure.run, hσ] at zero

/-- Alice makes her one query before she speaks if her answer register holds `0`, and afterwards if it does not. -/
abbrev earlyOrLate (i : X) : Protocol (standardAccess X Y) Unit Unit where
  WorkA := Unit
  WorkB := Unit
  Message := Unit
  startA := _
  startA_isDensity := isDensity_maximallyMixed
  startB := _
  startB_isDensity := isDensity_maximallyMixed
  conversation :=
    .aliceSends
      (measureAll id fun r => if r.1.2 = 0 then .query (measureAll (fun _ => ((i, 0), ())) fun _ => .result ()) else .result ())
      fun _ => .finish (measureAll id fun r => if r.1.2 = 0 then .result () else .query (.result ())) (.result ())

/-- The queries are counted in the executions: her circuits contain two queries, and she makes one. -/
theorem earlyOrLate_queries [Nontrivial Y] (i : X) :
    (earlyOrLate X Y i).conversation.aliceQueries [()] = 2 ∧ (earlyOrLate X Y i).QueriesAtMost 1 0 := by
  have counted {Out : Type} (prepare) (next : (X × Y) × Unit → Procedure (standardAccess X Y) Unit Out) (n) :
      (measureAll prepare next).counted n = measureAll prepare fun r => (next r).counted n := rfl
  have queries {Out : Type} (prepare) (next : (X × Y) × Unit → Procedure (standardAccess X Y) Unit Out) (r)
      (one : (next r).queries = 1) (all : ∀ r, (next r).queries ≤ 1) : (measureAll (O := standardAccess X Y) prepare next).queries = 1 := by
    refine le_antisymm (queries_measureAll_le _ _ all) (one.ge.trans ?_)
    exact (congrArg (fun s => (next s).queries) ((Fintype.equivFin _).symm_apply_apply r)).ge.trans <|
      Finset.le_sup (f := fun e => (next ((Fintype.equivFin _).symm e)).queries) (Finset.mem_univ (Fintype.equivFin _ r))
  have none := Nat.le_zero.1 <| queries_measureAll_le (O := standardAccess X Y) (fun _ => ((i, 0), ()))
    (fun _ => .result ()) fun _ => Nat.le_refl 0
  obtain ⟨y, other⟩ := exists_ne (0 : Y)
  constructor
  · rw [Conversation.aliceQueries, Conversation.aliceQueries, queries _ _ ((i, 0), ()), queries _ _ ((i, y), ())]
    · simp [other, Procedure.queries]
    · intro r; split_ifs <;> simp [Procedure.queries]
    · simp [Procedure.queries, none]
    · intro r; split_ifs <;> simp [Procedure.queries, none]
  · rintro H t ⟨⟨⟩, nA⟩ ⟨⟨⟩, nB⟩ possible
    by_contra many
    refine possible.ne' ?_
    rw [Protocol.countedState, Conversation.run_product]
    obtain _ | ⟨⟨⟨⟩, j⟩, _ | _⟩ := t
    · simp [Conversation.counted, Conversation.aliceSide]
    · obtain rfl | hB := eq_or_ne nB 0
      · have hA : 1 < nA := by simpa using many
        have zero : ((earlyOrLate X Y i).conversation.counted 0 0).aliceSide H ((), nA) [((), j)] (earlyOrLate X Y i).startA
            = 0 := by
          simp only [Conversation.counted, Conversation.aliceSide]
          rw [counted _ _ 0, run_measureAll, (Procedure.hasKraus_run _ _ _).map_sum]
          refine Finset.sum_eq_zero fun r _ => ?_
          rw [(Procedure.hasKraus_run _ _ _).map_smul, smul_eq_zero_of_right]
          rw [counted, run_measureAll]
          refine Finset.sum_eq_zero fun s _ => ?_
          by_cases hr : r.1.2 = 0 <;> by_cases hs : s.1.2 = 0 <;> by_cases h0 : 0 = j <;> by_cases h1 : 1 = j <;>
            simp [hr, hs, h0, h1, Procedure.counted, Procedure.run, counted, run_measureAll, basisState, ketbra_apply,
              ket_apply, Matrix.sum_apply] <;> grind
        rw [zero, zero_kronecker, trace_zero, Complex.zero_re]
      · simp [Conversation.counted, Conversation.bobSide, Procedure.counted, Procedure.run, hB.symm]
    · simp [Conversation.counted, Conversation.aliceSide]

/-- Only Bob looks up the key, and leaves it in his register. -/
abbrev bobLooksUp : Protocol (standardAccess X Y) Unit Unit := announce (fun _ => .result ()) (lookUp false fun _ => ())

/-- He then sends his whole register, and Alice measures the answer in it. Having given the key away, he must look it up
once more. -/
abbrev sendRegister : LastMessage (bobLooksUp X Y) Y where
  Register := (X × Y) × Unit
  send _ σ := σ ⊗ₖ (bobLooksUp X Y).startB
  send_isChannel _ := (bobLooksUp X Y).startB_isDensity.isChannel_kronecker
  bobKey
    | [i] => lookUp false id i
    | _ => .result 0
  decode _ k := proj fun r => r.2.1.2 = k
  decode_isPOVM _ := isPOVM_proj _

theorem sendRegister_prob (H : X → Y) (i : X) (a b : Y) :
    (sendRegister X Y).prob id H [i] a b = if H i = a ∧ H i = b then (Fintype.card X : ℝ)⁻¹ else 0 := by
  obtain ⟨ρ, σ, hρ, hσ, alice, bob⟩ := announce_states (fun _ => .result ()) (lookUp false fun _ => ()) H i () ()
  have diagonal : ∑ r, (ρ r r).re = (Fintype.card X : ℝ)⁻¹ := (Complex.re_sum _ _).symm.trans (congrArg Complex.re hρ)
  have message : (sendRegister X Y).message [i] b H = if H i = b then basisState ((i, H i), ()) else 0 := by
    change traceRight (onRight ((lookUp false id i).run H b) (_ ⊗ₖ _)) = _
    rw [(Procedure.hasKraus_run _ _ _).onRight_kronecker, traceRight_kronecker, bob, run_lookUp, run_lookUp, hσ,
      (bobLooksUp X Y).startB_isDensity.trace_eq_one]
    by_cases hb : H i = b <;> simp [hb]
  rw [LastMessage.prob_eq _ _ (transit := id) isChannel_id.hasKraus, alice, message, Procedure.run, ite_eq_left rfl]
  obtain rfl | hb := eq_or_ne (H i) b
  · rw [expectation_proj, Fintype.sum_prod_type_right,
      Fintype.sum_eq_single ((i, H i), ()) fun s h => by simp [basisState, ketbra_apply, ket_apply, h]]
    simp [basisState, ketbra_apply, diagonal]
  · simp [hb]

/-- The hypotheses of Theorem 10.3 can be met. -/
theorem sendRegister_hypotheses :
    (sendRegister X Y).QueriesAtMost 0 2 ∧ ∀ H t a b, a ≠ b → (sendRegister X Y).prob id H t a b = 0 := by
  have before := announce_queries (X := X) (Y := Y) (qA := 0) (fun _ => .result ()) (lookUp false fun _ => ())
    (fun _ => Nat.le_refl 0) (queries_lookUp_le _ _)
  have after : ∀ t, ((sendRegister X Y).bobKey t).queries ≤ 1
    | [i] => queries_lookUp_le _ _ i
    | [] | _ :: _ :: _ => Nat.zero_le 1
  refine ⟨LastMessage.queriesAtMost_of_circuits _ fun t => ⟨(before t).1, Nat.add_le_add (before t).2 (after t)⟩,
    fun H t a b differ => ?_⟩
  obtain ⟨i, rfl⟩ | zero := announce_transcript (fun _ => .result ()) (lookUp false fun _ => ()) H () t
  · exact (sendRegister_prob X Y H i a b).trans (ite_eq_right (by grind))
  · rw [LastMessage.prob_eq _ _ (transit := id) isChannel_id.hasKraus, zero, zero_kronecker, expectation_zero_right]

/-- Alice looks up the key and leaves it in her register. -/
abbrev aliceLooksUp : Protocol (standardAccess X Y) Unit Unit := announce (lookUp false fun _ => ()) fun _ => .result ()

/-- Bob's last message is empty. He looks up the key himself, and Alice measures her own register. -/
abbrev sendNothing : LastMessage (aliceLooksUp X Y) Y where
  Register := Unit
  send _ σ := σ.submatrix (Equiv.uniqueProd _ Unit) (Equiv.uniqueProd _ Unit)
  send_isChannel _ := isChannel_submatrix _
  bobKey
    | [i] => lookUp false id i
    | _ => .result 0
  decode _ k := proj fun r => r.1.1.2 = k
  decode_isPOVM _ := isPOVM_proj _

theorem sendNothing_prob {transit : Op Unit → Op Unit} (kraus : HasKraus transit) (H : X → Y) (i : X) (a b : Y) :
    (sendNothing X Y).prob transit H [i] a b =
      if H i = a ∧ H i = b then (Fintype.card X : ℝ)⁻¹ * (transit 1 () ()).re else 0 := by
  obtain ⟨ρ, σ, hρ, hσ, alice, bob⟩ := announce_states (lookUp false fun _ => ()) (fun _ => .result ()) H i () ()
  have message : (sendNothing X Y).message [i] b H = if H i = b then 1 else 0 := by
    ext ⟨⟩ ⟨⟩
    change ((lookUp false id i).run H b ((aliceLooksUp X Y).bobState [i] () H)).trace = _
    rw [bob, run_lookUp, Procedure.run, ite_eq_left rfl, hσ]
    by_cases hb : H i = b <;> simp [hb]
  rw [LastMessage.prob_eq _ _ kraus, alice, message, run_lookUp, hρ, ite_eq_left rfl]
  obtain rfl | hb := eq_or_ne (H i) b
  · rw [expectation_proj, Fintype.sum_prod_type,
      Fintype.sum_eq_single ((i, H i), ()) fun s h => by simp [basisState, ketbra_apply, ket_apply, h]]
    by_cases ha : H i = a <;> simp [basisState, ketbra_apply, ha]
  · simp [hb, kraus.map_zero]

/-- The hypotheses of Theorem 10.3 can also be met by a protocol in which both parties make a query. -/
theorem sendNothing_hypotheses :
    (sendNothing X Y).QueriesAtMost 1 1 ∧ ∀ H t a b, a ≠ b → (sendNothing X Y).prob id H t a b = 0 := by
  have before := announce_queries (X := X) (Y := Y) (qB := 0) (lookUp false fun _ => ()) (fun _ => .result ())
    (queries_lookUp_le _ _) fun _ => Nat.le_refl 0
  have after : ∀ t, ((sendNothing X Y).bobKey t).queries ≤ 1
    | [i] => queries_lookUp_le _ _ i
    | [] | _ :: _ :: _ => Nat.zero_le 1
  refine ⟨LastMessage.queriesAtMost_of_circuits _ fun t => ⟨(before t).1, Nat.add_le_add (before t).2 (after t)⟩,
    fun H t a b differ => ?_⟩
  obtain ⟨i, rfl⟩ | zero := announce_transcript (lookUp false fun _ => ()) (fun _ => .result ()) H () t
  · exact (sendNothing_prob X Y (transit := id) isChannel_id.hasKraus H i a b).trans (ite_eq_right (by grind))
  · rw [LastMessage.prob_eq _ _ (transit := id) isChannel_id.hasKraus, zero, zero_kronecker, expectation_zero_right]

/-- The conclusion of Theorem 10.3 demands what it should: here the attacker must query the position that Alice announced. -/
theorem sendNothing_forces_query [Nontrivial Y] {eve : List X → QueryTree (.uniform X Y) (Y → Op Unit → Op Unit)}
    (instrument : ∀ t H, IsInstrument ((eve t).eval H))
    (finds : ∀ t H k a b, (sendNothing X Y).prob ((eve t).eval H k) H t a b =
      if a = k ∧ b = k then (sendNothing X Y).prob id H t k k else 0)
    (H : X → Y) (i : X) : i ∈ (eve [i]).queried H := by
  obtain ⟨y, other⟩ := exists_ne (H i)
  by_contra unread
  have same := QueryTree.eval_eq_of_mem_leaf (t := eve [i]) (x := H) (z := Function.update H i y)
    fun j hj => Function.update_of_ne (ne_of_mem_of_not_mem hj unread) _ _
  have right := finds [i] H (H i) (H i) (H i)
  have wrong := finds [i] (Function.update H i y) (H i) y y
  rw [sendNothing_prob X Y ((instrument _ _).hasKraus _), sendNothing_prob X Y (transit := id) isChannel_id.hasKraus]
    at right
  rw [sendNothing_prob X Y ((instrument _ _).hasKraus _), same] at wrong
  simp [other] at right wrong
  simp [wrong] at right

/-- The queries are counted: Alice's before the last message, and Bob's after it. -/
theorem sendNothing_makes_queries [Nontrivial Y] :
    ¬(sendNothing X Y).QueriesAtMost 0 1 ∧ ¬(sendNothing X Y).QueriesAtMost 1 0 := by
  obtain ⟨i⟩ := ‹Nonempty X›
  have many {qA qB : ℕ} (zero : min (qA ^ 2 * qB : ℝ) (qA * qB ^ 2) = 0) : ¬(sendNothing X Y).QueriesAtMost qA qB := fun few => by
    obtain ⟨eve, attack⟩ := quantum_last_message _ _ Y _ (sendNothing X Y) qA qB few (sendNothing_hypotheses X Y).2
    have read := Finset.card_pos.2
      ⟨i, sendNothing_forces_query X Y (fun t H => (attack t H).2.1) (fun t H => (attack t H).2.2) 0 i⟩
    have cost := (attack [i] (0 : X → Y)).1
    rw [zero, mul_zero, Nat.cast_nonpos] at cost
    have := (eve [i]).card_queried_le (0 : X → Y)
    omega
  exact ⟨many (by simp), many (by simp)⟩

end AaronsonAmbainis.Example
