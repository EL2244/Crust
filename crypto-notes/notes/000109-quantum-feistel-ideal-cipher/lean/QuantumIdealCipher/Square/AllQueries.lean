import QuantumIdealCipher.Square.OneQuery
import QuantumIdealCipher.Hybrid

/-! # All the queries

If each interface of the ideal world mirrors that of the real world, the hybrid argument shows that the two worlds with
compressed oracles cannot be told apart. The distinguisher may record which interface she queried, and the simulator and
the guard may depend on that record. -/

noncomputable section
namespace QuantumIdealCipher
open Matrix Shared.Quantum Joint
set_option synthInstance.maxSize 2048
variable {net : Network} {n : ℕ}

/-! ## Before the first query -/

/-- Neither world has anything in its tables. -/
structure NothingHeld {V : Type} [AddCommGroup V] [Module F2 V] (F : Oracle net.roundShape V) (K : Submodule F2 V) :
    Prop where
  fits : FitsIn F K 0
  real : F.held K = ∅
  rounds : ideal F K = ∅
  ciphers : idealCiphers F K = ∅

theorem Generic.nothingHeld {V : Type} [AddCommGroup V] [Module F2 V] {F : Oracle net.roundShape V} {K : Submodule F2 V}
    (generic : Generic F) (fg : K.FG) (proper : Proper 0 (F.held K)) : NothingHeld F K := by
  have bounds := net.bounds
  have fits := generic.fitsIn fg proper.good proper.size
  rw [Network.capacity, zero_pow (by omega), mul_zero] at fits
  have empty {α : Type} {A : Set α} (finite : A.Finite) (none : A.ncard ≤ 0) : A = ∅ :=
    (Set.ncard_eq_zero finite).1 (Nat.le_zero.1 none)
  have rounds := empty (generic.ideal_finite fg) fits.ideal
  refine ⟨fits, empty (generic.held_finite fg) proper.size, rounds,
    empty (generic.cipher_held_finite ?_) fits.idealCiphers⟩
  rwa [rounds, sup_eq_left.2 (spanOf_le.2 fun _ mem => mem.elim)]

/-- With nothing in the real table, `Ψ` has nothing to do. This is the square in which `Ψ` is one side, the other three
sides do nothing, and there is no query. -/
theorem Joint.Bridge.map_start {J : Joint net} (B : J.Bridge) (symmetric : J.start n ∈ J.symmetricStates n) :
    ‖J.start n - B.Ψ.op n *ᵥ J.start n‖₂ ≤ B.error n := by
  let sq : Square Empty J.Control J.Register := ⟨[], J.check 0, J.check 0, [], B.Ψ.place (besideQuery Empty)⟩
  have nonneg (kind) : 0 ≤ B.small kind := zero_le_one.trans (B.one_le kind)
  have within : sq.Within B.toBudget J.fewCiphers :=
    ⟨check_preserves, nofun, B.check_cost 0, B.check_cost 0, nonneg, fun kind => (nonneg kind).trans (B.small_le kind),
      (TestCircuit.preserves_univ _).costs.mono (Set.subset_univ _) (fun _ h => h)
        fun kind => Square.cost_besideQuery (B.map_cost kind)⟩
  have commutes : sq.Commutes J.Reorderings J.ready := by
    refine Recognizes.commutes recognizes_check (fun _ ready => ready.1) ?_
    intro V _ _ F K x X generic fg proper real
    have nothing := generic.nothingHeld (withWords_fg fg x) proper
    obtain ⟨Y, holds, -, moves⟩ := B.converts.forward (nothing.fits.of_le (Nat.zero_le _)) real B.draws_le
    refine ⟨⟨Y, ?_, ?_⟩, x, _, .refl _, recognizes_check.complete generic (withWords_fg fg x) real proper⟩
    · rw [nothing.real]
      rwa [Contents.IsIdeal, nothing.rounds, nothing.ciphers] at holds
    · simpa [sq, Square.around, TestCircuit.placeIf] using (moves _).besideQuery
  -- Add a query that has no words and only one request.
  let alone (φ : Ket (Registers J.Control J.Register n)) := atRequest (fun p : Registers Unit Empty n × _ => φ p.2) ()
  have length (φ) : ‖alone φ‖₂ = ‖φ‖₂ := by
    have sum := normSq_eq_sum_atRequest fun p : Registers Unit Empty n × _ => φ p.2
    rw [normSq_eq_sum_fst (ι := Registers Unit Empty n)] at sum
    rw [norm₂_eq_sqrt, norm₂_eq_sqrt]
    exact congrArg Real.sqrt (by simpa using sum.symm)
  have checked : (sq.guard.besideQuery Empty).op n *ᵥ alone (J.start n) = alone (J.start n) :=
    (atRequest_guard ..).symm.trans (congrArg alone check_start)
  have mapped : sq.ideal.op n *ᵥ alone (J.start n) = alone (B.Ψ.op n *ᵥ J.start n) := (atRequest_onMemory ..).symm
  have close := commutes.error_le (φ := alone (J.start n)) within (fun _ ready => ready.2)
    (atRequest_mem (G := J.Reorderings) (C₀ := J.ready) (ψ := fun p => J.start n p.2) (fun _ => symmetric) ())
  rw [checked, show (sq.Ψ.place (besideQuery Empty)).op n = 1 from rfl, show sq.real.op n = 1 from rfl, one_mulVec,
    one_mulVec, mapped, length, isState_iff_norm₂.1 isState_start, mul_one] at close
  rwa [norm₂_sub_comm, ← length]

/-! ## Worlds as experiments -/

section Worlds
variable {Z P Z' P' C W Λ : Type} [Fintype Z] [DecidableEq Z] [Fintype P] [DecidableEq P] [Fintype Z'] [DecidableEq Z']
  [Fintype P'] [DecidableEq P'] [Fintype C] [DecidableEq C] [Fintype W] [DecidableEq W]

/-- The experiment that answers a query in the world `w l`, where `l` lists the labels of the earlier queries. -/
def Experiment.ofWorlds (start : Ket (Registers C W n)) (w : List Λ → World Z P Z' P' C W) :
    Experiment (Registers Z P n ⊕ Registers Z' P' n) Λ (Registers C W n) :=
  ⟨start, fun l => eitherCall (callOp n (w l).round) (callOp n (w l).cipher)⟩

theorem Experiment.acceptance_ofWorld (start : Ket (Registers C W n)) (w : World Z P Z' P' C W) (D label) :
    (ofWorlds start fun _ : List Unit => w).acceptance D label = D.probAgainst (w.oracle start) (· = true) :=
  acceptance_eq_probAgainst D (w.oracle start)

theorem Experiment.isValid_ofWorlds {start : Ket (Registers C W n)} (state : IsState start)
    (w : List Λ → World Z P Z' P' C W) : (ofWorlds start w).IsValid :=
  ⟨state, fun l => isUnitary_eitherCall (isUnitary_callOp (w l).round) (isUnitary_callOp (w l).cipher)⟩

theorem Experiment.embeds_ofWorlds {C' W' : Type} [Fintype C'] [DecidableEq C'] [Fintype W'] [DecidableEq W']
    {v : View C W C' W'} {starts fresh start start'} (isometry : IsIsometry (v.fill starts fresh n))
    (same : v.fill starts fresh n *ᵥ start = start') (w : List Λ → World Z P Z' P' C W) :
    (ofWorlds start w).Embeds (v.fill starts fresh n) (ofWorlds start' fun l => (w l).place v.placement) :=
  ⟨isometry, same.symm, fun l => (extendsCall_attach (w l).round _ _).either (extendsCall_attach (w l).cipher _ _)⟩

variable (n Λ) in
/-- The real world, with a compressed oracle of `s` cells for the round functions. -/
abbrev realExperiment (s : ℕ) (request : Z → net.roundShape.Request) :=
  Experiment.ofWorlds (n := n) (serverStart s (ket (default, 0))) fun _ : List Λ => realWorld net s request id

/-- Whatever the distinguisher does, the real world keeps its table shuffled. -/
theorem realExperiment_mem (s : ℕ) (request : Z → net.roundShape.Request) (D label) (l : List Λ) (a) :
    (fun m => (realExperiment n Λ s request).state D label l (a, m)) ∈
      shuffledStates net s n (2 * net.r * l.length) := by
  refine Experiment.state_mem _ D label (fun i => shuffledStates net s n (2 * net.r * i)) ?_ (fun l ψ h q => ?_) l a
  all_goals simp only [Experiment.ofWorlds, Nat.mul_zero, Nat.mul_add_one]
  · exact realStart_mem
  · exact realWorld_mem request id h q

/-- The ideal world, with a compressed oracle of `s` cells for the cipher. After queries with the labels `l`, the
simulator runs the circuits `sim l`. -/
abbrev idealExperiment (s : ℕ) (sim : List Λ → Z → OracleCircuit net.cipherShape C (net.roundShape.Port ⊕ W))
    (start : Ket (OwnRegisters net.cipherShape C W n)) :=
  Experiment.ofWorlds (serverStart s start) fun l => idealWorld s (sim l) id

end Worlds

/-- **The two worlds with compressed oracles are close**, if both interfaces follow the real world from each guard to
the next. A query to a round function gets the label `b`, and a query to the cipher the label `b'`. -/
theorem Joint.Bridge.experiments_close {S : Setting net} (B : S.joint.Bridge) {Z Λ : Type} [Fintype Z] [DecidableEq Z]
    [Fintype Λ] {request : Z → net.roundShape.Request} {sim : List Λ → Z → S.Answer} (D : QueryAlgorithm _ Bool)
    (b b' : Λ) (g : List Λ → Guard S.joint.Control S.joint.Register) (first : g [] = S.joint.check 0)
    (rounds : ∀ l, l.length < D.queries →
      B.Connects (g l) (g (b :: l)) n (S.real request).round (S.ideal (sim l)).round)
    (ciphers : ∀ l, l.length < D.queries →
      B.Connects (g l) (g (b' :: l)) n (S.real request).cipher (S.ideal (sim l)).cipher) :
    |(realExperiment n Λ S.cells request).acceptance D (Sum.elim (fun _ => b) fun _ => b') -
      (idealExperiment S.cipherCells sim (S.storage.start n)).acceptance D (Sum.elim (fun _ => b) fun _ => b')| ≤
      (D.queries + 1) * (B.error n + 2 * √(D.queries + 1) * B.leak n) := by
  have real := Experiment.embeds_ofWorlds (n := n) S.isIsometry_fillReal S.fillReal_start
    fun _ : List Λ => realWorld net S.cells request id
  have ideal := Experiment.embeds_ofWorlds (n := n) S.isIsometry_fillIdeal S.fillIdeal_start
    fun l => idealWorld S.cipherCells (sim l) id
  rw [← real.acceptance_eq, ← ideal.acceptance_eq]
  refine Comparison.close ?_ (B.leak_pos n)
  exact
    { Ψ := B.Ψ.op n
      good l := (g l).op n
      states := S.joint.symmetricStates n
      real_valid := Experiment.isValid_ofWorlds isState_start _
      ideal_valid := Experiment.isValid_ofWorlds isState_start _
      unitary := B.Ψ.isUnitary_op
      projection l := (g l).isProjection_op
      starts_good := first ▸ check_start
      starts_close := B.map_start (S.fillReal_start ▸ S.fillReal_mem realStart_mem)
      inside l a := by
        rw [real.state_eq]
        exact (S.fillReal_mem (realExperiment_mem S.cells request D _ l a) :)
      mirrors c l few :=
        .either (.onlyIf (agrees := b = c) fun same => same ▸ rounds l few)
          (.onlyIf (agrees := b' = c) fun same => same ▸ ciphers l few) }

end QuantumIdealCipher
