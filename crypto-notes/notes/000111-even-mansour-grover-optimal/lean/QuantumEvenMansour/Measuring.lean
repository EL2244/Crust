import QuantumEvenMansour.Hierarchy

/-! # Measurements in the middle of a run add nothing

A `Q1Algorithm` measures a fixed function of its registers, and its unitaries see only the latest answer. The most general
attacker applies any operation with a classical outcome before each query, and chooses it, and its last measurement, by
all that it has seen. It is no stronger. This is a test of the definitions, and the main theorems do not use it. -/

noncomputable section
namespace QuantumEvenMansour
open Matrix Finset Shared.Quantum Reduction
open scoped Kronecker ComplexOrder

/-- An algorithm that measures, tosses coins and remembers. -/
structure MeasuringAlgorithm (Q : Type) [Fintype Q] [DecidableEq Q] (C R Ω : Type) [Fintype Ω] : Type 1 where
  Work : Type
  [fintype : Fintype Work]
  [decidableEq : DecidableEq Work]
  queries : ℕ
  start : Ket (Q × Work)
  start_isState : IsState start
  /-- The operation before a query, given the earlier outcomes and answers: one Kraus operator for each outcome. -/
  kraus : List (Ω × Option R) → Ω → Op (Q × Work)
  complete : ∀ seen, ∑ ω, (kraus seen ω)ᴴ * kraus seen ω = 1
  /-- The outcome names a classical question, or asks for a superposition query. -/
  ask : Ω → Option C

attribute [instance] MeasuringAlgorithm.fintype MeasuringAlgorithm.decidableEq

variable {Q C R Ω Hint Out : Type} [Fintype Q] [DecidableEq Q] [Fintype Ω]

namespace MeasuringAlgorithm
variable (A : MeasuringAlgorithm Q C R Ω) (O : Op Q) (answer : C → R)

/-- The outcomes, the latest first, each with the answer to its question. -/
def seen (outcomes : List Ω) : List (Ω × Option R) := outcomes.map fun ω => (ω, (A.ask ω).map answer)

/-- The state after these outcomes. Its squared length is their probability. -/
def state : List Ω → Ket (Q × A.Work)
  | [] => A.start
  | ω :: past => (A.ask ω).elim (O ⊗ₖ (1 : Op A.Work)) (fun _ => 1) *ᵥ A.kraus (A.seen answer past) ω *ᵥ state past

end MeasuringAlgorithm

namespace Instruments
variable {W G : Type} [Fintype W] [DecidableEq W] [Fintype G] [DecidableEq G]

/-- Adds a register that holds `g`. -/
def noting (g : G) : Matrix (Q × W × G) (Q × W) ℂ := basisMap fun z => (z.1, z.2, g)

omit [Fintype G] in
theorem noting_mulVec (g : G) (v : Ket (Q × W)) (p : Q × W × G) :
    (noting g *ᵥ v) p = if p.2.2 = g then v (p.1, p.2.1) else 0 := by
  obtain ⟨a, b, g'⟩ := p
  split_ifs with same
  · obtain rfl : g' = g := same
    exact basisMap_mulVec_image (f := fun z : Q × W => (z.1, z.2, g')) (fun _ _ h => Prod.ext (by simp_all) (by simp_all)) v (a, b)
  · simp [noting, mulVec, dotProduct, basisMap_apply, show g' ≠ g from same]

theorem noting_orthogonal (g g' : G) :
    (noting g)ᴴ * noting g' = if g = g' then (1 : Op (Q × W)) else 0 := by
  ext z z'
  rw [noting, noting, mul_basisMap]
  split_ifs with same <;> simp [basisMap_apply, one_apply, same, Prod.ext_iff, eq_comm]

theorem noting_complete : ∑ g : G, noting g * (noting g : Matrix (Q × W × G) _ ℂ)ᴴ = 1 := by
  ext ⟨a, b, g⟩ ⟨a', b', g'⟩
  simp only [Matrix.sum_apply, mul_apply, noting, conjTranspose_apply, basisMap_apply, one_apply, Fintype.sum_prod_type,
    Prod.ext_iff, ite_and]
  simp [eq_comm, apply_ite (starRingEnd ℂ)]

theorem query_noting (O : Op Q) (g : G) (v : Ket (Q × W)) :
    O ⊗ₖ (1 : Op (W × G)) *ᵥ noting g *ᵥ v = noting g *ᵥ O ⊗ₖ (1 : Op W) *ᵥ v := by
  funext p
  simp only [kronecker_one_mulVec, noting_mulVec]
  split_ifs
  · rfl
  · exact congrFun (mulVec_zero O) p.1

theorem proj_noting (E : G → Prop) [DecidablePred E] (g : G) (v : Ket (Q × W)) :
    proj (fun p : Q × W × G => E p.2.2) *ᵥ noting g *ᵥ v = if E g then noting g *ᵥ v else 0 := by
  funext p
  rw [proj_mulVec, ite_apply, noting_mulVec]
  by_cases same : p.2.2 = g <;> simp [same]

theorem exists_measurement [Fintype Out] (M : G → FinalMeasurement (Q × W) Hint Out) :
    ∃ M' : FinalMeasurement (Q × W × G) Hint Out, ∀ v hint out,
      M'.prob v hint out = ∑ g, (M g).prob ((noting g)ᴴ *ᵥ v) hint out := by
  refine ⟨⟨fun hint out => ∑ g, noting g * (M g).effect hint out * (noting g)ᴴ, fun hint =>
    ⟨fun out => posSemidef_sum _ fun g _ => (((M g).isPOVM hint).posSemidef out).mul_mul_conjTranspose_same _, ?_⟩⟩,
    fun v hint out => ?_⟩
  · rw [sum_comm, ← noting_complete]
    exact sum_congr rfl fun g _ => by rw [← Matrix.sum_mul, ← Matrix.mul_sum, ((M g).isPOVM hint).sum_eq_one, Matrix.mul_one]
  · rw [FinalMeasurement.prob, expectation_sum_left]
    exact sum_congr rfl fun g _ => by
      rw [FinalMeasurement.prob, expectation_ketbra, expectation_ketbra, ← mulVec_mulVec, ← mulVec_mulVec, braket_mulVec_right]

end Instruments
open Instruments

/-- Such an algorithm is matched by a `Q1Algorithm` with as many queries. -/
theorem measuring_not_needed [Fintype C] [Finite R] [Fintype Out] (A : MeasuringAlgorithm Q C R Ω)
    (M : List (Ω × Option R) → FinalMeasurement (Q × A.Work) Hint Out) :
    ∃ (B : Q1Algorithm Q C R) (M' : FinalMeasurement (Q × B.Work) Hint Out), B.queries = A.queries ∧
      ∀ O answer hint out,
        ∑ outcomes : Fin B.queries → Option C, M'.prob (B.state O answer (List.ofFn outcomes)) hint out =
          ∑ outcomes : Fin A.queries → Ω,
            (M (A.seen answer (List.ofFn outcomes))).prob (A.state O answer (List.ofFn outcomes)) hint out := by
  -- The workspace gains a register for the latest outcome and one for what was seen before it.
  obtain ⟨Seen, _, write, read, reads⟩ : ∃ (Seen : Type) (_ : Fintype Seen) (write : List (Ω × Option R) → Seen)
      (read : Seen → List (Ω × Option R)), ∀ l, l.length ≤ A.queries → read (write l) = l :=
    ⟨{l : List (Ω × Option R) | l.length ≤ A.queries}, (List.finite_length_le _ _).fintype,
      fun l => if h : l.length ≤ A.queries then ⟨l, h⟩ else ⟨[], Nat.zero_le _⟩, (·.1), fun l h => by simp only [dite_eq_left h]⟩
  have := Classical.decEq Seen
  have := Classical.decEq Ω
  have := Classical.decEq C
  have := Classical.decEq R
  have written {l l'} (h : l.length ≤ A.queries) (h' : l'.length ≤ A.queries) : write l = write l' ↔ l = l' :=
    ⟨fun same => by rw [← reads l h, same, reads l' h'], congrArg _⟩
  obtain ⟨last⟩ : Nonempty Ω := by
    have := A.start_isState.nonempty
    by_contra empty
    have := not_nonempty_iff.1 empty
    simpa using A.complete []
  let kraus (l : List (Ω × Option R)) (ω : Ω) : Op (Q × A.Work) :=
    if l.length < A.queries then A.kraus l ω else if ω = last then 1 else 0
  let measure (l) : Matrix (Q × A.Work × Ω × Seen) (Q × A.Work) ℂ := ∑ ω, noting (ω, write l) * kraus l ω
  have isometry {l l'} (h : l.length ≤ A.queries) (h' : l'.length ≤ A.queries) :
      (measure l)ᴴ * measure l' = if l = l' then 1 else 0 := by
    simp only [measure, conjTranspose_sum, conjTranspose_mul, Matrix.sum_mul, Matrix.mul_sum, Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc (noting _)ᴴ, noting_orthogonal, Prod.mk.injEq, written h h']
    split_ifs with same
    · subst same
      simp only [and_true, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, kraus]
      split_ifs
      · simpa using A.complete l
      · simp [apply_ite conjTranspose]
    · simp [same]
  have exists_step (y : Option R) : ∃ U, IsUnitary U ∧
      ∀ ω l, l.length < A.queries → U * noting (ω, write l) = measure ((ω, y) :: l) := by
    obtain ⟨U, unitary, moves⟩ := exists_unitary_of_gram_eq
      (K := {x : Ω × List (Ω × Option R) // x.2.length < A.queries} × Q × A.Work)
      (φ := fun k => noting (k.1.1.1, write k.1.1.2) *ᵥ ket k.2) (ψ := fun k => measure ((k.1.1.1, y) :: k.1.1.2) *ᵥ ket k.2)
      (funext₂ fun k k' => by
        simp only [Shared.Quantum.gram, braket_mulVec_left, mulVec_mulVec, noting_orthogonal]
        rw [isometry (l := _ :: _) (l' := _ :: _) k.1.2 k'.1.2]
        simp only [Prod.mk.injEq, written k.1.2.le k'.1.2.le, List.cons.injEq, and_true])
    exact ⟨U, unitary, fun ω l h => ext_ket fun z => (mulVec_mulVec ..).symm.trans (moves (⟨(ω, l), h⟩, z))⟩
  choose U unitary moves using exists_step
  let B : Q1Algorithm Q C R :=
    { Work := A.Work × Ω × Seen
      queries := A.queries
      start := measure [] *ᵥ A.start
      start_isState := IsIsometry.isState_mulVec ((isometry (Nat.zero_le _) (Nat.zero_le _)).trans (ite_eq_left rfl)) A.start_isState
      ask p := A.ask p.2.2.1
      step _ := U
      step_isUnitary _ := unitary }
  obtain ⟨M', measured⟩ := exists_measurement fun g : Ω × Seen => M (read g.2)
  refine ⟨B, M', rfl, fun O answer hint out => ?_⟩
  have length {t} (ωs : Fin t → Ω) : (A.seen answer (List.ofFn ωs)).length = t := by simp [MeasuringAlgorithm.seen]
  have run (t) (ht : t ≤ A.queries) (asked : Fin t → Option C) : B.state O answer (List.ofFn asked) = ∑ ωs : Fin t → Ω,
      if A.ask ∘ ωs = asked then measure (A.seen answer (List.ofFn ωs)) *ᵥ A.state O answer (List.ofFn ωs) else 0 := by
    induction t with
    | zero => simp [Q1Algorithm.state, B, MeasuringAlgorithm.seen, MeasuringAlgorithm.state, eq_iff_true_of_subsingleton]
    | succ t ih =>
      have step (a) (past) : B.state O answer (a :: past) =
          U (a.map answer) *ᵥ a.elim (O ⊗ₖ 1) (fun _ => 1) *ᵥ proj (B.ask · = a) *ᵥ B.state O answer past := by
        cases a <;> simp [Q1Algorithm.state, B]
      have next (a : Option C) (l) (short : l.length < A.queries) (v) :
          U (a.map answer) *ᵥ a.elim (O ⊗ₖ 1) (fun _ => 1) *ᵥ proj (B.ask · = a) *ᵥ measure l *ᵥ v = ∑ ω, if A.ask ω = a then
            measure ((ω, a.map answer) :: l) *ᵥ a.elim (O ⊗ₖ 1) (fun _ => 1) *ᵥ A.kraus l ω *ᵥ v else 0 := by
        have parts : measure l *ᵥ v = ∑ ω, noting (ω, write l) *ᵥ A.kraus l ω *ᵥ v := by
          simp only [measure, sum_mulVec, mulVec_mulVec, kraus, ite_eq_left short]
        simp only [parts, mulVec_sum]
        refine sum_congr rfl fun ω _ => ?_
        rw [proj_noting (fun g : Ω × Seen => A.ask g.1 = a)]
        split_ifs
        · rw [← moves _ ω l short, ← mulVec_mulVec]
          cases a
          exacts [congrArg _ (query_noting O _ _), by simp only [Option.elim, one_mulVec]]
        · simp only [mulVec_zero]
      rw [List.ofFn_succ, step, ih (Nat.le_of_succ_le ht), ← (Fin.consEquiv fun _ : Fin (t + 1) => Ω).sum_comp,
        Fintype.sum_prod_type, sum_comm]
      simp only [mulVec_sum]
      refine sum_congr rfl fun ωs _ => ?_
      have cons (ω) : List.ofFn (Fin.consEquiv (fun _ : Fin (t + 1) => Ω) (ω, ωs)) = ω :: List.ofFn ωs := List.ofFn_succ
      have agrees (ω) : A.ask ∘ Fin.consEquiv (fun _ : Fin (t + 1) => Ω) (ω, ωs) = asked ↔
          A.ask ω = asked 0 ∧ A.ask ∘ ωs = fun i => asked i.succ := by
        simp [funext_iff, Fin.forall_fin_succ]
      simp only [cons, agrees]
      split_ifs with earlier
      · rw [next _ _ ((length ωs).trans_lt ht)]
        refine sum_congr rfl fun ω _ => ?_
        by_cases same : A.ask ω = asked 0
        · rw [ite_eq_left same, ite_eq_left ⟨same, earlier⟩, ← same]
          rfl
        · rw [ite_eq_right same, ite_eq_right fun h => same h.1]
      · simp [earlier]
  have final (ωs : Fin A.queries → Ω) : measure (A.seen answer (List.ofFn ωs)) =
      noting (last, write (A.seen answer (List.ofFn ωs))) := by
    simp only [measure, kraus, length, lt_irrefl, ite_false]
    rw [Fintype.sum_eq_single last fun _ other => by rw [ite_eq_right other, Matrix.mul_zero], ite_eq_left rfl, Matrix.mul_one]
  let mark (ωs : Fin A.queries → Ω) : Ω × Seen := (last, write (A.seen answer (List.ofFn ωs)))
  have injective : Function.Injective mark := fun ωs ωs' same => List.ofFn_injective <| by
    have := congrArg (List.map Prod.fst) ((written (length ωs).le (length ωs').le).1 (Prod.mk.inj same).2)
    simpa [MeasuringAlgorithm.seen, Function.comp_def] using this
  have part (asked : Fin A.queries → Option C) (g) : (noting g)ᴴ *ᵥ B.state O answer (List.ofFn asked) =
      ∑ ωs, if g = mark ωs ∧ A.ask ∘ ωs = asked then A.state O answer (List.ofFn ωs) else 0 := by
    rw [run _ le_rfl, mulVec_sum]
    refine sum_congr rfl fun ωs _ => ?_
    rw [final, apply_ite (_ *ᵥ ·), mulVec_mulVec, noting_orthogonal, mulVec_zero]
    by_cases here : g = mark ωs
    · rw [ite_eq_left here, one_mulVec]
      simp only [here, true_and]
    · rw [ite_eq_right here, zero_mulVec, ite_self, ite_eq_right fun h => here h.1]
  refine (sum_congr rfl fun asked _ => measured _ hint out).trans (sum_comm.trans
    (Fintype.sum_of_injective mark injective _ _ (fun g other => ?_) fun ωs => ?_).symm)
  · refine sum_eq_zero fun asked _ => ?_
    rw [part, sum_eq_zero fun ωs _ => ite_eq_right fun h => other ⟨ωs, h.1.symm⟩, measured_zero]
  · simp only [part, injective.eq_iff, ite_and, sum_ite_eq, mem_univ, ite_true, reads _ (length ωs).le, mark]
    rw [Fintype.sum_eq_single (A.ask ∘ ωs) fun _ other => by rw [ite_eq_right other.symm, measured_zero], ite_eq_left rfl]

/-- Without classical questions, it is matched by a standard query algorithm. This covers the Q2 and full-codebook models. -/
theorem measuring_not_needed_q2 [Fintype Out] (A : MeasuringAlgorithm Q Empty Unit Ω)
    (M : List (Ω × Option Unit) → FinalMeasurement (Q × A.Work) Hint Out) :
    ∃ (B : QueryAlgorithm Q Unit) (M' : FinalMeasurement (Q × B.Work) Hint Out), B.queries = A.queries ∧
      ∀ O hint out, M'.prob (B.state O B.queries) hint out = ∑ outcomes : Fin A.queries → Ω,
        (M (A.seen Empty.elim (List.ofFn outcomes))).prob (A.state O Empty.elim (List.ofFn outcomes)) hint out := by
  obtain ⟨B, M', queries, same⟩ := measuring_not_needed A M
  have silent (a : Option Empty) : a = none := by
    cases a with
    | none => rfl
    | some x => exact x.elim
  refine ⟨⟨B.Work, B.queries, B.start, B.start_isState, (B.step · none), (B.step_isUnitary · none), fun _ => ()⟩, M', queries,
    fun O hint out => Eq.trans ?_ (same O Empty.elim hint out)⟩
  rw [Fintype.sum_eq_single (fun _ => none) fun _ other => (other (funext fun _ => silent _)).elim, List.ofFn_const]
  refine congrArg (M'.prob · hint out) ?_
  change evolve (fun s => B.step s none * O ⊗ₖ (1 : Op B.Work)) B.queries *ᵥ B.start = _
  generalize B.queries = t
  induction t with
  | zero => exact one_mulVec _
  | succ t ih =>
    have all : proj (B.ask · = none) = 1 := by simp [proj, silent (B.ask _)]
    rw [evolve_succ_mulVec, ih, List.replicate_succ, Q1Algorithm.state, List.length_replicate, all, one_mulVec, mulVec_mulVec]

/-- Conversely, a `Q1Algorithm` is such an algorithm. -/
theorem q1_is_measuring [Fintype C] [Fintype Out] (B : Q1Algorithm Q C R) (M' : FinalMeasurement (Q × B.Work) Hint Out) :
    ∃ (A : MeasuringAlgorithm Q C R (Option C)) (M : List (Option C × Option R) → FinalMeasurement (Q × A.Work) Hint Out),
      A.queries = B.queries ∧ ∀ O answer outcomes,
        (M (A.seen answer outcomes)).prob (A.state O answer outcomes) = M'.prob (B.state O answer outcomes) := by
  let due : List (Option C × Option R) → Op (Q × B.Work)
    | [] => 1
    | (_, y) :: past => B.step past.length y
  have unitary : ∀ seen, IsUnitary (due seen)
    | [] => isUnitary_one
    | _ :: _ => B.step_isUnitary _ _
  let A : MeasuringAlgorithm Q C R (Option C) :=
    { Work := B.Work
      queries := B.queries
      start := B.start
      start_isState := B.start_isState
      kraus seen a := proj (B.ask · = a) * due seen
      complete seen := by
        simp only [conjTranspose_mul, conjTranspose_proj, Matrix.mul_assoc, ← Matrix.mul_assoc (proj _), proj_mul_proj, and_self]
        rw [← Matrix.mul_sum, ← Matrix.sum_mul, (isPOVM_proj B.ask).sum_eq_one, Matrix.one_mul, unitary seen]
      ask := id }
  refine ⟨A, fun seen => ⟨_, fun hint => (M'.isPOVM hint).conj (unitary seen)⟩, rfl, fun O answer outcomes => ?_⟩
  have run : due (A.seen answer outcomes) *ᵥ A.state O answer outcomes = B.state O answer outcomes := by
    induction outcomes with
    | nil => exact one_mulVec _
    | cons a past ih =>
      cases a <;> simp only [Q1Algorithm.state, ← ih] <;>
        simp [MeasuringAlgorithm.state, MeasuringAlgorithm.seen, A, due, Matrix.mul_assoc]
  funext hint out
  simp only [FinalMeasurement.prob, expectation_ketbra, ← run]
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← braket_mulVec_left]

end QuantumEvenMansour
