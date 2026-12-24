import AdviceCollisions.Amplitudes
import AdviceCollisions.Memory.Reading
import Shared.LinearAlgebra.Loewner

/-!
# From a branch to an algorithm with bounded memory (Step 6 of Section 5.2)

Proposition 5.2 speaks of whole computations, whose steps are isometries. We complete each contraction of a branch to an isometry
that sends one qubit to the environment. That qubit says whether the computation is still on the branch. An entry of the branch is
then an amplitude of the final state: the one in which all these qubits say yes.
-/

noncomputable section
namespace AdviceCollisions.Memory
open Matrix Shared.Quantum CollisionMemory
open scoped Kronecker ComplexOrder
variable {K Q M X Y Work In Out : Type} [Fintype Q] [DecidableEq Q] [Fintype M] [DecidableEq M] [Fintype X] [Fintype In]
  [Fintype Out] {D t : ℕ}

/-- All the queries of a branch can be made with the same workspace. -/
theorem Fits.exists_steps {O : K → Op Q} {E : K → Matrix (Q × Fin D) In ℂ} (h : Fits O D t E) :
    ∃ (first : Matrix (Q × Fin D) In ℂ) (C : ℕ → Op (Q × Fin D)), first.opNorm ≤ 1 ∧ (∀ s, (C s).opNorm ≤ 1) ∧
      ∀ k, E k = evolve (fun s => C s * O k ⊗ₖ (1 : Op (Fin D))) t * first := by
  induction t generalizing In with
  | zero =>
    obtain ⟨first, hfirst, eq⟩ := h.exists_const
    exact ⟨first, fun _ => 1, hfirst, fun _ => opNorm_one_le, fun k => by rw [eq, evolve_zero, Matrix.one_mul]⟩
  | succ t ih =>
    obtain ⟨first, rest, hfirst, later, eq⟩ := h.exists_first le_rfl
    obtain ⟨second, C, hsecond, hC, eq'⟩ := ih later
    refine ⟨first, fun | 0 => second | s + 1 => C s, hfirst, fun | 0 => hsecond | s + 1 => hC s, fun k => ?_⟩
    rw [eq, eq', Nat.add_comm t 1, evolve_add]
    simp only [Nat.add_comm 1, evolve_succ, evolve_zero, Matrix.mul_one, Matrix.mul_assoc]

/-- A contraction is what an isometry does when a new qubit comes out `true`. -/
theorem exists_dilation {C : Op M} (hC : C.opNorm ≤ 1) :
    ∃ V : Matrix (M × Bool) M ℂ, IsIsometry V ∧ ∀ ψ m, (V *ᵥ ψ) (m, true) = (C *ᵥ ψ) m := by
  have room : (1 - Cᴴ * C).PosSemidef := by
    simpa using Matrix.le_iff.1 ((opNorm_le_iff_conjTranspose_mul_self_le zero_le_one).1 hC)
  obtain ⟨R, hR⟩ := posSemidef_iff_eq_conjTranspose_mul_self.1 room
  have total : Cᴴ * C + Rᴴ * R = 1 := by rw [← hR, add_sub_cancel]
  refine ⟨of fun p a => (if p.2 then C else R) p.1 a, Eq.trans ?_ total, fun _ _ => rfl⟩
  ext a b
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_add_distrib]

/-- An entry of a product of queries and contractions on the register `M` is an amplitude of an algorithm with the memory `M`. -/
theorem isAmplitude_evolve (query : Query X Y M) {first : Op M} {C : ℕ → Op M} (hfirst : first.opNorm ≤ 1)
    (hC : ∀ s, (C s).opNorm ≤ 1) (t : ℕ) (a b : M) :
    IsAmplitude t (Fintype.card M) fun f => (evolve (fun s => C s * query.op f) t * first) a b := by
  choose step isometry kept using fun s => exists_dilation (hC s)
  obtain ⟨V, hV, start⟩ := exists_dilation hfirst
  let A : Computation X Y := ⟨M, Bool, V *ᵥ ket b, hV.isState_mulVec (isState_ket b), fun _ => query, step, isometry⟩
  have on_branch (f : X → Y) (m : M) :
      A.state t f (m, fun _ => true) = (evolve (fun s => C s * query.op f) t *ᵥ first *ᵥ ket b) m := by
    induction t generalizing m with
    | zero => rw [evolve_zero, one_mulVec]; exact start _ m
    | succ t ih =>
      rw [evolve_succ_mulVec, ← mulVec_mulVec, ← kept, mulVec_mulVec]
      exact congrArg (fun ψ => ((step t * query.op f) *ᵥ ψ) (m, true)) (funext ih)
  refine ⟨_, inferInstance, A.state t, ket (a, fun _ => true), ⟨A, t, 1, le_rfl, le_rfl, isUnitary_one, ?_⟩, isState_ket _,
    fun f => ?_⟩
  · simp only [one_mulVec]
  · refine Eq.symm ((braket_ket_left _ _).trans ((on_branch f a).trans ?_))
    rw [mulVec_mulVec, mulVec_ket]

variable [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Work] [DecidableEq Work]

/-- Our query is a query in the sense of the paper on memory (note 000095). -/
theorem exists_query :
    ∃ query : Query X Y ((X × Bool × Option Y) × Work), ∀ f, query.op f = inputOracle f ⊗ₖ (1 : Op Work) := by
  have asks (j : X) : (proj fun m : (X × Bool × Option Y) × Work => m.1.1 = j) = diagonal fun m => if m.1.1 = j then 1 else 0 :=
    congrArg diagonal (funext fun _ => by congr)
  refine ⟨⟨fun j => proj fun m => m.1.1 = j, fun _ => isProjection_proj _, ?_, fun _ y => inputOracle (fun _ => y) ⊗ₖ 1,
    fun _ y => (isIsometry_controlled fun _ => isUnitary_answer y).kronecker isUnitary_one, fun j y => ?_⟩, fun f => ?_⟩
  · ext a b
    by_cases same : a = b <;> simp [Matrix.sum_apply, asks, Matrix.one_apply, same]
  · ext a b
    by_cases same : a.1.1 = b.1.1 <;> simp [asks, inputOracle, controlled_apply, same]
  · ext a b
    by_cases same : a.1.1 = b.1.1 <;> simp [Query.op, Matrix.sum_apply, asks, inputOracle, controlled_apply, same]

theorem opNorm_ketbra_le [DecidableEq In] [DecidableEq Out] (a : Out) (b : In) : (ketbra (ket a) (ket b)).opNorm ≤ 1 :=
  opNorm_le_one_iff.2 fun ψ => by
    rw [ketbra_mulVec, norm₂_smul, (isState_ket a).norm₂_eq, mul_one]
    exact (norm_braket_le _ _).trans_eq (by rw [(isState_ket b).norm₂_eq, one_mul])

/-- **Every entry of a branch is an amplitude** of an algorithm whose memory is the query register and the workspace. -/
theorem Fits.isAmplitude [Nonempty X] {E : (X → Y) → Matrix Out In ℂ} (h : Fits inputOracle D t E) (pos : 0 < D) (a : Out)
    (b : In) : IsAmplitude t (Fintype.card (X × Bool × Option Y) * D) fun f => E f a b := by
  classical
  -- Let the branch start and end in a basis state `m` of the memory.
  have m : (X × Bool × Option Y) × Fin D := (Classical.arbitrary _, ⟨0, pos⟩)
  obtain ⟨first, C, hfirst, hC, eq⟩ := ((Fits.const (opNorm_ketbra_le m a)).mul (h.mul_const (opNorm_ketbra_le b m))).exists_steps
  obtain ⟨query, same⟩ := exists_query (X := X) (Y := Y) (Work := Fin D)
  have entry (f : X → Y) : (ketbra (ket m) (ket a) * (E f * ketbra (ket b) (ket m))) m m = E f a b := by
    simp [Matrix.mul_apply, ketbra_apply, ket_apply]
  rw [Nat.zero_add] at eq
  simpa only [same, ← eq, entry, Fintype.card_prod _ (Fin D), Fintype.card_fin] using isAmplitude_evolve query hfirst hC t m m

end AdviceCollisions.Memory
