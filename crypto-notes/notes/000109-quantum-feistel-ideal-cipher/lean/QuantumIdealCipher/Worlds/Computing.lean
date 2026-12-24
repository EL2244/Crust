import QuantumIdealCipher.Oracles.Soundness.Circuits

/-! # Circuits that make queries but no tests

Such a circuit is classical, and one run of it (`Computes`) means the same on bit strings and on formal sums. So each
of them has to be verified only once. -/

noncomputable section
namespace QuantumIdealCipher.OracleCircuit
open Submodule Matrix Shared.Quantum
variable {σ : Shape} {C W V : Type} [Fintype W] [DecidableEq W] [AddCommGroup V] [Module F2 V]
  {T : OracleCircuit σ C W}

/-- A run of a circuit that makes no tests. -/
inductive Computes (O : Oracle σ V) : OracleCircuit σ C W → (u v : (σ.Request × C) × (σ.Port ⊕ W → V)) → Prop
  | linear (π M u) : Computes O [some (.linear π M)] u (π u.1, act (M u.1) u.2)
  | query (u) : Computes O [none] u (O.ask u)
  | append {T T' u v w} : Computes O T u v → Computes O T' v w → Computes O (T ++ T') u w

theorem Computes.congr {O : Oracle σ V} {u v v'} (h : T.Computes O u v) (eq : v = v') : T.Computes O u v' := eq ▸ h

theorem Computes.cost_eq [Fintype C] {O : Oracle σ V} {u v} (h : T.Computes O u v) (kind : TestKind) :
    T.steps.cost kind = 0 := by
  induction h with
  | linear π M u => exact TestCircuit.cost_linear ..
  | query u => exact TestCircuit.cost_nil kind
  | append _ _ ih ih' =>
    rw [steps, List.filterMap_append, TestCircuit.cost_append]
    exact (congrArg₂ _ ih ih').trans (add_zero _)

/-! ## On formal variables -/

theorem Computes.moves {O : Oracle σ V} {u v} (h : T.Computes O u v) (K : Submodule F2 V) :
    T.Moves O K (.named u) (.named v) := by
  induction h with
  | linear π M u =>
    have le (M) (x : σ.Port ⊕ W → V) : span F2 (Set.range (act M x)) ≤ span F2 (Set.range x) :=
      span_le.2 (Set.range_subset_iff.2 fun _ =>
        combine_mem x (K := span F2 (Set.range x)) (fun i => subset_span ⟨i, rfl⟩) _)
    have same := (le (M u.1) u.2).antisymm (by simpa using le (M u.1)⁻¹ (act (M u.1) u.2))
    refine .steps (T := [.linear π M]) (.run _ _ u) ?_
    rw [Sketch.named, Sketch.named, namedSpan_some, namedSpan_some, same]
  | query u =>
    obtain ⟨⟨⟨back, tag⟩, c⟩, x⟩ := u
    have query := Moves.query (O := O) (K := K) ⟨back, tag, fun a => x (.inl (.inl a))⟩ (fun l => x (.inl (.inr l)))
      (c, fun i => some (x (.inr i)))
    convert query using 1 <;> exact Prod.ext rfl (funext (by rintro ((_ | _) | _) <;> rfl))
  | append _ _ ih ih' => exact ih.append ih'

/-! ## On quantum states -/

variable [Fintype C] [DecidableEq C] {n : ℕ}

theorem op_append (O : Oracle σ (Word n)) (T T' : OracleCircuit σ C W) : op O (T ++ T') = T'.op O * T.op O := by
  induction T with
  | nil => exact (Matrix.mul_one _).symm
  | cons S T ih => cases S <;> simp only [List.cons_append, op, ih, Matrix.mul_assoc]

theorem Computes.mulVec {O : Oracle σ (Word n)} {u v} (h : T.Computes O u v) (ψ) : (T.op O *ᵥ ψ) v = ψ u := by
  induction h generalizing ψ with
  | linear π M u =>
    rw [op, op, Matrix.one_mul]
    exact basisMap_mulVec_image ((Step.linear π M).classical n).injective ψ u
  | query u =>
    rw [op, op, Matrix.one_mul]
    exact basisMap_mulVec_image O.ask_involutive.injective ψ u
  | append _ _ ih ih' => rw [op_append, ← mulVec_mulVec, ih', ih]

/-- Placing any circuit with queries beside other registers leaves those registers alone. -/
theorem actsOn_place {R O C' W' : Type} [Fintype R] [DecidableEq R] [Fintype O] [DecidableEq O] [Fintype C']
    [DecidableEq C'] [Fintype W'] [DecidableEq W'] (p : Placement C W R O C' W') (F : Oracle σ (Word n))
    (r : Registers R O n) :
    ∀ T : OracleCircuit σ C W, ActsOn ((T.place p).op F) (fun u => (p.withPort σ).join (u, r)) (T.op F)
  | [] => .one
  | some S :: T => (actsOn_place p F r T).mul fun ψ u => by rw [Step.op_placeIf, Placement.opIf_mulVec, ite_eq_left rfl]
  | none :: T => by
    refine (actsOn_place p F r T).mul (.perm F.ask_involutive.injective F.ask_involutive.injective ?_)
    rintro ⟨⟨request, c⟩, x⟩
    rw [← Sum.elim_comp_inl_inr x]
    exact (congrArg F.ask (p.withPort_join _ _ (_, _) r)).trans (p.withPort_join _ _ (c, x ∘ .inr) r).symm

end QuantumIdealCipher.OracleCircuit
