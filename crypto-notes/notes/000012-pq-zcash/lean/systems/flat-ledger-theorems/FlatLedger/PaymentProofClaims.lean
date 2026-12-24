import FlatLedger.ParameterSet
import FlatLedger.ProofSimulation
/-! The statements about the payment proof. They rest on the definitions, the lines (Fit, LineGap, Bad), the masks (Ranges), the honest prover (Hid .. Hon) and the reader (Reader). -/
open Finset BigOperators Classical Polynomial
set_option linter.deprecated false
namespace FlatLedger.PaymentProof
open TapeTheorems

/-- The step on lines (after 2020/654). -/
theorem line_gap_step (F : Type) [Field F] : LineGap F := line_gap

/-- Lemma 2 (bad multipliers); Statements.lean names it bad_multipliers. Its hypothesis LineGap F is proved by line_gap_step. -/
theorem bad_uniform {F J : Type} [Field F] [Fintype F] [Fintype J] (hP : LineGap F) {D : Finset ℕ} {x : ℕ → F} {k A : ℕ}
    (inj : Set.InjOn x D) (half : #D + k ≤ 2 * A) (u0 : ℕ → F) (u : J → ℕ → F) :
    (Law.uniform (J → F)).P (Bad D x k A u0 u) ≤ #D / (Fintype.card F - 1) ∧
    ∀ φ φ' : J → F[X], ∀ T ⊆ D, ∀ T' ⊆ D, A ≤ #T → A ≤ #T' →
      (∀ j, (φ j).degree < k ∧ ∀ p ∈ T, (φ j).eval (x p) = u j p) →
      (∀ j, (φ' j).degree < k ∧ ∀ p ∈ T', (φ' j).eval (x p) = u j p) → φ = φ' :=
  ⟨spaces hP inj half u0 u, fun _ _ _ s _ s' c c' h h' =>
    funext fun j => unique inj half s s' c c' (h j).1 (h' j).1 (h j).2 (h' j).2⟩

variable {k B K F Inst : Type} [Field k] [Field B] [Field K] [Field F] [Algebra k B] [Algebra k K] [Algebra B F]
  [Fintype K] [Fintype F] (P : Par k B K F Inst)

/-- Column knowledge of the payment proof, written out: bad sets that read instance, oracle and prefix only, and the decoder. -/
theorem payment_proof_ck (half : P.Half) : ∃ Bd : Inst → (ℕ → P.Col) → List (P.Chal × P.Msg) → P.Chal → Prop,
    (∀ X f c, c.length < 5 → (Law.uniform P.Chal).P (Bd X f c) ≤ P.ε c.length) ∧
    ∀ X f c, c.length = 5 → Good (Bd X f) c → ∀ G ⊆ range P.ℓ,
      P.ε 5 < (Law.uniform P.Chal).P (fun ρ => P.pos ρ ⊆ G ∧ P.V X c ρ f) →
      P.Rel X (P.Dec c fun p => if p ∈ G then some (f p) else none) :=
  ⟨_, (P.iop half).B_small, (P.iop half).CK⟩

/-- Completeness and the uniform-view property of the payment proof: the simulator's mean simMean reads instance and challenges only. -/
theorem payment_proof_zk [Finite B] (H : P.Hid) {X : Inst} {wt : P.Wit} (rel : P.Rel X wt) (ρ : P.Coins) :
    (∀ ω, H.Hon wt ω → P.Accept X ρ (P.view X ρ ω)) ∧ Finite {ω // H.Hon wt ω} ∧ Nonempty {ω // H.Hon wt ω} ∧
    ∀ [Fintype {ω // H.Hon wt ω}] [Nonempty {ω // H.Hon wt ω}] (g : P.View → ℝ),
      (Law.uniform {ω // H.Hon wt ω}).E (fun ω => g (P.view X ρ ω)) = P.simMean X ρ g := by
  refine ⟨fun _ h => H.complete rel h ρ, inferInstance, H.hon_nonempty rel, fun g => ?_⟩
  have ok := H.acc_ok rel ρ
  let _ := @Fintype.ofFinite _ ok.1
  have := ok.2
  exact Eq.symm ((dif_pos ok).trans (H.uniform_view_form rel ρ g).symm)

/-- The hypotheses hold at the sizes of the payment proof, for any row system. -/
theorem at_size {Inst : Type} (R : Rows Inst) : R.par.Half ∧ Nonempty R.par.Hid := ⟨R.half, ⟨R.hid⟩⟩
end FlatLedger.PaymentProof
#print axioms FlatLedger.PaymentProof.line_gap_step
#print axioms FlatLedger.PaymentProof.bad_uniform
#print axioms FlatLedger.PaymentProof.payment_proof_ck
#print axioms FlatLedger.PaymentProof.payment_proof_zk
#print axioms FlatLedger.PaymentProof.at_size
#print axioms FlatLedger.PaymentProof.Par.iop
#print axioms FlatLedger.PaymentProof.Par.V_iff
#print axioms FlatLedger.PaymentProof.Par.causal
#print axioms FlatLedger.PaymentProof.Rows.errors
#print axioms FlatLedger.PaymentProof.rows_exist
#print axioms FlatLedger.PaymentProof.reader_exists
#print axioms FlatLedger.PaymentProof.reject
#print axioms FlatLedger.PaymentProof.Pull.iop
#print axioms FlatLedger.PaymentProof.Fam.sys
#print axioms FlatLedger.PaymentProof.Fam.simulation
