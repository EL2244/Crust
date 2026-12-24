import CommitFirst.ClosedFrontAdmission
/-! Named first, with bad sets and array chosen before the dump. -/
namespace CommitFirst
open TowerField CompiledCircuits LayoutChecks SampledLists SampledLists.Pt SampledLists.BuiltInstances
open ByteVerifier (Sh clog)
variable {F E : Type} [Field F] [Fintype F] [Field E] [Fintype E] [Algebra (ZMod 2) F] [Algebra (ZMod 2) E] [Algebra F E] [IsScalarTower (ZMod 2) F E]
  {s : Sh} (V : Env F E (Fin 128) s) (a : Ax E s.NI s.CBn)
@[reducible] def fx (s : Sh) (B : DB) : DB := { B with d := { B.d with NI := s.NI, RD := s.RD } }
def Lay (s : Sh) := {p : ByteArray × DB × (ℕ → ℕ × ℕ) × (ℕ → K) // wfF (fx s p.2.1) (2 * (s.mu * s.J)) 4 = true ∧ gwF p.1 (fx s p.2.1).d = true ∧ lkOk (fx s p.2.1) p.2.2.1 = true}
noncomputable def tL := V.t3 (fun p : Lay s => (Ax.fr (B := fx s p.1.2.1) (a := a) p.1.1 (2 * (s.mu * s.J)) p.1.2.2.1 p.1.2.2.2).run) (·.ok) (·.v) (Ws a.nC)
theorem named_all (H : s.Cert) (h1 : 2 * (s.mu * s.J) ≤ 2 ^ s.CBn) : let P := tL V a
    ∃ (bad : _ → _ → Prop) (badE : _ → _ → Prop), (∀ tb, UniformProbability.Pr (bad tb) ≤ s.eps.e0) ∧ (∀ m, UniformProbability.Pr (badE m) ≤ s.eps.eE) ∧ ∀ tb ω mE ωE yE, P.P1.ok ω → P.PE.ok ωE →
      ¬ bad tb ω → ¬ badE mE ωE → ∃ om, ∀ p : Lay s, Holds id (P.mid s.eps (fun g ac got => g → ac → got fun u => u = om ∧
        RelF p.1.1 (fx s p.1.2.1) (2 * (s.mu * s.J)) (vOf (2 * (s.mu * s.J)) p.1.2.2.1 (celOf fun q u' => V.L1.B.e.repr (u q) u')) p.1.2.2.2) p tb ω mE ωE yE) := by
  obtain ⟨t, εp, εg, La, kl, La2, k2, O1, O2, e0, ez⟩ := V.oks H (front := fun p : Lay s => (Ax.fr (B := fx s p.1.2.1) (a := a) p.1.1 (2 * (s.mu * s.J)) p.1.2.2.1 p.1.2.2.2).run) (ck := (·.ok)) (val := (·.v)) (W := Ws a.nC)
  exact T3.named O2 O1 (by rw [V.hK]; exact A_gen V.hF V.hK V.h1.1) e0 ez _ fun p om =>
    (front_sym (B := fx s p.1.2.1) a h1 p.2.1 p.2.2.1 p.2.2.2 p.1.2.2.2 fun q u' => V.L1.B.e.repr (om q) u').1
end CommitFirst
#print axioms CommitFirst.named_all
