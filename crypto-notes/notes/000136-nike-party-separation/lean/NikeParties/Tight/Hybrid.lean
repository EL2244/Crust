import NikeParties.Basic.Efficient

/-! # Computational indistinguishability relative to an oracle, and the hybrid argument -/

noncomputable section

namespace NikeParties.Tight

open Complexity
open Cryptography (Negligible)

variable {X Y : Type} [Coded X] [Coded Y] {O : Oracle} {u : Uniformity}

/-- Every efficient test accepts `μ n` and `ν n` with nearly the same probability. -/
def Indistinguishable (O : Oracle) (u : Uniformity) (μ ν : ℕ → Law X) : Prop :=
  ∀ D : ℕ → X → Law Bool, PPT O u D →
    Negligible fun n => ((μ n).bind (D n)).pr (· = true) - ((ν n).bind (D n)).pr (· = true)

/-- An efficient algorithm draws from `μ n`. -/
abbrev Samplable (O : Oracle) (u : Uniformity) (μ : ℕ → Law X) : Prop := PPT O u fun n (_ : Unit) => μ n

namespace Indistinguishable

variable {μ ν ξ : ℕ → Law X}

theorem of_close {ε : ℕ → ℝ} (small : Negligible ε) (h : ∀ n, Close (ε n) (μ n) (ν n)) : Indistinguishable O u μ ν :=
  fun D _ => small.of_le (.of_forall fun n => (h n).bind_left (D n) _)

theorem trans (h : Indistinguishable O u μ ν) (h' : Indistinguishable O u ν ξ) : Indistinguishable O u μ ξ :=
  fun D hD => by simpa only [sub_add_sub_cancel] using (h D hD).add (h' D hD)

/-- Efficient processing can be made part of the test. -/
theorem bind [Data Y] {f : ℕ → X → Law Y} (h : Indistinguishable O u μ ν) (hf : PPT O u f) :
    Indistinguishable O u (fun n => (μ n).bind (f n)) fun n => (ν n).bind (f n) :=
  fun _ hD => h _ (hf.bind (hD.pull fun _ (p : X × Y) => p.2))

/-- **The hybrid argument.** Independent copies are replaced one at a time, while the test draws the others. -/
theorem iid [Data X] (h : Indistinguishable O u μ ν) (hμ : Samplable O u μ) (hν : Samplable O u ν) (m : ℕ) :
    Indistinguishable O u (fun n => (μ n).iid (Fin m)) fun n => (ν n).iid (Fin m) := by
  induction m with
  | zero => exact fun D _ => by simpa only [Law.pi_of_isEmpty _ Fin.elim0, sub_self] using Negligible.zero
  | succ m ih =>
    have first := h.bind (((PPT.pi fun _ : Fin m => hμ).pull fun _ (_ : X) => ()).map
      fun _ x rest => (Fin.cons x rest : Fin (m + 1) → X))
    have others := ih.bind ((hν.pull fun _ (_ : Fin m → X) => ()).map
      fun _ rest x => (Fin.cons x rest : Fin (m + 1) → X))
    simp only [Law.map, Law.bind_comm _ (ν _)] at others
    simp only [Law.pi_finCons]
    exact first.trans others

end Indistinguishable

/-! ## The security of a key exchange, in these terms -/

variable {k : ℕ} [NeZero k]

/-- A transcript with the key of the first party. -/
def realSession (P : Protocol k Word) : Law (Transcript k × Word) := P.execution.map fun run => (run.1, run.2 0)

/-- A transcript with an independent uniform key. -/
def idealSession (P : Protocol k Word) (n : ℕ) : Law (Transcript k × Word) :=
  (P.execution.map Prod.fst).prod (randomWord n)

/-- The keys of `m` independent executions of a secure protocol look uniform together. -/
theorem indistinguishable_sessions {M : Model} {P : ℕ → Protocol k Word}
    (efficient : Protocol.IsEfficient O M.parties P) (secure : ∀ D, PPT O M.attackers D → ¬Breaks D P) (m : ℕ) :
    Indistinguishable O M.attackers (fun n => (realSession (P n)).iid (Fin m))
      fun n => (idealSession (P n) n).iid (Fin m) := by
  have one : Indistinguishable O M.attackers (fun n => realSession (P n)) fun n => idealSession (P n) n := fun D hD =>
    (not_not.1 (secure D hD)).of_le <| .of_forall fun n => by
      simp only [realSession, idealSession, Protocol.advantage, Law.prod_bind, Law.map_bind, le_refl]
  have run := efficient.execution.attackers
  have real := run.map fun _ _ run => (run.1, run.2 0)
  have ideal := (run.map fun _ _ run => run.1).prod (.randomWord fun n _ => n)
  exact one.iid real ideal m

end NikeParties.Tight
