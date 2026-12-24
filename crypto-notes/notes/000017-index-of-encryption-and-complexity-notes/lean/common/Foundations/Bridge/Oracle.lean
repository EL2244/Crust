import Foundations.Notions.Tagged
import Foundations.Bridge.Circuit
import Foundations.Prob.Oracle

/-! Proves that an oracle algorithm with an oracle circuit of size S in the sense of `Notions.HasOracleCircuit`
also satisfies `OracleCirc` with size S, by computing the values of all gates. -/

noncomputable section

namespace Pke

variable {ι κ Q R : Type} [Finite ι] [Finite κ] [Finite Q] [Finite R]

/-- Each wire carries an input, a constant, or the value of a previous gate. -/
theorem isProj_wire {α : Type} [Bits α] {s : ℕ} (w : Notions.Wire ι s) {x : α → ι → F2} {g : α → Fin s → F2}
    (hx : IsProj x) (hg : IsProj g) : IsProj fun p => w.val (x p) (g p) := by
  rcases w with i | c | j
  exacts [(IsProj.apply i).comp hx, IsProj.const c, (IsProj.apply j).comp hg]

/-- Computing the values of all gates: an ordinary gate costs one gate, and a query costs one copy of the
circuit for the oracle. -/
theorem oracleCirc_gates {s : ℕ} (C : Notions.OracleCircuit ι Q R s) : OracleCirc (fun O x => C.gates O x) s := by
  intro γ _ O c hO
  have step {s : ℕ} {g : γ × (ι → F2) → Fin s → F2} {b : (γ × (ι → F2)) × (Fin s → F2) → F2}
      (hg : HasCirc g (s * (c + 1))) (hb : HasCirc b (c + 1)) :
      HasCirc (fun p => (Fin.snoc (g p) (b (p, g p)) : Fin (s + 1) → F2)) ((s + 1) * (c + 1)) :=
    (hg.share (hb.share ((IsProj.snoc IsProj.id.fst.snd IsProj.id.snd).hasCirc (s := 0)))).mono
      (Nat.succ_mul _ _).ge
  induction C with
  | nil => exact IsProj.hasCirc fun j => j.1.elim0
  | gate C op a b ih =>
    exact step ih ((IsProj.op op (isProj_wire a IsProj.id.fst.snd IsProj.id.snd)
      (isProj_wire b IsProj.id.fst.snd IsProj.id.snd)).mono (by omega))
  | query C q j ih =>
    exact step ih (((IsProj.apply j).comp_circ (hO.comp_proj (IsProj.id.fst.fst.prodMk
      (IsProj.pi fun i => isProj_wire (q i) IsProj.id.fst.snd IsProj.id.snd)))).mono (by omega))

theorem oracleCirc_of_hasOracleCircuit {A : ((Q → F2) → R → F2) → (ι → F2) → κ → F2} {S : ℕ}
    (h : Notions.HasOracleCircuit A S) : OracleCirc A S := by
  obtain ⟨s, hs, C, out, e⟩ := h
  obtain rfl : A = fun O x k => (out k).val x (C.gates O x) := by
    funext O x k
    exact e O x k
  exact ((oracleCirc_gates C).share
    ((IsProj.pi fun k => isProj_wire (out k) IsProj.id.fst IsProj.id.snd).hasCirc (s := 0))).mono hs

end Pke
