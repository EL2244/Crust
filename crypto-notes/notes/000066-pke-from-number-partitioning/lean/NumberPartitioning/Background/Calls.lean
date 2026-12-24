import Shared.Quantum.Circuits.Attackers

/-!
# Classical circuits around calls to a quantum circuit

The reduction is built from arbitrary gates on up to three qubits, and is translated into Toffoli and Hadamard gates only at
the very end.
-/

noncomputable section
namespace NumberPartitioning
open Complexity Shared.Quantum

variable {X Y Q A ι : Type} [Fintype ι] {s t u : ℕ}

/-- Ask the questions `ask x`, have each answered by an independent run of `S`, and compute the output from the answers. -/
def withCalls (S : Q → Law A) (ask : X → ι → Q) (finish : X → (ι → A) → Y) (x : X) : Law Y :=
  (Law.pi fun i => S (ask x i)).map (finish x)

variable [Bits X] [Bits Y] [Bits Q] [Bits A]

/-- `f` has a quantum circuit of size `s`, with any gates on up to three qubits. -/
abbrev HasQuantumCirc (f : X → Law Y) (s : ℕ) : Prop := HasQCirc (gatesOn 3) .classical f s

theorem enoughGates : toffoliHadamard ⊆ gatesOn 3 := toffoliHadamard_subset_gatesOn

/-- A Boolean circuit after a quantum circuit, which also sees the original input. -/
theorem hasQuantumCirc_finish {f : X → Law A} {finish : X → A → Y} (hf : HasQuantumCirc f s)
    (h : HasCirc (fun v : X × A => finish v.1 v.2) t) :
    HasQuantumCirc (fun x => (f x).map (finish x)) (s + (9 * t + 4 * len X + 2 * len A + 2 * len Y)) :=
  (hf.bind_withInput enoughGates (h.hasQCirc enoughGates)).mono (by omega)

/-- One round of calls costs the calls, and a constant times the Boolean gates and the lengths of the data. -/
theorem hasQuantumCirc_withCalls [Nonempty A] {S : Q → Law A} {ask : X → ι → Q} {finish : X → (ι → A) → Y}
    (hS : HasQuantumCirc S s) (hask : HasCirc ask t) (hfinish : HasCirc (fun v : X × (ι → A) => finish v.1 v.2) u) :
    HasQuantumCirc (withCalls S ask finish)
      (Fintype.card ι * s + 9 * (t + u + len X + len Y + Fintype.card ι * (len Q + len A))) := by
  refine (hasQuantumCirc_finish ((HasQCirc.piMap enoughGates fun _ : ι => hS).comp enoughGates hask) hfinish).mono ?_
  simp only [len_fun, Nat.mul_add, Nat.mul_left_comm (Fintype.card ι)]
  omega

/-- The same with one more call, whose question depends on the earlier answers. -/
theorem hasQuantumCirc_twoRounds [Nonempty A] {S : Q → Law A} {ask : X → ι → Q} {last : X → (ι → A) → Q}
    {finish : X → (ι → A) → A → Y} {t' : ℕ} (hS : HasQuantumCirc S s) (hask : HasCirc ask t)
    (hlast : HasCirc (fun v : X × (ι → A) => last v.1 v.2) t')
    (hfinish : HasCirc (fun v : (X × (ι → A)) × A => finish v.1.1 v.1.2 v.2) u) :
    HasQuantumCirc (fun x => (Law.pi fun i => S (ask x i)).bind fun answers => (S (last x answers)).map (finish x answers))
      ((Fintype.card ι + 1) * s + 9 * (t + t' + u + len X + len Y + (Fintype.card ι + 1) * (len Q + len A))) := by
  have first := (HasQCirc.piMap enoughGates fun _ : ι => hS).comp enoughGates hask
  have second := hasQuantumCirc_finish (finish := fun v : X × (ι → A) => finish v.1 v.2) (hS.comp enoughGates hlast) hfinish
  refine (first.bind_withInput enoughGates second).mono ?_
  simp only [len_fun, len_prod, Nat.mul_add, Nat.add_mul, Nat.mul_left_comm (Fintype.card ι)]
  omega

end NumberPartitioning
