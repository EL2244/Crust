import MaskedHiding.QuantumSeededDefs
import MaskedHiding.QuantumRealIdealDefs
import MaskedHiding.WitnessGameDefs
import Reproof.Expectations
/-! Spare masks: the prover draws one more uniform value e, on which its input may depend in any way that keeps it valid.
The hypotheses of the main theorems pass to the new protocol by averaging over e. -/
open Finset Classical
noncomputable section
namespace MaskedHiding
open Reproofs Law
variable {W Ω Msg Val Nn Sn St Wd J A V Z Rc E : Type} [Finite E] [Nonempty E]

/-- draw e, then run P e -/
def Prover.mix (P : E → Prover Ω Msg Val J A) : Prover (E × Ω) Msg Val J A where
  mask := (unif E).bind fun e => (P e).mask.map fun ω => (e, ω)
  msg ω := (P ω.1).msg ω.2
  col ω := (P ω.1).col ω.2

theorem Prover.mix_E (P : E → Prover Ω Msg Val J A) (f) :
    (Prover.mix P).mask.E f = (unif E).E fun e => (P e).mask.E fun ω => f (e, ω) := by simp only [mix, E_bind, E_map]

theorem Prover.mix_law {α : Type} (P : E → Prover Ω Msg Val J A) {g : E × Ω → α} {μ : Law α}
    (h : ∀ e, (P e).mask.map (fun ω => g (e, ω)) = μ) : (Prover.mix P).mask.map g = μ := ext_E fun f => by
  rw [E_map, mix_E, ← E_const (unif E) (μ.E f)]
  exact E_congr _ fun e => by rw [← h e, E_map]

theorem Prover.mix_view (P : E → Prover Ω Msg Val J A) (l : List Val) {μ : Law (List Msg)}
    (h : ∀ e, (P e).mask.map (fun ω => (P e).view ω l) = μ) : (Prover.mix P).mask.map (fun ω => (Prover.mix P).view ω l) = μ :=
  mix_law P (g := fun ω => (P ω.1).view ω.2 l) h

variable [AddCommGroup A] [AddCommGroup V] (I : Iop W Ω Msg Val Nn Sn St J A V)
/-- An input gives a valid input of I for each value of e.  The simulator's prover does not read e. -/
def Iop.spare (E : Type) [Finite E] [Nonempty E] : Iop (E → W) (E × Ω) Msg Val Nn Sn St J A V :=
  { I with R := fun w => ∀ e, I.R (w e), P := fun w => .mix fun e => I.P (w e), Ps := fun y => .mix fun _ => I.Ps y }

variable {I}
theorem Iop.spare_inP : ∀ {l}, (I.spare E).InP l → I.InP l
  | [], _ => trivial
  | _ :: _, h => ⟨spare_inP h.1, h.2⟩
theorem Iop.spare_plan {y} : ∀ {l}, (I.spare E).Plan y l → I.Plan y l
  | [], _ => trivial
  | _ :: _, h => ⟨spare_plan h.1, h.2⟩

section
variable [Finite A] {m : ℝ}
theorem Iop.spare_cols {P : E → Prover Ω Msg Val J A} (h : ∀ e, I.Cols (P e)) : (I.spare E).Cols (.mix P) :=
  ⟨fun j => Prover.mix_law P fun e => (h e).1 j, fun ω => (h ω.1).2 ω.2⟩
theorem Iop.HypWI.spare (h : I.HypWI m) : (I.spare E).HypWI m :=
  have e0 : E := Classical.arbitrary E
  ⟨h.key, h.salt, fun w r => Iop.spare_cols fun e => h.cols _ (r e), fun w w' l a b p n =>
    (Prover.mix_view (fun e => I.P (w e)) l fun e => h.law _ _ l (a e) (a e0) (Iop.spare_inP p) n).trans
      (Prover.mix_view (fun e => I.P (w' e)) l fun e => h.law _ _ l (b e) (a e0) (Iop.spare_inP p) n).symm⟩
theorem Iop.Hyp.spare (h : I.Hyp m) : (I.spare E).Hyp m :=
  ⟨h.key, h.salt, fun w r => Iop.spare_cols fun e => h.cols _ (r e), fun y r => Iop.spare_cols fun _ => h.cols' y r,
    h.lt, h.num, h.ps, fun w y l a b p q n =>
    (Prover.mix_view (fun e => I.P (w e)) l fun e => h.law _ y l (a e) b (Iop.spare_inP p) (Iop.spare_plan q) n).trans
      (Prover.mix_view (fun _ : E => I.Ps y) l fun _ => rfl).symm⟩
end

variable [LinearOrder Nn] [Fintype J] {K : Hsh Msg Val Nn St Wd J A V Z Rc}
theorem Mass.spare {i δ} (h : Mass I K i δ) : Mass (I.spare E) K i δ := by
  obtain ⟨wd, a, b⟩ := h
  refine ⟨wd, a, fun w cs ms u r p l => ?_⟩
  show Pr (Prover.mix _).mask _ ≤ δ * Pr (Prover.mix _).mask _
  simp only [Pr, Prover.mix_E] at b ⊢
  rw [← E_mul]
  exact E_mono _ fun e => b _ cs ms u (r e) (Iop.spare_inP p) l
theorem MassTop.spare [Finite Val] [Nonempty Val] {δ p} (h : MassTop I K δ p) : MassTop (I.spare E) K δ p :=
  h.imp fun _ h => ⟨h.1, h.2.1.spare, h.2.2⟩
end MaskedHiding

namespace MaskedHiding
open Reproofs Law
/-- The draws for the new protocol are one uniform value more. -/
theorem Cut.spare {Val Nn Sn St X D S E : Type} {W Ω Msg J A V : X → Type} [∀ x, AddCommGroup (A x)] [∀ x, AddCommGroup (V x)]
    [∀ x, Fintype (J x)] [Finite D] [Nonempty D] [Finite S] [Nonempty S] [Finite E] [Nonempty E]
    {I : ∀ x, Iop (W x) (Ω x) (Msg x) Val Nn Sn St (J x) (A x) (V x)} {cut} (h : Cut (D := D × S) I cut) :
    Cut (D := (E × D) × S) (fun x => (I x).spare E)
      fun x d => ((cut x (d.1.2, d.2)).1, (d.1.1, (cut x (d.1.2, d.2)).2.1), (cut x (d.1.2, d.2)).2.2) := fun x w r => ext_E fun f => by
  have k := fun e => congrArg (fun μ => Law.E μ fun c => f (c.1, (e, c.2.1), c.2.2)) (h x _ (r e))
  simp only [E_map, E_bind, E_unif_prod] at k
  simp only [E_map, E_bind, E_unif_prod, k, Iop.spare, Prover.mix_E]
  exact E_comm _ _ _
end MaskedHiding
