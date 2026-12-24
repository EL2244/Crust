import MaskedHiding.CompiledProverDefs
import MaskedHiding.QuantumSeededLeafDefs
/-! Real and Ideal on true coins for quantum adversaries. -/
open Finset Classical
noncomputable section
namespace MaskedHiding
open Reproofs Law

/-- the top: the step's call has no words (Emp) and the call before it has some -/
def Sep {W Ω Msg Val Nn Sn St Wd J A V Z Rc : Type} [AddCommGroup A] [AddCommGroup V]
    (I : Iop W Ω Msg Val Nn Sn St J A V) (K : Hsh Msg Val Nn St Wd J A V Z Rc) (Emp : Wd → Prop) : Prop :=
  ∀ T d ms o, (ms.length = I.s + 1 → Emp (K.ab T d ms o)) ∧ (ms.length = I.s → ¬ Emp (K.ab T d ms o))

variable {Val Nn Sn St Wd Rc X P0 B : Type} [LinearOrder Nn] {W Ω Msg J A V Z : X → Type}
  [∀ x, AddCommGroup (A x)] [∀ x, AddCommGroup (V x)] [∀ x, Fintype (J x)] [Fintype B]
  (I : ∀ x, Iop (W x) (Ω x) (Msg x) Val Nn Sn St (J x) (A x) (V x))
  (K : (P0 → Val) → ∀ x, Hsh (Msg x) Val Nn St Wd (J x) (A x) (V x) (Z x) Rc)
  [Finite P0] [Finite St] [Finite Wd] [Finite Sn] [Finite Nn] [Finite Val] [Nonempty Val]
/-- chance of output 1 in Real -/
def QReal (𝒜 : QAdv B (Pts P0 St Wd Sn Nn) Val (Rq I) Rc Bool) (ψ : Vec B) : ℝ :=
  (unif _).E fun H => 𝒜.win (fun _ => H) (realO I K H) () ψ
/-- chance of output 1 in Ideal -/
def QIdeal (𝒜 : QAdv B (Pts P0 St Wd Sn Nn) Val (Rq I) Rc Bool) (ψ : Vec B) : ℝ :=
  (unif _).E fun H => 𝒜.win (rdH H) (fun L q => simO I K H L q.1) (fun _ => none) ψ
end MaskedHiding
