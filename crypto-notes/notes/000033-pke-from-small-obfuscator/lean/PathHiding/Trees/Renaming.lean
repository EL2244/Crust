import PathHiding.Netlists
import PathHiding.Trees.Basic
import Shared.Complexity.PolyTime.Bits.Renaming

/-!
# From tree programs on tuples to circuits on strings

The states of our programs are tuples. Numbering their bits changes nothing, and a program that runs in polynomial time
then has circuits that are written in polynomial time.
-/

noncomputable section
set_option synthInstance.maxSize 4096
namespace PathHiding
open Complexity Cryptography

section
variable {State Out State' Out' : Type} {d : ℕ} (φ : State ≃ State') (ψ : Out ≃ Out')

def TreeProgram.rename (P : TreeProgram State Out) : TreeProgram State' Out' :=
  ⟨fun a b => φ (P.next (φ.symm a) b), fun a => ψ (P.out (φ.symm a))⟩

/-- An encoding of the renamed program, as an encoding of the original one. -/
def Encoding.pullback (E : Encoding State' Out' d) : Encoding State Out d :=
  ⟨E.coins, E.length, fun a => E.enc (φ a), fun e z => ψ.symm (E.read e z)⟩

variable {φ ψ} {P : TreeProgram State Out} {E : Encoding State' Out' d}

theorem TreeProgram.walk_rename (a : State) (p : List F2) : (P.rename φ ψ).walk (φ a) p = φ (P.walk a p) :=
  List.foldl_hom φ fun _ _ => by simp only [rename, Equiv.symm_apply_apply]

theorem TreeProgram.value_rename (a : State) (z : Str d) : (P.rename φ ψ).value (φ a) z = ψ (P.value a z) := by
  rw [value, walk_rename]
  simp only [rename, Equiv.symm_apply_apply, value]

theorem Encoding.Correct.pullback (h : E.Correct (P.rename φ ψ)) : (E.pullback φ ψ).Correct P := fun a ρ z =>
  ψ.symm_apply_eq.2 ((h (φ a) ρ z).trans (TreeProgram.value_rename a z))

theorem Encoding.HidesPath.pullback {S : ℕ} {ε : ℝ} (h : E.HidesPath (P.rename φ ψ) S ε) :
    (E.pullback φ ψ).HidesPath P S ε := fun z a a' ⟨output, siblings⟩ =>
  h z (φ a) (φ a') ⟨by simp only [TreeProgram.value_rename, output], funext fun i =>
    (TreeProgram.walk_rename a _).trans ((congrArg φ (congrFun siblings i)).trans (TreeProgram.walk_rename a' _).symm)⟩

theorem Encoding.HasSize.pullback [Bits State] [Bits Out] [Bits State'] [Bits Out'] {B : ℕ} (h : E.HasSize B)
    (hφ : IsProj φ) (hψ : IsProj ψ.symm) : (E.pullback φ ψ).HasSize B :=
  ⟨h.coins, h.length, h.enc.comp_proj ((hφ.comp IsProj.id.fst).prodMk IsProj.id.snd), hψ.comp_circ h.read⟩

theorem Encoding.HasSize.mono [Bits State'] [Bits Out'] {B B' : ℕ} (h : E.HasSize B) (le : B ≤ B') : E.HasSize B' :=
  ⟨h.coins.trans le, h.length.trans le, h.enc.mono le, h.read.mono le⟩

theorem EncodingCircuits.hasSize {σ m : ℕ} (E : EncodingCircuits σ d m) : E.encoding.HasSize E.size :=
  ⟨show E.coins ≤ _ by unfold size; omega, show E.length ≤ _ by unfold size; omega,
    (E.enc.hasCirc_run.comp_proj (IsProj.id.fst.sumElim IsProj.id.snd)).mono (by unfold size; omega),
    (E.read.hasCirc_run.comp_proj (IsProj.id.fst.sumElim IsProj.id.snd)).mono (by unfold size; omega)⟩

end

variable {α : Type} {e : α → Tree} {State Out : α → Type} [∀ a, Coded (State a)] [∀ a, Coded (Out a)] {d : α → ℕ}

/-- Both rules of the programs run in polynomial time. -/
structure TreeProgram.Computed (e : α → Tree) (P : ∀ a, TreeProgram (State a) (Out a)) : Prop where
  next : PTime (ext e fun a => State a × F2) fun p => (P p.1).next p.2.1 p.2.2
  out : PTime (ext e State) fun p => (P p.1).out p.2

/-- Encoding and reading run in polynomial time. -/
structure Encoding.Computed (e : α → Tree) (E : ∀ a, Encoding (State a) (Out a) (d a)) : Prop where
  coins : PTime e fun a => (E a).coins
  length : PTime e fun a => (E a).length
  enc : PTime (ext e fun a => State a × Str (E a).coins) fun p => (E p.1).enc p.2.1 p.2.2
  read : PTime (ext e fun a => Str (E a).length × Str (d a)) fun p => (E p.1).read p.2.1 p.2.2

@[ptime] theorem ptime_shiftIn {v : ∀ a, Fin (d a) → State a} {b : ∀ a, State a} (hv : PTime e v) (hb : PTime e b) :
    PTime e fun a => shiftIn (v a) (b a) := by
  have := PTime.of_listed_fin hv.listed
  unfold shiftIn
  ptime

@[ptime] theorem ptime_front [∀ a, Zero (State a)] {v : ∀ a, Fin (d a) → State a} (zero : PTime e fun a => (0 : State a))
    (hv : PTime e v) : PTime e fun a => front (v a) := by
  have := PTime.of_listed_fin hv.listed
  unfold front
  ptime

variable {P : ∀ a, TreeProgram (State a) (Out a)}

theorem TreeProgram.Computed.pull {α' : Type} {e' : α' → Tree} (h : Computed e P) (φ : α' → α)
    (hφ : PTree e' fun a => e (φ a)) : Computed e' fun a => P (φ a) :=
  ⟨h.next.pull _ (hφ.ext_map _), h.out.pull _ (hφ.ext_map _)⟩

theorem TreeProgram.Computed.punctured [∀ a, Zero (State a)] [∀ a, Zero (Out a)] (h : Computed e P) (hd : PTime e d)
    (zero : PTime e fun a => (0 : State a)) (zero' : PTime e fun a => (0 : Out a)) :
    Computed e fun a => (P a).punctured (d a) := by
  obtain ⟨next, out⟩ := h
  have : PTime e fun a => (0 : Fin (d a) → State a) := .lam (.fin hd) zero.weaken
  unfold TreeProgram.punctured whole dummy
  constructor <;> ptime

theorem TreeProgram.Computed.exists_circuits [∀ a, Bits (State a)] [∀ a, Coded (Idx (State a))] [∀ a, AddCommGroup (State a)]
    [∀ a, LinearBits (State a)] [∀ a, Bits (Out a)] [∀ a, Coded (Idx (Out a))] (h : Computed e P) (states : PSpace e State)
    {m : α → ℕ} (hm : PTime e m) {ψ : ∀ a, Out a ≃ Str (m a)} (hψ : PTime (ext e Out) fun p => ψ p.1 p.2) (d : α → ℕ) :
    ∃ (C : ∀ a, ProgramCircuits (d a) (m a)) (φ : ∀ a, State a ≃ Str (C a).stateLength),
      PTime e C ∧ URenaming e φ ∧ ∀ a, (C a).program = (P a).rename (φ a) (ψ a) := by
  obtain ⟨σ, φ, hσ, hφ⟩ := states.exists_rename
  obtain ⟨C, hC, next⟩ := exists_netlist (e := e) (fun a (v : Fin (σ a) ⊕ Unit → F2) =>
    φ a ((P a).next ((φ a).symm fun i => v (.inl i)) (v (.inr ())))) (by ptime [hφ.fwd, h.next, hφ.bwd]) (by ptime) (by ptime)
  obtain ⟨D, hD, out⟩ := exists_netlist (e := e) (fun a (v : Str (σ a)) => ψ a ((P a).out ((φ a).symm v)))
    (by ptime [h.out, hφ.bwd]) (by ptime) (by ptime)
  refine ⟨fun a => ⟨σ a, C a, D a⟩, φ, ProgramCircuits.ptime_mk hσ hC hD, hφ, fun a => ?_⟩
  simp only [ProgramCircuits.program, next, out]
  rfl

end PathHiding
