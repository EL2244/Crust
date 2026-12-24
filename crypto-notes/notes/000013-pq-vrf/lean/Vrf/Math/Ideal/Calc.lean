import Vrf.Math.Ideal.Statement
import Common.Laws
/-! # Building computed values -/
noncomputable section
namespace Vrf.Ideal
open Common
variable {W W' : World} {α β : Type}

theorem fixed_bind' {Z : Type} {R : Z → Type} (g : (z : Z) → R z) (p : Prog Z R α) (f : α → Prog Z R β) :
    fixed g (p.bind f) = (fixed g p).bind fun a => fixed g (f a) := by
  induction p with
  | ret a => exact (PMF.pure_bind a fun a => fixed g (f a)).symm
  | draw p k ih => exact (congrArg p.bind (funext ih)).trans (PMF.bind_bind ..).symm
  | ask x k ih => exact ih _
namespace Calc
/-- A value that needs no call. -/
def pure (a : α) : Calc W α := ⟨.ret a, fun _ => a, fun _ => rfl⟩
/-- One call. -/
def ask (z : W.Z) : Calc W (W.R z) := ⟨call z, fun ω => W.g ω z, fun _ => rfl⟩
def bind (c : Calc W α) (f : α → Calc W β) : Calc W β :=
  ⟨c.prog.bind fun a => (f a).prog, fun ω => (f (c.val ω)).val ω, fun ω => by
    rw [fixed_bind', c.runs, PMF.pure_bind, (f _).runs]⟩
def map (f : α → β) (c : Calc W α) : Calc W β := c.bind fun a => pure (f a)
/-- One value for each index, in order. -/
def all : (n : ℕ) → (Fin n → Calc W α) → Calc W (Fin n → α)
  | 0, _ => pure Fin.elim0
  | n + 1, f => (f 0).bind fun a => (all n fun i => f i.succ).map (Fin.cons a)
theorem all_val (n : ℕ) (f : Fin n → Calc W α) (ω : W.Ω) : (all n f).val ω = fun i => (f i).val ω := by
  induction n with
  | zero => exact funext fun i => i.elim0
  | succ n ih =>
    funext i
    show (Fin.cons ((f 0).val ω) ((all n fun i => f i.succ).val ω) : Fin (n + 1) → α) i = _
    rw [ih]; exact Fin.cases rfl (fun _ => rfl) i
end Calc
end Vrf.Ideal
