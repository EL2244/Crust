import Vrf.Vole.Statement.Explain
import Vrf.Vole.Proof.Val
/-! # The prover and the simulator in parts -/
noncomputable section
namespace Vrf.Vole
open Classical Common Gadget Shape
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z : Type} {V : Z → Type}

theorem same_unif_prod {α β γ : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] {i : Fintype (α × β)}
    (f : α × β → Prog Z V γ) : (sample (unif α) >>= fun a => sample (unif β) >>= fun b => f (a, b)).Same
      (sample (@unif (α × β) i _) >>= f) := by
  obtain rfl : i = instFintypeProd α β := Subsingleton.elim _ _
  rw [unif_prod]; exact Prog.Same.sample_pair _ _ fun a b => f (a, b)
theorem same_draws {γ : Type} (f : S.Draws → Prog Z V γ) : (do
    let fix ← sample (unif S.Fix); let garbled ← sample (unif (S.E → Bits S.Mask)); let hidden ← sample (unif (Fin S.τ → S.Com))
    let α ← sample (unif (Fin S.ln → S.K)); let a ← sample (unif (Fin S.dm → S.K)); let pads ← sample (unif (S.Pad → S.K))
    f (fix, garbled, hidden, α, a, pads)).Same (sample (unif S.Draws) >>= f) := by
  refine .trans (.right _ fun a => .trans (.right _ fun b => .trans (.right _ fun c => .trans (.right _ fun d =>
    same_unif_prod (i := inferInstance) fun y => f (a, b, c, d, y)) (same_unif_prod (i := inferInstance) fun y => f (a, b, c, y)))
    (same_unif_prod (i := inferInstance) fun y => f (a, b, y))) (same_unif_prod (i := inferInstance) fun y => f (a, y))) (same_unif_prod f)
theorem Ops.parts (O : Ops R Z V) : O.Parts := by
  refine ⟨fun x w => ?_, fun F x => ?_⟩
  · simp only [Ops.prove, Ops.upto, bind_assoc, pure_bind, ← bind_pure_comp]
    iterate 13 refine bind_congr fun _ => ?_
    refine bind_congr fun y => ?_
    rcases y with _ | ⟨i, c, o⟩ <;> rfl
  · obtain ⟨s, m0, tell⟩ := x
    refine .right _ fun sent => .right _ fun σ => .right _ fun plan => ?_
    rcases F.found plan with _ | ⟨i, c⟩
    · rfl
    refine .right _ fun o => .trans (.of_eq ?_) (same_draws _)
    iterate 6 refine bind_congr fun _ => ?_
    simp only [Ops.recover, Ops.look, bind_assoc]
    refine bind_congr fun y => ?_
    rcases y with _ | y
    · rfl
    · simp only [bind_assoc, pure_bind]; rfl
end Vrf.Vole
