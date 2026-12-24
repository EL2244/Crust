import MainLines.Joined
/-! An honest prover that opens its own key fails (Z1), for every simulator. -/
open Finset BigOperators Classical
namespace TapeTheorems.Witness
open Toy
noncomputable def A6 : Approver S3 L :=
  { A5 with Rc := L.Key, finR := inferInstance, coins := fun k _ _ => (Law.uniform Unit).map fun _ => k, 
            f := fun r _ => (r, false), msg := fun _ _ _ => () }
theorem leak_fails : ¬ ∃ z : S3.Stmt × S3.Port → A6.prover.Chals → (A6.prover.View → ℝ) → ℝ,
    ∀ e ρ g, z (A6.prover.x e, A6.prover.y e) ρ g = (A6.prover.coins e).E fun r => g (A6.prover.view r ρ) := by
  rintro ⟨z, h⟩
  let g : A6.prover.View → ℝ := fun v => ind (v.2 ⟨0, Nat.one_pos⟩ = some ((false, true), false))
  have v : ∀ b, z ((txKeyed, 0), (o3 false).y) (fun _ => false) g = ind (b = true) := fun b =>
    (h ⟨((false, b), (txKeyed, 0), o3 false), rfl⟩ (fun _ => false) g).trans
      ((Law.E_map (Law.uniform Unit) (fun _ => ((false, b) : Bool × Bool)) _).trans (cst _ fun _ => congrArg ind (propext (by
        have c : (A6.prover.view (false, b) fun _ => false).2 ⟨0, Nat.one_pos⟩ = some ((false, b), false) :=
          (show A6.prover.cols (false, b) false ⟨0, Nat.one_pos⟩ = _ from if_pos (mem_singleton.mpr rfl))
        rw [c]
        exact ⟨fun e => (Prod.mk.inj (Prod.mk.inj (Option.some.inj e)).1).2, fun e => e ▸ rfl⟩))))
  have := (v true).symm.trans (v false)
  simp [ind] at this
end TapeTheorems.Witness
