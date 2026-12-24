import Shared.Complexity.PolyTime.Machine.Turing

/-! # Stack machines that need not clean up

A stack machine that halts in polynomial time computes a polynomial-time function, whatever it leaves on its other stacks. -/

noncomputable section
namespace Bridges
open Complexity Turing TM2 Function

theorem ptime_of_stackMachine {α K Λ σ : Type} {e : α → Complexity.Tree} [Finite K] [DecidableEq K] [Finite Λ]
    [Finite σ] {Γ : K → Type} (M : Λ → Stmt Γ Λ σ) (main : Λ) (init : σ) {k₀ k₁ : K} (inp : Bool → Γ k₀)
    {out : Bool → Γ k₁} (readable : Injective out) {x y : α → List Bool} {T : α → ℕ} (hx : PTime e x) (hT : PBound e T)
    (runs : ∀ a, let c := (next M)^[T a] ⟨some main, init, update (fun _ => []) k₀ ((x a).map inp)⟩
      c.l = none ∧ c.stk k₁ = (y a).map out) : PTime e y := by
  classical
  let _ := Coded.ofFinite K
  let _ := Coded.ofFinite Λ
  let _ := Coded.ofFinite σ
  let G : Set (Σ k, Γ k) := (Set.range fun b => ⟨k₀, inp b⟩) ∪ (Set.range fun b => ⟨k₁, out b⟩) ∪ ⋃ l, pushed (M l)
  have fin : G.Finite :=
    ((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_iUnion fun _ => finite_pushed _)
  obtain ⟨sym, inj⟩ := exists_injOn_tree fin
  let C : Codes G := ⟨sym, inj, fin⟩
  have start : PTree e fun a => C.cfg (⟨some main, init, update (fun _ => []) k₀ ((x a).map inp)⟩ : Cfg Γ Λ σ) := by
    refine (PTime.const _).pair ((PTime.const _).pair (.pi_const
      (Codes.ptree_update (S := fun _ _ => []) (fun _ => .const _) ?_)))
    exact (PTree.recode (code' := fun b => C.sym ⟨_, inp b⟩) Tree.ofBool_injective hx).congr fun _ => by
      simp [Codes.stack, comp_def]
  have run := Codes.ptree_run (C := C) (M := M) (fun l _ h => .inr (Set.mem_iUnion_of_mem l h))
    (fun a => StacksIn.update (fun _ => nofun) fun b hb =>
      let ⟨c, _, eq⟩ := List.mem_map.1 hb
      .inl (.inl ⟨c, congrArg _ eq⟩)) start hT fun a => (runs a).1
  have output : PTree e fun a => .ofList ((y a).map fun b => sym ⟨k₁, out b⟩) :=
    (Codes.ptree_stack run k₁).congr fun a => by
      rw [(runs a).2]
      simp [Codes.stack, comp_def, C]
  exact output.recode (code' := Tree.ofBool) fun b b' h =>
    readable (sigma_mk_injective (inj (.inl (.inr ⟨b, rfl⟩)) (.inl (.inr ⟨b', rfl⟩)) h))

end Bridges
