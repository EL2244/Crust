import Spec.Composition
import Games.N000016.Prog
/-! The operations on programs and the security games of note 000016. -/
open Sylvanite HashToGroup.Game
namespace Games.N000016
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}

/-- `bind` is kept. -/
theorem up_bind (p : Prog Q R α) (f : α → Prog Q R β) : up (p.bind f) = (up p).bind fun a => up (f a) := by
  induction p <;> simp_all [up, Prog.bind, Comp.bind]

/-- `via` is `sim`. -/
theorem up_via (g : ∀ q, σ → Prog Q' R' (R q × σ)) (p : Prog Q R α) (s : σ) :
    up (p.via g s) = (up p).sim (fun q s => up (g q s)) s := by
  induction p generalizing s <;> simp_all [up, Prog.via, Comp.sim, up_bind]

/-- `rename` is `subst` of one query for each query. -/
theorem up_rename (e : Q → Q') (back : ∀ q, R' (e q) → R q) (p : Prog Q R α) :
    up (p.rename e back) = (up p).subst fun q => .query (e q) fun a => .pure (back q a) := by
  induction p <;> simp_all [up, Prog.rename, Comp.subst, Comp.bind]

/-- `Cost` is kept. -/
theorem cost_iff (w : Q → ℕ) (p : Prog Q R α) (n : ℕ) : p.Cost w n ↔ (up p).Cost w n := by
  induction p generalizing n with
  | ret a => exact ⟨fun _ => .pure _ _, fun _ => trivial⟩
  | ask q k ih => simp [up, Prog.Cost, cost_query, ih]
  | rand p k ih => simp [up, Prog.Cost, cost_sample, ih]

variable {C M X Z : Type} {A : C → Type} [DecidableEq M] [Fintype X] [Nonempty X]

/-- Both interfaces of a game, from the oracle. -/
def played (f : X → Z) (B : Adversary A M X) : ∀ q, B.State → Comp M (fun _ => X) (Reply A M Z q × B.State)
  | .inl c, s => up (B.step c s)
  | .inr m, s => .query m fun x => .pure (f x, s)

/-- The chance to win is that of one program in the random oracle model. -/
theorem win_eq (f : X → Z) (G : SecurityGame A M Z) (B : Adversary A M X) :
    win f G B = ((rom (unif _) ((up G).sim (played f B) B.init)).map Prod.fst true).toReal := by
  rw [← rom_eq, run_sim, win, Prog.accept, run_eq, PMF.map_comp, PMF.map_comp]
  congr 4; funext q ⟨s, T⟩
  rcases q with c | m
  · exact congrArg (PMF.map _) (run_eq ..)
  · simp [gameWorld, played, Comp.run, PMF.map_bind, PMF.pure_map]; rfl

end Games.N000016
