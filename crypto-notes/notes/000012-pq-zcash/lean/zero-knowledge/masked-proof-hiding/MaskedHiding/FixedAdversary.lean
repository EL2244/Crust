import MaskedHiding.SeededQuantumResults
open Finset Classical
noncomputable section
namespace MaskedHiding
open Reproofs Law Adv
variable {P T Val Rq Rc Out σ : Type}
def fixL (hm : P → Val) : Adv (P ⊕ T) Val Rq Rc Out → Adv (Empty ⊕ T) Val Rq Rc Out
  | .done o => .done o
  | .call (.inl x) k => fixL hm (k (hm x))
  | .call (.inr x) k => .call (.inr x) fun y => fixL hm (k y)
  | .req q k => .req q fun r => fixL hm (k r)

theorem fixL_play (hm : P → Val) (rd : σ → P ⊕ T → Val) (rd' : σ → Empty ⊕ T → Val)
    (h1 : ∀ s x, rd s (.inl x) = hm x) (h2 : ∀ s x, rd s (.inr x) = rd' s (.inr x))
    (O : σ → Rq → Law (Rc × σ)) (A : Adv (P ⊕ T) Val Rq Rc Out) :
    ∀ s, (fixL hm A).playS rd' O s = A.playS rd O s := by
  induction A with
  | done o => intro s; rfl
  | call x k ih => intro s; cases x <;> simp only [fixL, playS, h1, h2, ih]
  | req q k ih => intro s; simp only [fixL, playS, ih]

theorem fixL_bud (hm : P → Val) (C : ℕ) (A : Adv (P ⊕ T) Val Rq Rc Out) :
    (∀ n, A.Reqs n → (fixL hm A).Reqs n) ∧ ∀ c c', c' ≤ c → A.Early C c → (fixL hm A).Early C c' := by
  induction A with
  | done o => exact ⟨fun _ _ => trivial, fun _ _ _ _ => trivial⟩
  | call x k ih =>
    cases x with
    | inl x => exact ⟨fun n h => (ih _).1 n (h _), fun c c' e h => (ih _).2 _ _ (by omega) (h _)⟩
    | inr x => exact ⟨fun n h y => (ih _).1 n (h _), fun c c' e h y => (ih _).2 _ _ (by omega) (h _)⟩
  | req q k ih => exact ⟨fun n h => ⟨h.1, fun r => (ih _).1 _ (h.2 _)⟩,
      fun c c' e h => ⟨e.trans h.1, fun r => (ih _).2 _ _ e (h.2 _)⟩⟩

theorem bind_fix [Finite P] [Finite T] [Finite Val] [Nonempty Val] (f : (P ⊕ T → Val) → Law Out) :
    (unif _).bind f = (unif (P → Val)).bind fun H0 => (unif (Empty ⊕ T → Val)).bind fun H =>
      f (Sum.elim H0 fun t => H (.inr t)) := by
  let e : (P → Val) × (Empty ⊕ T → Val) ≃ (P ⊕ T → Val) :=
    { toFun := fun p => Sum.elim p.1 fun t => p.2 (.inr t)
      invFun := fun H => (fun p => H (.inl p), Sum.elim Empty.elim fun t => H (.inr t))
      left_inv := fun p => by
        ext x : 2
        · rfl
        · rcases x with x | x
          · exact x.elim
          · rfl
      right_inv := fun H => by funext x; cases x <;> rfl }
  refine ext_E fun g => ?_
  simp only [E_bind]
  rw [← E_unif_equiv e, E_unif_prod]; rfl
end MaskedHiding
