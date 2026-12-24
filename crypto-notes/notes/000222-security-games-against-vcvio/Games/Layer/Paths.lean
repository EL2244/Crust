import Games.Layer.Rolls
/-! A program with dice keeps the budgets of each program that no oracle tells from it, since each of its paths has a positive chance. -/
open Sylvanite
namespace Games
variable {Q α σ : Type} {R : Q → Type} {w : Q → ℕ}

noncomputable def counted (w : Q → ℕ) (h : ∀ q, σ → PMF (R q × σ)) (q : Q) (s : σ × ℕ) : PMF (R q × σ × ℕ) :=
  (h q s.1).map fun o => (o.1, o.2, s.2 + w q)

theorem counted_le {c : Comp Q R α} {n} (hc : c.Cost w n) (h : ∀ q, σ → PMF (R q × σ)) (s) :
    ∀ o ∈ (c.run (counted w h) s).support, o.2.2 ≤ s.2 + n := by
  induction hc generalizing s with
  | pure => simp +contextual [Comp.run]
  | sample p k n _ ih => simp only [Comp.run, PMF.mem_support_bind_iff]; rintro o ⟨b, -, m⟩; exact ih b s o m
  | query q k n _ ih =>
    simp only [Comp.run, counted, PMF.bind_map, PMF.mem_support_bind_iff]
    rintro o ⟨b, -, m⟩; exact (ih _ _ o m).trans_eq (add_assoc ..)

/-- Budgets pass to a program with dice. -/
theorem Same.cost [∀ q, Nonempty (R q)] {d : Dice Q R α} {c : Comp Q R α} (e : Same (dice d) c) {n} (hc : c.Cost w n) : (dice d).Cost w n := by
  classical
  suffices ∀ m, (∀ (σ : Type) (h : ∀ q, σ → PMF (R q × σ)) s, ∀ o ∈ ((dice d).run (counted w h) (s, m)).support, o.2.2 ≤ n) →
      m ≤ n ∧ (dice d).Cost w (n - m) from (this 0 fun σ h s o m => (counted_le hc h _ o (e .. ▸ m)).trans_eq (zero_add n)).2
  clear e hc
  induction d with
  | pure a => exact fun m h => ⟨h Unit (fun _ _ => PMF.pure (Classical.arbitrary _, ())) () (a, (), m) (by simp [dice, Comp.run]), .pure _ _⟩
  | unif k f ih =>
    intro m h
    have := fun i => ih i m fun σ g s o m => h σ g s o ((PMF.mem_support_bind_iff ..).2 ⟨i, PMF.mem_support_uniformOfFintype i, m⟩)
    exact ⟨(this 0).1, .sample _ _ _ fun i => (this i).2⟩
  | query q f ih =>
    intro m h
    have := fun r => ih r (m + w q) fun σ g s o ho => by
      let g' : ∀ x, Option σ → PMF (R x × Option σ)
        | x, none => PMF.pure (if e : q = x then e ▸ r else Classical.arbitrary _, some s)
        | x, some t => (g x t).map (Prod.map id some)
      refine h _ g' none (o.1, some o.2.1, o.2.2) ?_
      simp only [dice, Comp.run, counted, g', PMF.pure_map, PMF.pure_bind, dif_pos]
      have e := run_map (Prod.map some id) (counted w g) (counted w g') (fun _ _ => by simp [counted, g', PMF.map_comp, Function.comp_def]) (dice (f r)) (s, m + w q)
      exact (congrArg PMF.support e).subset ((PMF.mem_support_map_iff ..).2 ⟨o, ho, rfl⟩)
    have le := (this (Classical.arbitrary _)).1
    exact ⟨by omega, cost_query.2 ⟨by omega, fun r => Nat.sub_sub .. ▸ (this r).2⟩⟩

end Games
