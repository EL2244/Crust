import Games.Layer.Coins
/-! Laws of nested handlers and how costs add up. -/
open Sylvanite
namespace Games
variable {α : Type}

theorem eval_sim {Q Q' σ} {R : Q → Type} {R' : Q' → Type} (g : ∀ q, σ → Comp Q' R' (R q × σ)) (F : ∀ q, R' q) (c : Comp Q R α) (s : σ) :
    (c.sim g s).eval F = c.run (fun q s => (g q s).eval F) s := by
  induction c generalizing s <;> simp_all [Comp.sim, Comp.eval, Comp.run, eval_bind]

theorem sim_sim {Q Q' Q'' σ τ} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} (h : ∀ q, σ → Comp Q' R' (R q × σ))
    (h' : ∀ q, τ → Comp Q'' R'' (R' q × τ)) (g : ∀ q, σ → Comp Q'' R'' (R q × σ)) (t : τ)
    (e : ∀ q s, (h q s).sim h' t = (g q s).bind fun o => .pure (o, t)) (c : Comp Q R α) (s : σ) :
    (c.sim h s).sim h' t = (c.sim g s).bind fun o => .pure (o, t) := by
  induction c generalizing s <;> simp_all [Comp.sim, Comp.bind, sim_bind, bind_assoc]

theorem subst_subst {Q Q' Q''} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} (g : ∀ q, Comp Q' R' (R q)) (g' : ∀ q, Comp Q'' R'' (R' q))
    (c : Comp Q R α) : (c.subst g).subst g' = c.subst fun q => (g q).subst g' := by
  induction c <;> simp_all [Comp.subst, subst_bind]

theorem subst_ask {Q} {R : Q → Type} (c : Comp Q R α) : c.subst Comp.ask = c := by
  induction c <;> simp_all [Comp.subst, Comp.ask, Comp.bind]

theorem eval_sim_sim {Q Q' Q'' σ τ} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} (g : ∀ q, σ → Comp Q' R' (R q × σ))
    (h : ∀ q, τ → Comp Q'' R'' (R' q × τ)) (F : ∀ q, R'' q) (c : Comp Q R α) (s t) : ((c.sim g s).sim h t).eval F =
      (c.run (fun q (u : σ × τ) => (((g q u.1).sim h u.2).eval F).map fun o => (o.1.1, o.1.2, o.2)) (s, t)).map fun o => ((o.1, o.2.1), o.2.2) := by
  rw [eval_sim, run_sim]; simp only [eval_sim]

theorem cost_zero {Q} {R : Q → Type} (c : Comp Q R α) : c.Cost (fun _ => 0) 0 := by
  induction c with
  | pure a => exact .pure _ _
  | query q k ih => exact .query (w := fun _ => 0) q k 0 ih
  | sample p k ih => exact .sample _ _ _ ih

theorem cost_bind {Q β} {R : Q → Type} {w : Q → ℕ} {c : Comp Q R α} {f : α → Comp Q R β} {n m} (h : c.Cost w n) (hf : ∀ a, (f a).Cost w m) :
    (c.bind f).Cost w (n + m) := by
  have mono {c : Comp Q R β} {m} (h : c.Cost w m) (n) : c.Cost w (n + m) := by
    induction h with
    | pure a m => exact .pure _ _
    | sample p k m _ ih => exact .sample _ _ _ ih
    | query q k m _ ih => rw [add_left_comm]; exact .query _ _ _ ih
  induction h with
  | pure a n => exact mono (hf a) n
  | sample p k n _ ih => exact .sample _ _ _ ih
  | query q k n _ ih => rw [add_assoc]; exact .query _ _ _ ih

theorem cost_sim {Q Q' σ} {R : Q → Type} {R' : Q' → Type} {w v : Q → ℕ} {w' : Q' → ℕ} {g : ∀ q, σ → Comp Q' R' (R q × σ)} (a : ℕ)
    (hg : ∀ q s, (g q s).Cost w' (w q + a * v q)) {c : Comp Q R α} {n m} (h : c.Cost w n) (h' : c.Cost v m) (s) : (c.sim g s).Cost w' (n + a * m) := by
  induction h generalizing m s with
  | pure a n => exact .pure _ _
  | sample p k n _ ih => exact .sample _ _ _ fun b => ih b (cost_sample.1 h' b) s
  | query q k n _ ih =>
    obtain ⟨le, h'⟩ := cost_query.1 h'
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le le
    rw [show w q + n + a * (v q + m) = w q + a * v q + (n + a * m) by ring]
    exact cost_bind (hg q s) fun o => ih _ (by simpa using h' o.1) _

theorem cost_subst {Q Q'} {R : Q → Type} {R' : Q' → Type} {w : Q → ℕ} {w' : Q' → ℕ} {g : ∀ q, Comp Q' R' (R q)} (hg : ∀ q, (g q).Cost w' (w q))
    {c : Comp Q R α} {n} (h : c.Cost w n) : (c.subst g).Cost w' n := by
  induction h with
  | pure a n => exact .pure _ _
  | sample p k n _ ih => exact .sample _ _ _ ih
  | query q k n _ ih => exact cost_bind (hg q) ih

end Games
