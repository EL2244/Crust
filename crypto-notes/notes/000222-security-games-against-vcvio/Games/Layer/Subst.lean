import Games.Layer
/-! Laws of programs, and schemes whose oracle is answered by programs over another oracle. -/
open Sylvanite
namespace Games
variable {Q Q' Q'' M PK SK S α β γ σ τ : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}

theorem bind_assoc (c : Comp Q R α) (f : α → Comp Q R β) (g : β → Comp Q R γ) :
    (c.bind f).bind g = c.bind fun a => (f a).bind g := by induction c <;> simp_all [Comp.bind]
theorem bind_pure (c : Comp Q R α) : c.bind .pure = c := by induction c <;> simp_all [Comp.bind]
theorem sim_bind (h : ∀ q, σ → Comp Q' R' (R q × σ)) (c : Comp Q R α) (f : α → Comp Q R β) (s : σ) :
    (c.bind f).sim h s = (c.sim h s).bind fun o => (f o.1).sim h o.2 := by
  induction c generalizing s <;> simp_all [Comp.bind, Comp.sim, bind_assoc]
theorem subst_bind (g : ∀ q, Comp Q' R' (R q)) (c : Comp Q R α) (f : α → Comp Q R β) :
    (c.bind f).subst g = (c.subst g).bind fun a => (f a).subst g := by
  induction c <;> simp_all [Comp.bind, Comp.subst, bind_assoc]
theorem sim_subst (g : ∀ q, Comp Q' R' (R q)) (h : ∀ q, σ → Comp Q'' R'' (R' q × σ)) (c : Comp Q R α) (s : σ) :
    (c.subst g).sim h s = c.sim (fun q s => (g q).sim h s) s := by
  induction c generalizing s <;> simp_all [Comp.subst, Comp.sim, sim_bind]
theorem subst_sim (h : ∀ q, σ → Comp Q' R' (R q × σ)) (g : ∀ q, Comp Q'' R'' (R' q)) (c : Comp Q R α) (s : σ) :
    (c.sim h s).subst g = c.sim (fun q s => (h q s).subst g) s := by
  induction c generalizing s <;> simp_all [Comp.subst, Comp.sim, subst_bind]
theorem sim_pass (c : Comp Q R α) (s : σ) : c.sim (fun q s => .query q fun r => .pure (r, s)) s = c.bind fun a => .pure (a, s) := by
  induction c <;> simp_all [Comp.sim, Comp.bind]

/-- Handlers whose states correspond under `f`. -/
theorem sim_map (f : σ → τ) (h : ∀ q, σ → Comp Q' R' (R q × σ)) (h' : ∀ q, τ → Comp Q' R' (R q × τ))
    (e : ∀ q s, h' q (f s) = (h q s).bind fun o => .pure (o.1, f o.2)) (c : Comp Q R α) (s : σ) :
    c.sim h' (f s) = (c.sim h s).bind fun o => .pure (o.1, f o.2) := by
  induction c generalizing s <;> simp_all [Comp.sim, Comp.bind, bind_assoc]

theorem run_map (f : σ → τ) (h : ∀ q, σ → PMF (R q × σ)) (h' : ∀ q, τ → PMF (R q × τ))
    (e : ∀ q s, (h q s).map (Prod.map id f) = h' q (f s)) (c : Comp Q R α) (s : σ) :
    (c.run h s).map (Prod.map id f) = c.run h' (f s) := by
  induction c generalizing s with
  | pure a => simp [Comp.run, PMF.pure_map]
  | sample p k ih => simp [Comp.run, PMF.map_bind, ih]
  | query q k ih => simp [Comp.run, PMF.map_bind, ih, ← e, PMF.bind_map, Function.comp_def]

theorem run_subst (g : ∀ q, Comp Q' R' (R q)) (h : ∀ q, σ → PMF (R' q × σ)) (c : Comp Q R α) (s : σ) :
    (c.subst g).run h s = c.run (fun q s => (g q).run h s) s := by
  induction c generalizing s <;> simp_all [Comp.subst, Comp.run, run_bind]

theorem eval_eq_run (H : ∀ q, R q) (c : Comp Q R α) : c.eval H = (c.run (fun q (s : Unit) => PMF.pure (H q, s)) ()).map Prod.fst := by
  induction c <;> simp_all [Comp.eval, Comp.run, PMF.pure_map, PMF.map_bind]

theorem Same.eval {c c' : Comp Q R α} (h : Same c c') (H : ∀ q, R q) : c.eval H = c'.eval H := by
  rw [eval_eq_run, eval_eq_run, h]

theorem eval_bind (H : ∀ q, R q) (c : Comp Q R α) (f : α → Comp Q R β) : (c.bind f).eval H = (c.eval H).bind fun a => (f a).eval H := by
  induction c <;> simp_all [Comp.eval, Comp.bind]

theorem eval_subst (g : ∀ q, Comp Q' R' (R q)) (H : ∀ q, R' q) (F : ∀ q, R q) (e : ∀ q, (g q).eval H = PMF.pure (F q)) (c : Comp Q R α) :
    (c.subst g).eval H = c.eval F := by
  induction c <;> simp_all [Comp.eval, Comp.subst, eval_bind]

/-- The scheme with each query `q` answered by `g q`. -/
def Scheme.subst (X : Scheme Q R M PK SK S) (g : ∀ q, Comp Q' R' (R q)) : Scheme Q' R' M PK SK S :=
  ⟨X.keygen.subst g, fun pk sk m => (X.sign pk sk m).subst g, fun pk m s => (X.verify pk m s).subst g⟩

/-- The same for a forger, whose signing queries stay. -/
def withSigner (M S : Type) (g : ∀ q, Comp Q' R' (R q)) : ∀ q : Q ⊕ M, Comp (Q' ⊕ M) (SumR R' fun _ => S) (SumR R (fun _ => S) q)
  | .inl q => (g q).subst fun q' => Comp.ask (R := SumR R' fun _ : M => S) (.inl q')
  | .inr m => Comp.ask (R := SumR R' fun _ : M => S) (.inr m)

theorem Scheme.forge_subst (X : Scheme Q R M PK SK S) (g : ∀ q, Comp Q' R' (R q)) (fresh) (A : Forger Q R M PK S) :
    (X.forge fresh A).subst g = (X.subst g).forge fresh fun pk => (A pk).subst (withSigner M S g) := by
  simp only [Scheme.forge, subst_bind, subst_sim, sim_subst, Scheme.subst, Comp.subst]
  congr; funext k; congr; funext q l
  rcases q with q | m
  · simp only [withSigner, sim_subst, Scheme.signer, Comp.subst, Comp.ask, Comp.sim, Comp.bind]; exact (sim_pass ..).symm
  · simp [withSigner, Scheme.signer, Comp.subst, Comp.ask, Comp.sim, Comp.bind, subst_bind, bind_assoc]

theorem Scheme.nma_subst (X : Scheme Q R M PK SK S) (g : ∀ q, Comp Q' R' (R q)) (A : PK → Comp Q R (M × S)) :
    (X.nma A).subst g = (X.subst g).nma fun pk => (A pk).subst g := by
  simp only [Scheme.nma, subst_bind, Scheme.subst]

end Games
