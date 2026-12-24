import Vrf.Nizk.Proof.Games
import Common.Tools.Same
/-! # Programs that make the same draws and calls, and programs that keep to an order of calls -/
noncomputable section
namespace Vrf.Transparency
open Classical Common Vrf.Nizk
variable {Q Q' α β γ δ σ τ M : Type} {R : Q → Type} {R' : Q' → Type}

/-- The two programs make the same draws and calls, and their results are related. -/
inductive Twin (Rel : α → β → Prop) : Prog Q R α → Prog Q R β → Prop
  | ret {a b} : Rel a b → Twin Rel (.ret a) (.ret b)
  | draw {γ : Type} (l : PMF γ) {k k'} : (∀ c, Twin Rel (k c) (k' c)) → Twin Rel (.draw l k) (.draw l k')
  | ask (x : Q) {k k'} : (∀ r, Twin Rel (k r) (k' r)) → Twin Rel (.ask x k) (.ask x k')

namespace Twin
variable {Rel Rel' : α → β → Prop} {p : Prog Q R α} {p' : Prog Q R β}
theorem pure {a : α} {b : β} (h : Rel a b) : Twin Rel (Pure.pure a : Prog Q R α) (Pure.pure b) := .ret h
theorem mono (h : Twin Rel p p') (i : ∀ a b, Rel a b → Rel' a b) : Twin Rel' p p' := by
  induction h with
  | ret h => exact .ret (i _ _ h)
  | draw l _ ih => exact .draw l ih
  | ask x _ ih => exact .ask x ih
theorem symm (h : Twin Rel p p') : Twin (fun b a => Rel a b) p' p := by
  induction h with
  | ret h => exact .ret h
  | draw l _ ih => exact .draw l ih
  | ask x _ ih => exact .ask x ih
theorem bind {Rel₂ : γ → δ → Prop} {f : α → Prog Q R γ} {f' : β → Prog Q R δ} (h : Twin Rel p p')
    (h' : ∀ a b, Rel a b → Twin Rel₂ (f a) (f' b)) : Twin Rel₂ (p >>= f) (p' >>= f') := by
  induction h with
  | ret h => exact h' _ _ h
  | draw l _ ih => exact .draw l ih
  | ask x _ ih => exact .ask x ih
theorem map {Rel₂ : γ → δ → Prop} {f : α → γ} {f' : β → δ} (h : Twin (fun a b => Rel₂ (f a) (f' b)) p p') :
    Twin Rel₂ (f <$> p) (f' <$> p') := h.bind fun _ _ r => .ret r
theorem map_left {Rel₂ : γ → β → Prop} {f : α → γ} (h : Twin (fun a b => Rel₂ (f a) b) p p') : Twin Rel₂ (f <$> p) p' := by
  simpa using h.map (f' := id)
theorem same {Rel : α → α → Prop} {p : Prog Q R α} (h : Leaves (fun a => Rel a a) p) : Twin Rel p p := by
  induction p with
  | ret a => exact .ret h
  | draw l k ih => exact .draw l fun c => ih c (h c)
  | ask x k ih => exact .ask x fun c => ih c (h c)
theorem refl (p : Prog Q R α) : Twin Eq p p := same (leaves_mono (Hop.leaves_true p) fun _ _ => rfl)
theorem all {Rel : α → α → Prop} (p : Prog Q R α) (h : ∀ a, Rel a a) : Twin Rel p p := (refl p).mono fun a _ e => e ▸ h a
theorem maps (p : Prog Q R γ) {f : γ → α} {g : γ → β} (h : ∀ c, Rel (f c) (g c)) : Twin Rel (f <$> p) (g <$> p) :=
  (all p h).map
theorem binds (p : Prog Q R γ) {f : γ → Prog Q R α} {g : γ → Prog Q R β} (h : ∀ c, Twin Rel (f c) (g c)) :
    Twin Rel (p >>= f) (p >>= g) := (refl p).bind fun a _ e => e ▸ h a
theorem leaves {A : α → Prop} {B : β → Prop} (h : Twin Rel p p') (a : Leaves A p) (b : Leaves B p') :
    Twin (fun x y => Rel x y ∧ A x ∧ B y) p p' := by
  induction h with
  | ret h => exact .ret ⟨h, a, b⟩
  | draw l _ ih => exact .draw l fun c => ih c (a c) (b c)
  | ask x _ ih => exact .ask x fun c => ih c (a c) (b c)
theorem of_map_eq {f : α → γ} {g : β → γ} (e : f <$> p = g <$> p') : Twin (fun a b => f a = g b) p p' := by
  induction p generalizing p' with
  | ret a => cases p' with
    | ret b => exact .ret (by injection e)
    | draw => cases e
    | ask => cases e
  | draw l k ih => cases p' with
    | ret b => cases e
    | draw l' k' =>
      injection e with e1 e2 e3
      subst e1; cases e2
      exact .draw l fun c => ih c (congrFun (eq_of_heq e3) c)
    | ask => cases e
  | ask x k ih => cases p' with
    | ret b => cases e
    | draw => cases e
    | ask x' k' =>
      injection e with e1 e2
      subst e1
      exact .ask x fun c => ih c (congrFun (eq_of_heq e2) c)
theorem via (h : Twin Rel p p') (g : (x : Q) → Prog Q' R' (R x)) : Twin Rel (p.via g) (p'.via g) := by
  induction h with
  | ret h => exact .ret h
  | draw l _ ih => exact .draw l ih
  | ask x _ ih => exact binds (g x) ih
theorem own {G Z : Type} {RG : G → Type} {V : Z → Type} {p : Prog Z V α} {p' : Prog Z V β} (h : Twin Rel p p') :
    Twin Rel (own p : World RG V α) (Nizk.own p') := h.via _
/-- One program under two hosts whose steps are twins. -/
theorem serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {h' : (x : Q) → τ → Prog Q' R' (R x × τ)} {Inv : σ → τ → Prop}
    (step : ∀ x s t, Inv s t → Twin (fun r r' => r.1 = r'.1 ∧ Inv r.2 r'.2) (h x s) (h' x t)) (p : Prog Q R α) {s : σ} {t : τ}
    (i : Inv s t) : Twin (fun r r' => r.1 = r'.1 ∧ Inv r.2 r'.2) (p.serve h s) (p.serve h' t) := by
  induction p generalizing s t with
  | ret a => exact .ret ⟨rfl, i⟩
  | draw l k ih => exact .draw l fun c => ih c i
  | ask x k ih => exact (step x s t i).bind fun r r' e => e.1 ▸ ih r.1 e.2
theorem below_bind {f : α → Prog Q R Prop} {f' : β → Prog Q R Prop} (h : Twin Rel p p')
    (h' : ∀ a b, Rel a b → (f a).Below (f' b)) : (p >>= f).Below (p' >>= f') := by
  induction h with
  | ret h => exact h' _ _ h
  | draw l _ ih => 
    intro σ H s
    rw [Prog.draw_seq, Prog.draw_seq, lawWith, lawWith, mean_bind, mean_bind]; exact mean_mono _ fun c _ => ih c σ H s
  | ask x _ ih => 
    intro σ H s
    rw [Prog.ask_seq, Prog.ask_seq, lawWith, lawWith, mean_bind, mean_bind]; exact mean_mono _ fun c _ => ih c.1 σ H c.2
theorem lower {A : α → Prop} {B : β → Prop} (h : Twin (fun a b => A a → B b) p p') : (A <$> p).Below (B <$> p') :=
  h.below_bind fun _ _ i => Prog.Below.pure i
theorem pr_le {A : α → Prop} {B : β → Prop} (h : Twin (fun a b => A a → B b) p p') (E : Env Q R) :
    E.Pr (A <$> p) ≤ E.Pr (B <$> p') := h.lower.pr E
theorem pr_eq {A : α → Prop} {B : β → Prop} (h : Twin (fun a b => A a ↔ B b) p p') (E : Env Q R) :
    E.Pr (A <$> p) = E.Pr (B <$> p') :=
  le_antisymm ((h.mono fun _ _ i => i.1).pr_le E) ((h.symm.mono fun _ _ i => i.2).pr_le E)
end Twin

/-- An order of calls: a record `M`, the calls that it allows, and how a call and its answer change it. -/
structure Order (R : Q → Type) (M : Type) where
  ok : Q → M → Prop
  next : (x : Q) → M → R x → M
/-- The program keeps to the order from the record `m`, and ends with `Post`. -/
def Order.Keeps (O : Order R M) (Post : α → M → Prop) : Prog Q R α → M → Prop
  | .ret a, m => Post a m
  | .draw _ k, m => ∀ c, O.Keeps Post (k c) m
  | .ask x k, m => O.ok x m ∧ ∀ r, O.Keeps Post (k r) (O.next x m r)

namespace Order
variable {O : Order R M} {Post Post' : α → M → Prop} {p : Prog Q R α} {m : M}
theorem Keeps.pure {a : α} (h : Post a m) : O.Keeps Post (Pure.pure a) m := h
theorem Keeps.bind {Post₂ : β → M → Prop} {f : α → Prog Q R β} (h : O.Keeps Post p m)
    (h' : ∀ a m, Post a m → O.Keeps Post₂ (f a) m) : O.Keeps Post₂ (p >>= f) m := by
  induction p generalizing m with
  | ret a => exact h' a m h
  | draw l k ih => exact fun c => ih c (h c)
  | ask x k ih => exact ⟨h.1, fun c => ih c (h.2 c)⟩
theorem Keeps.map {Post₂ : β → M → Prop} {f : α → β} (h : O.Keeps (fun a => Post₂ (f a)) p m) : O.Keeps Post₂ (f <$> p) m :=
  h.bind fun _ _ r => r
theorem Keeps.mono (h : O.Keeps Post p m) (i : ∀ a m, Post a m → Post' a m) : O.Keeps Post' p m := by
  simpa using h.bind (f := Pure.pure) (Post₂ := Post') i
theorem Keeps.call {x : Q} {Post : R x → M → Prop} (h : O.ok x m) (h' : ∀ r, Post r (O.next x m r)) :
    O.Keeps Post (call x) m := ⟨h, h'⟩
theorem Keeps.serve {O : Order R' M} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {J : σ → M → Prop}
    (step : ∀ x s m, J s m → O.Keeps (fun r => J r.2) (h x s) m) (p : Prog Q R α) {s : σ} {m : M} (j : J s m) :
    O.Keeps (fun r => J r.2) (p.serve h s) m := by
  induction p generalizing s m with
  | ret a => exact j
  | draw l k ih => exact fun c => ih c j
  | ask x k ih => exact (step x s m j).bind fun r m' e => ih r.1 e
/-- A loop with an invariant `J` and results `D` that later steps keep. -/
theorem Keeps.mapM {f : α → Prog Q R β} {J : M → Prop} {D : α → β → M → Prop} {le : M → M → Prop}
    (refl : ∀ m, le m m) (trans : ∀ a b c, le a b → le b c → le a c) (up : ∀ a b m m', D a b m → le m m' → D a b m')
    (l : List α) (step : ∀ a ∈ l, ∀ m, J m → O.Keeps (fun b m' => J m' ∧ le m m' ∧ D a b m') (f a) m) (j : J m) :
    O.Keeps (fun bs m' => J m' ∧ le m m' ∧ List.Forall₂ (fun a b => D a b m') l bs) (l.mapM f) m := by
  induction l generalizing m with
  | nil => exact ⟨j, refl m, .nil⟩
  | cons a l ih =>
    rw [List.mapM_cons]
    refine (step a (by simp) m j).bind fun b m₁ e => (ih (fun a ha => step a (by simp [ha])) e.1).bind fun bs m₂ e' => ?_
    exact ⟨e'.1, trans _ _ _ e.2.1 e'.2.1, .cons (up _ _ _ _ e.2.2 e'.2.1) e'.2.2⟩
/-- No order at all. -/
def free (R : Q → Type) : Order R Unit := ⟨fun _ _ => True, fun _ _ _ => ()⟩
theorem keeps_free (p : Prog Q R α) : (free R).Keeps (fun _ _ => True) p () := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ⟨trivial, ih⟩

variable {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {h' : (x : Q) → τ → Prog Q' R' (R x × τ)}
theorem Keeps.leaves {Inv : M → σ → Prop}
    (step : ∀ x m s, O.ok x m → Inv m s → Leaves (fun r => Inv (O.next x m r.1) r.2) (h x s))
    (hp : O.Keeps Post p m) {s : σ} (i : Inv m s) : Leaves (fun r => ∃ m, Post r.1 m ∧ Inv m r.2) (p.serve h s) := by
  induction p generalizing m s with
  | ret a => exact ⟨m, hp, i⟩
  | draw l k ih => exact fun c => ih c (hp c) i
  | ask x k ih => exact Hop.leaves_bind (step x m s hp.1 i) fun r e => ih r.1 (hp.2 _) e
theorem Keeps.twin {Inv : M → σ → τ → Prop}
    (step : ∀ x m s t, O.ok x m → Inv m s t → Twin (fun r r' => r.1 = r'.1 ∧ Inv (O.next x m r.1) r.2 r'.2) (h x s) (h' x t))
    (hp : O.Keeps Post p m) {s : σ} {t : τ} (i : Inv m s t) :
    Twin (fun r r' => r.1 = r'.1 ∧ ∃ m, Post r.1 m ∧ Inv m r.2 r'.2) (p.serve h s) (p.serve h' t) := by
  induction p generalizing m s t with
  | ret a => exact .ret ⟨rfl, m, hp, i⟩
  | draw l k ih => exact .draw l fun c => ih c (hp c) i
  | ask x k ih => exact (step x m s t hp.1 i).bind fun r r' e => e.1 ▸ ih r.1 (hp.2 _) e.2
/-- Twins until the first run is dead, where its test fails. -/
theorem Keeps.below {Inv : M → σ → τ → Prop} {Dead : M → σ → Prop}
    (step : ∀ x m s t, O.ok x m → Inv m s t → Twin (fun r r' => r.1 = r'.1 ∧ Inv (O.next x m r.1) r.2 r'.2) (h x s) (h' x t) ∨
      Leaves (fun r => Dead (O.next x m r.1) r.2) (h x s))
    (stay : ∀ x m s, O.ok x m → Dead m s → Leaves (fun r => Dead (O.next x m r.1) r.2) (h x s))
    {A : α × σ → Prop} {B : α × τ → Prop} (i₁ : ∀ a m s t, Post a m → Inv m s t → A (a, s) → B (a, t))
    (i₂ : ∀ a m s, Post a m → Dead m s → ¬ A (a, s)) (hp : O.Keeps Post p m) {s : σ} {t : τ} (i : Inv m s t) :
    (A <$> p.serve h s).Below (B <$> p.serve h' t) := by
  induction p generalizing m s t with
  | ret a => exact Prog.Below.pure (i₁ a m s t hp i)
  | draw l k ih => exact (Twin.refl (sample l)).below_bind fun c _ e => e ▸ ih c (hp c) i
  | ask x k ih =>
    rw [Prog.ask_eq, serve_seq, serve_seq, serve_call, serve_call, _root_.map_bind, _root_.map_bind]
    rcases step x m s t hp.1 i with e | e
    · exact e.below_bind fun r r' e => e.1 ▸ ih r.1 (hp.2 _) e.2
    · refine below_of_not (Hop.leaves_bind e fun r d => leaves_map_iff.2 ?_) _
      exact leaves_mono (Keeps.leaves stay (hp.2 _) d) fun a ⟨m, u, v⟩ => i₂ a.1 m a.2 u v
/-- Two random hosts that agree on the allowed calls, on the states of an invariant. -/
theorem Keeps.law_eq {g g' : (x : Q) → σ → PMF (R x × σ)} {Inv : M → σ → Prop}
    (same : ∀ x m s, O.ok x m → Inv m s → g x s = g' x s)
    (step : ∀ x m s, O.ok x m → Inv m s → ∀ r ∈ (g x s).support, Inv (O.next x m r.1) r.2)
    (hp : O.Keeps Post p m) {s : σ} (i : Inv m s) : lawWith g p s = lawWith g' p s := by
  induction p generalizing m s with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun c => ih c (hp c) i)
  | ask x k ih =>
    rw [lawWith, lawWith, ← same x m s hp.1 i]
    exact bind_congr_support _ fun r hr => ih r.1 (hp.2 _) (step x m s hp.1 i r hr)
end Order
end Vrf.Transparency
