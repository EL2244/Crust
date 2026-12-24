import Vrf.Nizk.Proof.Games
/-! # Two programs with one tree, whose results are related -/
noncomputable section
namespace Vrf.Nizk
open Classical Common Function
variable {Q Q' α β γ δ σ τ : Type} {R : Q → Type} {R' : Q' → Type}
inductive Twin (T : α → β → Prop) : Prog Q R α → Prog Q R β → Prop
  | ret {a b} : T a b → Twin T (.ret a) (.ret b)
  | draw {ι : Type} (q : PMF ι) {k k'} : (∀ x, Twin T (k x) (k' x)) → Twin T (.draw q k) (.draw q k')
  | ask (x : Q) {k k'} : (∀ r, Twin T (k r) (k' r)) → Twin T (.ask x k) (.ask x k')
namespace Twin
variable {T : α → β → Prop} {U : γ → δ → Prop} {p : Prog Q R α} {p' : Prog Q R β}
theorem bind (h : Twin T p p') {f : α → Prog Q R γ} {g : β → Prog Q R δ} (k : ∀ a b, T a b → Twin U (f a) (g b)) :
    Twin U (p >>= f) (p' >>= g) := by
  induction h with
  | ret t => exact k _ _ t
  | draw q _ ih => exact .draw q ih
  | ask x _ ih => exact .ask x ih
theorem map (h : Twin T p p') {f : α → γ} {g : β → δ} (k : ∀ a b, T a b → U (f a) (g b)) : Twin U (f <$> p) (g <$> p') :=
  h.bind fun _ _ t => .ret (k _ _ t)
theorem mono {T' : α → β → Prop} (h : Twin T p p') (k : ∀ a b, T a b → T' a b) : Twin T' p p' := by
  simpa using h.map (f := id) (g := id) k
theorem refl (p : Prog Q R α) : Twin Eq p p := by
  induction p with
  | ret a => exact .ret rfl
  | draw q k ih => exact .draw q ih
  | ask x k ih => exact .ask x ih
theorem maps (p : Prog Q R α) {f : α → γ} {g : α → δ} (k : ∀ a, U (f a) (g a)) : Twin U (f <$> p) (g <$> p) :=
  (refl p).map fun a _ e => e ▸ k a
theorem via (h : Twin T p p') (r : (x : Q) → Prog Q' R' (R x)) : Twin T (p.via r) (p'.via r) := by
  induction h with
  | ret t => exact .ret t
  | draw q _ ih => exact .draw q ih
  | ask x _ ih => exact (refl (r x)).bind fun a _ e => e ▸ ih a
theorem leaves {A : α → Prop} {B : β → Prop} (h : Twin T p p') (a : Leaves A p) (b : Leaves B p') :
    Twin (fun x y => T x y ∧ A x ∧ B y) p p' := by
  induction h with
  | ret t => exact .ret ⟨t, a, b⟩
  | draw q _ ih => exact .draw q fun x => ih x (a x) (b x)
  | ask x _ ih => exact .ask x fun x => ih x (a x) (b x)
/-- One program under two hosts. -/
theorem serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {h' : (x : Q) → τ → Prog Q' R' (R x × τ)} {Rel : σ → τ → Prop}
    (step : ∀ x s t, Rel s t → Twin (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2) (h x s) (h' x t)) (p : Prog Q R α) {s t} (e : Rel s t) :
    Twin (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2) (p.serve h s) (p.serve h' t) := by
  induction p generalizing s t with
  | ret a => exact .ret ⟨rfl, e⟩
  | draw q k ih => exact .draw q fun b => ih b e
  | ask x k ih => exact (step x s t e).bind fun r r' a => a.1 ▸ ih r.1 a.2
theorem le {p p' : Prog Q R Prop} (h : Twin (· → ·) p p') : p.Below p' := by
  induction h with
  | ret t => exact .pure t
  | draw q _ ih => exact .right (sample q) ih
  | ask x _ ih => exact .right (call x) ih
theorem pr (h : Twin T p p') (E : Env Q R) {A : α → Prop} {B : β → Prop} (k : ∀ a b, T a b → A a → B b) :
    E.Pr (A <$> p) ≤ E.Pr (B <$> p') := (h.map (U := (· → ·)) k).le.pr E
end Twin
/-- A union bound over the ways to go on. -/
theorem pr_bind_le_sum {I : Type} [Fintype I] (E : Env Q R) (p : Prog Q R α) {f : α → Prog Q R Prop} {g : I → α → Prog Q R Prop}
    (h : ∀ a, ∃ i, (f a).Below (g i a)) : E.Pr (p >>= f) ≤ ∑ i, E.Pr (p >>= g i) := by
  simp only [Env.Pr]
  rw [← ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _]
  refine ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun _ _ => PMF.apply_ne_top _ _) ?_
  simp only [Env.law_true, mean_lawWith_seq, ← mean_sum]
  refine mean_mono _ fun s _ => mean_mono _ fun r _ => ?_
  obtain ⟨i, b⟩ := h r.1
  exact (b _ _ _).trans (Finset.single_le_sum (f := fun i => mean (lawWith E.answer (g i r.1) r.2) fun r => ind r.1)
    (fun _ _ => zero_le) (Finset.mem_univ i))
theorem pr_exists_le {I : Type} [Fintype I] (E : Env Q R) (p : Prog Q R α) (A : I → α → Prop) :
    E.Pr ((fun a => ∃ i, A i a) <$> p) ≤ ∑ i, E.Pr (A i <$> p) := by
  rcases isEmpty_or_nonempty I with e | ⟨⟨j⟩⟩
  · rw [pr_zero E (Hop.leaves_map _ fun _ ⟨i, _⟩ => e.elim i)]; simp
  · exact pr_bind_le_sum E p (g := fun i a => pure (A i a)) fun a => by
      by_cases h : ∃ i, A i a
      · exact h.imp fun i a => .pure fun _ => a
      · exact ⟨j, .pure fun a => (h a).elim⟩
end Vrf.Nizk
