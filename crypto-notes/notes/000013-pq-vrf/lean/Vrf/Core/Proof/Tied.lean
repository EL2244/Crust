import Vrf.Core.Proof.Tables
/-! # Two runs that agree until a bad state, in which nothing counts -/
noncomputable section
namespace Vrf.Core.Proof
open Classical Common
open scoped ENNReal
variable {Q Q' Z α β γ α' β' σ τ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

/-- Tests that agree on related values and vanish on bad ones have one mean. -/
def Tied (Rel : α → β → Prop) (B : α → Prop) (B' : β → Prop) (p : PMF α) (p' : PMF β) : Prop :=
  ∀ (F : α → ℝ≥0∞) (F' : β → ℝ≥0∞), (∀ a b, Rel a b → F a = F' b) → (∀ a, B a → F a = 0) → (∀ b, B' b → F' b = 0) →
    mean p F = mean p' F'
namespace Tied
variable {Rel : α → β → Prop} {B : α → Prop} {B' : β → Prop} {p : PMF α} {p' : PMF β}
theorem pure {a b} (r : Rel a b) : Tied Rel B B' (.pure a) (.pure b) := fun F F' h _ _ => by simpa using h a b r
theorem bad (h : ∀ a ∈ p.support, B a) (h' : ∀ b ∈ p'.support, B' b) : Tied Rel B B' p p' := fun F F' _ z z' => by
  rw [mean_congr p (g' := fun _ => 0) fun a ha => z a (h a ha), mean_congr p' (g' := fun _ => 0) fun a ha => z' a (h' a ha),
    mean_const, mean_const]
theorem draw (q : PMF γ) {f : γ → PMF α} {f' : γ → PMF β} (h : ∀ c, Tied Rel B B' (f c) (f' c)) :
    Tied Rel B B' (q.bind f) (q.bind f') := fun F F' e z z' => by
  rw [mean_bind, mean_bind]; exact congrArg _ (funext fun c => h c F F' e z z')
theorem same (q : PMF γ) {f : γ → α} {f' : γ → β} (h : ∀ c, Rel (f c) (f' c)) : Tied Rel B B' (q.map f) (q.map f') :=
  draw q fun c => pure (h c)
theorem along (p : PMF α) {f : α → β} (h : ∀ a ∈ p.support, Rel a (f a)) : Tied Rel B B' p (p.map f) := fun F F' e _ _ => by
  rw [mean_map]; exact mean_congr _ fun a ha => e _ _ (h a ha)
theorem self {Rel : α → α → Prop} {B B'} (p : PMF α) (h : ∀ a ∈ p.support, Rel a a) : Tied Rel B B' p p := fun _ _ e _ _ =>
  mean_congr _ fun a ha => e _ _ (h a ha)
theorem right (q : PMF γ) {f' : γ → PMF β} (h : ∀ c, Tied Rel B B' p (f' c)) : Tied Rel B B' p (q.bind f') := by
  rw [← PMF.bind_const q p]; exact draw q h
theorem bind {f : α → PMF α'} {f' : β → PMF β'} {Rel₂ B₂ B₂'} (c : Tied Rel B B' p p')
    (c₂ : ∀ a b, Rel a b → Tied Rel₂ B₂ B₂' (f a) (f' b)) (s : ∀ a, B a → ∀ x ∈ (f a).support, B₂ x)
    (s' : ∀ a, B' a → ∀ x ∈ (f' a).support, B₂' x) : Tied Rel₂ B₂ B₂' (p.bind f) (p'.bind f') := fun F F' e z z' => by
  rw [mean_bind, mean_bind]
  exact c _ _ (fun a b r => c₂ a b r F F' e z z')
    (fun a h => (mean_congr _ fun x hx => z x (s a h x hx)).trans (mean_const _ 0))
    fun a h => (mean_congr _ fun x hx => z' x (s' a h x hx)).trans (mean_const _ 0)
/-- After a step in which nothing is bad. -/
theorem then' {f : α → PMF α'} {f' : β → PMF β'} {Rel₂ B₂ B₂'} (c : Tied Rel (fun _ => False) (fun _ => False) p p')
    (c₂ : ∀ a b, Rel a b → Tied Rel₂ B₂ B₂' (f a) (f' b)) : Tied Rel₂ B₂ B₂' (p.bind f) (p'.bind f') :=
  c.bind c₂ (fun _ => False.elim) fun _ => False.elim
theorem map {f : α → α'} {f' : β → β'} {Rel₂ B₂ B₂'} (c : Tied Rel B B' p p') (h : ∀ a b, Rel a b → Rel₂ (f a) (f' b))
    (s : ∀ a, B a → B₂ (f a)) (s' : ∀ a, B' a → B₂' (f' a)) : Tied Rel₂ B₂ B₂' (p.map f) (p'.map f') := fun F F' e z z' => by
  rw [mean_map, mean_map]
  exact c _ _ (fun a b r => e _ _ (h a b r)) (fun a h => z _ (s a h)) fun a h => z' _ (s' a h)
/-- One program under two hosts. -/
theorem run {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {Rel : σ → τ → Prop} {B : σ → Prop} {B' : τ → Prop}
    (step : ∀ x s t, Rel s t → Tied (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2) (B ·.2) (B' ·.2) (h x s) (h' x t))
    (st : ∀ x s, B s → ∀ r ∈ (h x s).support, B r.2) (st' : ∀ x s, B' s → ∀ r ∈ (h' x s).support, B' r.2)
    {P : α → Prop} {p : Prog Q R α} (hp : Leaves P p) {s t} (r : Rel s t) :
    Tied (fun r r' => r.1 = r'.1 ∧ P r.1 ∧ Rel r.2 r'.2) (B ·.2) (B' ·.2) (lawWith h p s) (lawWith h' p t) := by
  induction p generalizing s t with
  | ret a => exact pure ⟨rfl, hp, r⟩
  | draw l k ih => exact draw l fun b => ih b (hp b) r
  | ask x k ih =>
    refine (step x s t r).bind (fun a b e => ?_) (fun a h => lawWith_inv st _ h) fun a h => lawWith_inv st' _ h
    obtain ⟨a, s⟩ := a; obtain ⟨b, t⟩ := b; obtain ⟨rfl, e⟩ := e
    exact ih a (hp a) e
end Tied

/-! ## Served runs -/
theorem leaves_served {P : α → Prop} {p : Prog Q R α} (hp : Leaves P p) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) :
    Leaves (P ·.1) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hp
  | draw l k ih => exact fun b => ih b (hp b) s
  | ask x k ih => exact Hop.leaves_bind (Hop.leaves_true _) fun r _ => ih r.1 (hp _) r.2
theorem leaves_via {P : α → Prop} {p : Prog Q R α} (hp : Leaves P p) (h : (x : Q) → Prog Q' R' (R x)) : Leaves P (p.via h) := by
  induction p with
  | ret a => exact hp
  | draw l k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact Hop.leaves_bind (Hop.leaves_true _) fun r _ => ih r (hp _)
theorem leaves_map' {P : α → Prop} {P' : β → Prop} {p : Prog Q R α} (hp : Leaves P p) {f : α → β} (h : ∀ a, P a → P' (f a)) :
    Leaves P' (f <$> p) := Hop.leaves_bind hp h
theorem under_leaves {g : (y : Q') → τ → PMF (R' y × τ)} {k : (x : Q) → σ → Prog Q' R' (R x × σ)} {x u} {P : R x × σ → Prop}
    (h : Leaves P (k x u.1)) : ∀ r ∈ (under g k x u).support, P (r.1, r.2.1) := fun r hr => by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact lawWith_leaves h _ y hy

theorem calls_mono {m : Q → Bool} {p : Prog Q R α} {a b : ℕ} (h : Law.Calls m p a) (l : a ≤ b) : Law.Calls m p b := by
  induction p generalizing a b with
  | ret x => trivial
  | draw q k ih => exact fun x hx => ih x (h x hx) l
  | ask x k ih => exact ⟨h.1.trans l, fun r => ih r (h.2 r) (Nat.sub_le_sub_right l _)⟩
theorem abs_bind (abs : σ → τ) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (h' : (x : Q) → τ → Prog Q' R' (R x × τ))
    (e : ∀ x s, (fun r => (r.1, abs r.2)) <$> h x s = h' x (abs s)) (p : Prog Q R α) (s : σ) (k : α × τ → Prog Q' R' β) :
    p.serve h' (abs s) >>= k = p.serve h s >>= fun r => k (r.1, abs r.2) := by rw [← serve_abs abs e, bind_map_left]
/-- A host below a host. -/
def nest {Q'' : Type} {R'' : Q'' → Type} (g : (x : Q) → σ → Prog Q' R' (R x × σ)) (h : (x : Q') → τ → Prog Q'' R'' (R' x × τ)) (x : Q)
    (u : σ × τ) : Prog Q'' R'' (R x × σ × τ) := (fun r => (r.1.1, r.1.2, r.2)) <$> (g x u.1).serve h u.2
theorem run_run {I J K Q'' : Type} {R'' : Q'' → Type} (c : Quantum.Code I R α J R' β) (d : Quantum.Code J R' β K R'' γ) (A) (k : K) :
    d.run (c.run A) k = d.first k >>= fun y => (c.first y.1).serve d.host y.2 >>= fun z =>
      (A z.1.1).serve (nest c.host d.host) (z.1.2, z.2) >>= fun r => (c.last r.1 r.2.1).serve d.host r.2.2 >>= fun w => d.last w.1 w.2 := by
  simp only [Quantum.Code.run, serve_seq, LawfulMonad.bind_assoc, serve_serve_pair, bind_map_left]; rfl

/-! ## Cells of a table -/
/-- The kept value, or a new draw. -/
def cell (p : PMF α) (o : Option α) : PMF α := o.elim p .pure
theorem ro_cell (ν : (z : Z) → PMF (V z)) (z : Z) (T : Tab V) :
    ro ν z T = (cell (ν z) (T z)).map fun v => (v, Function.update T z (some v)) := by
  rcases e : T z with _ | v
  · exact ro_none ν e
  · rw [ro_some ν e, cell, Option.elim, PMF.pure_map, ← e, Function.update_eq_self]
/-- The host of an ideal game: an environment and a private table. -/
def priv (E : Env Q R) (ν : (z : Z) → PMF (V z)) : (x : Q ⊕ Z) → E.σ × Tab V → PMF (Two R V x × E.σ × Tab V) := both' E (.random ν)
theorem priv_inl (E : Env Q R) (ν : (z : Z) → PMF (V z)) (x s T) :
    priv E ν (.inl x) (s, T) = (E.answer x s).map fun r => (r.1, r.2, T) := rfl
theorem priv_inr (E : Env Q R) (ν : (z : Z) → PMF (V z)) (z s T) :
    priv E ν (.inr z) (s, T) = (cell (ν z) (T z)).map fun v => (v, s, @Function.update _ _ (dec _) T z (some v)) :=
  (congrArg (PMF.map _) (ro_cell ν z T)).trans (PMF.map_comp _ _ _)
theorem pr_aside (E : Env Q R) (ν : (z : Z) → PMF (V z)) (p : Prog (Q ⊕ Z) (Two R V) Prop) : E.Pr (aside ν p) =
    (mean E.start fun s => mean (lawWith (priv E ν) p (s, fun _ => none)) fun r => ind r.1).toReal := by
  rw [Env.Pr, law_aside, ← mean_ind_true, mean_beside]
  exact congrArg (fun f => (mean E.start f).toReal) (funext fun s => mean_pure _ _)
theorem lawWith_cell (h : (x : Q) → σ → PMF (R x × σ)) (p : PMF α) (o : Option α) (s : σ) :
    lawWith h (o.elim (sample p) pure) s = (cell p o).map (·, s) := by
  cases o
  · rfl
  · symm; apply PMF.pure_map
end Vrf.Core.Proof
