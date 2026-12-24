import Vrf.Core.Statement.Scheme
import Vrf.Math.SteadyTabled
import Vrf.Core.Proof.Tables
import Common.Tools.Same
import Common.Tools.OracleTable
import Common.Hops.Proof.Basic
/-! # Tools: bounds from fixed tables, two hosts around one program, and environments side by side -/
noncomputable section
namespace Vrf.Math
open Classical Vrf.Core MeasureTheory Function
open Common hiding beside
open scoped ENNReal
variable {Q Q' Q₁ Q₂ α β γ β₁ β₂ σ τ : Type} {R : Q → Type} {R' : Q' → Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type}

/-! ## Two hosts around one program -/
/-- If each pair of answers keeps the relation T on what follows, so does the whole run. I may read the rest of the program. -/
theorem serve_rel (T : Prog Q₁ R₁ β₁ → Prog Q₂ R₂ β₂ → Prop)
    (hT : ∀ (γ : Type) (d : PMF γ) k k', (∀ b ∈ d.support, T (k b) (k' b)) → T (.draw d k) (.draw d k'))
    {h : (x : Q) → σ → Prog Q₁ R₁ (R x × σ)} {h' : (x : Q) → τ → Prog Q₂ R₂ (R x × τ)} (I : Prog Q R α → σ → τ → Prop)
    {f : α × σ → Prog Q₁ R₁ β₁} {g : α × τ → Prog Q₂ R₂ β₂} (ret : ∀ a s t, I (.ret a) s t → T (f (a, s)) (g (a, t)))
    (draw : ∀ (γ : Type) (d : PMF γ) k s t, I (.draw d k) s t → ∀ b ∈ d.support, I (k b) s t)
    (ask : ∀ x k s t, I (.ask x k) s t → ∀ (F : R x × σ → Prog Q₁ R₁ β₁) (G : R x × τ → Prog Q₂ R₂ β₂),
      (∀ r s' t', I (k r) s' t' → T (F (r, s')) (G (r, t'))) → T (h x s >>= F) (h' x t >>= G))
    (p : Prog Q R α) : ∀ s t, I p s t → T (p.serve h s >>= f) (p.serve h' t >>= g) := by
  induction p with
  | ret a => exact ret a
  | draw d k ih => exact fun s t i => hT _ d _ _ fun b hb => ih b s t (draw _ d k s t i b hb)
  | ask x k ih =>
    intro s t i
    change T (((h x s).bind _).bind f) (((h' x t).bind _).bind g)
    rw [Law.bind_assoc, Law.bind_assoc]
    exact ask x k s t i _ _ fun r s' t' j => ih r s' t' j
theorem same_draw (γ : Type) (d : PMF γ) (k k' : γ → Prog Q R α) (h : ∀ b ∈ d.support, (k b).Same (k' b)) :
    (Prog.draw d k).Same (.draw d k') := Prog.Same.sample_right d h
/-- The case of one distribution, with a relation on the two states. -/
theorem serve_same {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {h' : (x : Q) → τ → Prog Q' R' (R x × τ)} (I : σ → τ → Prop)
    {f : α × σ → Prog Q' R' β} {g : α × τ → Prog Q' R' β} (ret : ∀ a s t, I s t → (f (a, s)).Same (g (a, t)))
    (ask : ∀ x s t, I s t → ∀ (F : R x × σ → Prog Q' R' β) (G : R x × τ → Prog Q' R' β),
      (∀ r s' t', I s' t' → (F (r, s')).Same (G (r, t'))) → (h x s >>= F).Same (h' x t >>= G))
    (p : Prog Q R α) {s t} (i : I s t) : (p.serve h s >>= f).Same (p.serve h' t >>= g) :=
  serve_rel Prog.Same same_draw (fun _ => I) ret (fun _ _ _ _ _ i _ _ => i) (fun x _ => ask x) p s t i

/-! ## Fixed tables -/
section Fixed
variable (g : (x : Q) → R x)
@[simp] theorem fixed_pure (a : α) : fixed g (pure a : Prog Q R α) = .pure a := rfl
@[simp] theorem fixed_seq (p : Prog Q R α) (f : α → Prog Q R β) : fixed g (p >>= f) = (fixed g p).bind fun a => fixed g (f a) := by
  induction p with
  | ret a => exact (PMF.pure_bind a fun a => fixed g (f a)).symm
  | draw d k ih => exact (congrArg d.bind (funext ih)).trans (PMF.bind_bind ..).symm
  | ask x k ih => exact ih _
@[simp] theorem fixed_map (f : α → β) (p : Prog Q R α) : fixed g (f <$> p) = (fixed g p).map f := fixed_seq g p _
@[simp] theorem fixed_call (x : Q) : fixed g (call x) = .pure (g x) := rfl
@[simp] theorem fixed_sample (d : PMF α) : fixed g (sample d : Prog Q R α) = d := PMF.bind_pure d
/-- The value of a program that draws nothing. -/
def val : (p : Prog Q R α) → NoDraw p → α
  | .ret a, _ => a
  | .draw .., h => h.elim
  | .ask x k, h => val (k (g x)) (h _)
theorem fixed_val (p : Prog Q R α) (h : NoDraw p) : fixed g p = .pure (val g p h) := by
  induction p with
  | ret a => rfl
  | draw => exact h.elim
  | ask x k ih => exact ih _ _
theorem fixed_via (h : (x : Q') → Prog Q R (R' x)) (g' : (x : Q') → R' x) (e : ∀ x, fixed g (h x) = .pure (g' x))
    (p : Prog Q' R' α) : fixed g (p.via h) = fixed g' p := by
  induction p with
  | ret a => rfl
  | draw d k ih => exact congrArg d.bind (funext ih)
  | ask x k ih => exact (fixed_seq g (h x) _).trans (by rw [e, PMF.pure_bind]; exact ih _)
theorem fixed_leaves {P : α → Prop} {p : Prog Q R α} (h : Leaves P p) : ∀ a ∈ (fixed g p).support, P a := by
  induction p with
  | ret a => intro b hb; obtain rfl := (PMF.mem_support_pure_iff ..).1 hb; exact h
  | draw d k ih => intro a ha; obtain ⟨b, _, hb⟩ := (PMF.mem_support_bind_iff ..).1 ha; exact ih b (h b) a hb
  | ask x k ih => exact ih _ (h _)
theorem fixed_each {n : ℕ} (f : Fin n → Prog Q R α) : fixed g (each n f) = each n fun i => fixed g (f i) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each_succ, fixed_seq, ih, fixed_pure]; rfl
theorem fixed_each_pure {n : ℕ} (f : Fin n → Prog Q R α) (v : Fin n → α) (h : ∀ i, fixed g (f i) = .pure (v i)) :
    fixed g (each n f) = .pure v := by
  induction n with
  | zero => rw [Subsingleton.elim v Fin.elim0]; rfl
  | succ n ih => simp only [each_succ, fixed_seq, ih _ (fun i => v i.succ) fun i => h _, fixed_pure, h, PMF.pure_bind]
                 exact congrArg _ (Fin.cons_self_tail v)
theorem fixed_mapM (f : γ → Prog Q R α) (v : γ → α) (l : List γ) (h : ∀ c ∈ l, fixed g (f c) = .pure (v c)) :
    fixed g (l.mapM f) = .pure (l.map v) := by
  induction l with
  | nil => rfl
  | cons c l ih => simp [h c (by simp), ih fun c hc => h c (by simp [hc])]
theorem fixed_anyOf (f : γ → Prog Q R Prop) (v : γ → Prop) (l : List γ) (h : ∀ c ∈ l, fixed g (f c) = .pure (v c)) :
    fixed g (anyOf l f) = .pure (∃ c ∈ l, v c) := by
  induction l with
  | nil => simp [anyOf]
  | cons c l ih =>
    have := ih fun c hc => h c (by simp [hc])
    change fixed g (f c >>= fun u => anyOf l f >>= fun w => pure (u ∨ w)) = _
    simp [h c (by simp), this]
end Fixed
@[simp] theorem fixed_left (g : (x : Q ⊕ Q') → Two R R' x) (p : Prog Q R α) :
    fixed g (left p) = fixed (fun x => g (.inl x)) p := fixed_via g _ _ (fun _ => rfl) p
@[simp] theorem fixed_right (g : (x : Q ⊕ Q') → Two R R' x) (p : Prog Q' R' α) :
    fixed g (right p) = fixed (fun x => g (.inr x)) p := fixed_via g _ _ (fun _ => rfl) p

theorem fixed_pr (g : (x : Q) → R x) (p : Prog Q R Prop) : (Env.fixed g).Pr p = (fixed g p True).toReal := by
  rw [Env.Pr, Env.law_fixed]
theorem Steady.pr_le_add {E : Env Q R} (hE : Steady E) {p q r : Prog Q R Prop} {e : ℝ} (he : 0 ≤ e)
    (h : ∀ g, fixed g p True ≤ fixed g q True + fixed g r True + .ofReal e) : E.Pr p ≤ E.Pr q + E.Pr r + e := by
  have := hE.five (p₁ := p) (p₂ := q) (p₃ := r) (p₄ := p) (p₅ := p) (a₁ := 1) (a₂ := -1) (a₃ := -1) (a₄ := 0) (a₅ := 0) (c := e)
    fun g => by
      have := toReal_le_add_ofReal (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) he (h g)
      rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)] at this
      simp only [fixed_pr]; linarith
  linarith
theorem Steady.pr_le {E : Env Q R} (hE : Steady E) {p q : Prog Q R Prop}
    (h : ∀ g, fixed g p True ≤ fixed g q True) : E.Pr p ≤ E.Pr q := by
  simpa using hE.le (p := p) (q := q) (a := 1) (c := 0) fun g => by
    simpa only [fixed_pr, zero_add, one_mul] using ENNReal.toReal_mono (PMF.apply_ne_top _ _) (h g)
theorem Steady.pr_eq {E : Env Q R} (hE : Steady E) {p : Prog Q R Prop} {c : ℝ} (h : ∀ g, (Env.fixed g).Pr p = c) : E.Pr p = c := by
  have := hE Unit (fun _ => p) (fun _ => -1) (-c) fun g => by simp [h g]
  exact le_antisymm (hE.one fun g => (h g).le) (by simpa using this)
theorem pr_pure (E : Env Q R) (P : Prop) : E.Pr (pure P) = if P then 1 else 0 := by
  rw [Env.Pr, Env.law_pure]; by_cases h : P <;> simp [h, PMF.pure_apply]
theorem Steady.pr_one {E : Env Q R} (hE : Steady E) {p : Prog Q R Prop}
    (h : ∀ g, ∀ a ∈ (fixed g p).support, a) : E.Pr p = 1 := by
  refine le_antisymm (E.pr_le_one p) ?_
  have := hE.pr_le (p := pure True) (q := p) fun g => by
    rw [← mean_ind_true (fixed g p)]
    exact (PMF.coe_le_one _ _).trans (le_mean _ fun a ha => (ind_pos (h g a ha)).ge)
  rwa [pr_pure, if_pos trivial] at this

/-! ## Environments side by side -/
/-- A random oracle beside an environment is a private oracle above it. -/
theorem law_beside (E : Env Q R) (ν : (z : Q') → PMF (R' z)) (p : Prog (Q ⊕ Q') (Two R R') α) :
    (beside E (.random ν)).law p = E.law (aside ν p) := by
  refine ext_mean fun φ => ?_
  rw [Env.mean_law, Env.mean_law]
  simp only [beside, Env.random, mean_bind, PMF.pure_map, mean_pure, aside, mean_lawWith_map, mean_lawWith_serve]
  refine mean_congr _ fun s _ => ?_
  have := lawWith_abs (h := under E.answer (keeps ν)) (abs := Prod.swap) (h' := (beside E (.random ν)).answer) (fun x u => by
    rcases x with x | z
    · simp only [under, keeps, lawWith_map, lawWith_call, PMF.map_comp, beside]; rfl
    · simp only [under, keeps, beside, Env.random, Prod.snd_swap, Prod.fst_swap]
      cases u.1 z with
      | some v => simp only [lawWith_pure, PMF.pure_map]; rfl
      | none => simp only [lawWith_map, lawWith_sample, PMF.map_comp]; rfl) p (fun _ => none, s)
  exact (congrArg (mean · fun r => φ r.1) this).symm.trans (mean_map ..)
/-- The calls of the first family answered by a table. -/
def fill (g : (x : Q) → R x) : (c : Q ⊕ Q') → Prog Q' R' (Two R R' c) | .inl x => pure (g x) | .inr z => call z
/-- Two tables as one. -/
def join (g : (x : Q) → R x) (g' : (z : Q') → R' z) : (c : Q ⊕ Q') → Two R R' c | .inl x => g x | .inr z => g' z
theorem fixed_aside (g : (x : Q) → R x) (ν : (z : Q') → PMF (R' z)) (p : Prog (Q ⊕ Q') (Two R R') α) :
    fixed g (aside ν p) = (Env.random ν).law (p.via (fill g)) := by
  have key (T : Tab R') : fixed g (Prod.fst <$> p.serve (keeps ν) T) = lazy ν (p.via (fill g)) T := by
    induction p generalizing T with
    | ret a => rfl
    | draw d k ih => exact congrArg d.bind (funext fun b => ih b T)
    | ask x k ih =>
      rcases x with x | z
      · exact ih _ T
      · change fixed g (((keeps ν (.inr z) T).bind _).bind _) = lazy ν (.ask z _) T
        simp only [keeps, lazy]
        cases T z with
        | some v => exact ih _ T
        | none => exact congrArg (ν z).bind (funext fun v => ih _ _)
  rw [Env.law_random]; exact key _
theorem fixed_fill (g : (x : Q) → R x) (g' : (z : Q') → R' z) (p : Prog (Q ⊕ Q') (Two R R') α) :
    fixed g' (p.via (fill g)) = fixed (join g g') p := fixed_via g' _ _ (fun c => by cases c <;> rfl) p
/-- A random oracle beside steady oracles is steady. -/
theorem Steady.beside {E : Env Q R} (hE : Steady E) [∀ z, Countable (R' z)] (ν : (z : Q') → PMF (R' z)) :
    Steady (beside E (.random ν)) := fun ι _ p a c h => by
  simp only [Env.Pr, law_beside]
  refine hE ι (fun i => aside ν (p i)) a c fun g => ?_
  simp only [fixed_pr, fixed_aside]
  refine steady_random ν ι (fun i => (p i).via (fill g)) a c fun g' => ?_
  simpa only [fixed_pr, fixed_fill] using h (join g g')
theorem steady_of_whole {E : Env Q R} (h : Whole E) : Steady E := steady_of_tabled (Core.Proof.whole_tabled h _)
/-- Random oracles read through a one-to-one map of points and maps of answers are random oracles. -/
theorem law_relabel {ν : (x : Q) → PMF (R x)} {ν' : (z : Q') → PMF (R' z)} (f : Q → Q') (hf : Injective f) (e : ∀ x, R' (f x) → R x)
    (hν : ∀ x, (ν' (f x)).map (e x) = ν x) (p : Prog Q R α) :
    (Env.random ν').law (p.via fun x => e x <$> call (f x)) = (Env.random ν).law p := by
  have := lawWith_abs (h := fun x (T : Tab R') => lawWith (ro ν') (e x <$> call (f x)) T) (fun T x => (T (f x)).map (e x)) (h' := ro ν)
    (fun x T => by
      rw [lawWith_map, lawWith_call]
      cases h : T (f x) with
      | some v => rw [ro_some _ h, ro_some _ (v := e x v) (by simp [h])]; simp only [PMF.pure_map]
      | none =>
        rw [ro_none _ h, ro_none _ (by simp [h]), ← hν]
        simp only [PMF.map_comp]
        congr 1; funext v
        refine Prod.ext rfl (funext fun y => ?_)
        by_cases q : y = x
        · subst q; simp
        · simp [update_of_ne q, update_of_ne (hf.ne q)]) p fun _ => none
  simp only [Env.law, Env.random, PMF.pure_bind, lawWith_via]
  exact Eq.symm ((congrArg (PMF.map Prod.fst) this).symm.trans (PMF.map_comp ..))
end Vrf.Math
