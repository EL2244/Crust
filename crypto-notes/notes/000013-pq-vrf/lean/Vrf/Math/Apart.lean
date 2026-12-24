import Vrf.Math.Fresh
import Vrf.Core.Proof.Tables
import Common.OracleGames.Proof.Law
/-! # Routines that read disjoint points of random oracles are a random oracle -/
noncomputable section
namespace Vrf.Apart
open Classical Common Function Vrf.Math
variable {Q Z Z' Y α : Type} {R : Q → Type} {V : Z → Type} {V' : Z' → Type} {ν : (z : Z) → PMF (V z)}

theorem keeps {C : Z → Prop} {p : Prog Z V α} (h : Avoids C p) (T : Tab V) : ∀ r ∈ (lazyT ν p T).support, ∀ z, C z → r.2 z = T z := by
  induction p generalizing T with
  | ret a => intro r hr z _; obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; rfl
  | draw d k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (h b) T r hb
  | ask y k ih =>
    intro r hr z c
    cases e : T y with
    | some v => rw [lazyT_ask_some k e] at hr; exact ih v (h.2 v) T r hr z c
    | none =>
      rw [lazyT_ask_none k e, PMF.mem_support_bind_iff] at hr
      obtain ⟨v, -, hv⟩ := hr
      rw [ih v (h.2 v) _ r hv z c, update_of_ne fun e : z = y => h.1 (e ▸ c)]
/-- A program sees the table at the points that it calls alone. -/
theorem lazy_congr {C : Z → Prop} {p : Prog Z V α} (h : Avoids C p) {T T' : Tab V} (e : ∀ z, ¬ C z → T z = T' z) :
    lazy ν p T = lazy ν p T' := by
  induction p generalizing T T' with
  | ret a => rfl
  | draw d k ih => exact congrArg d.bind (funext fun b => ih b (h b) e)
  | ask y k ih =>
    have := e y h.1
    cases e' : T' y with
    | some v => rw [lazy_ask_some k e', lazy_ask_some k (this.trans e')]; exact ih v (h.2 v) e
    | none =>
      rw [lazy_ask_none k e', lazy_ask_none k (this.trans e')]
      refine congrArg _ (funext fun v => ih v (h.2 v) fun z c => ?_)
      by_cases l : z = y
      · subst l; simp
      · rw [update_of_ne l, update_of_ne l, e z c]

/-- The routine h x draws nothing and calls points of C x alone, and these sets are disjoint. -/
theorem law_on {C : Q → Z → Prop} {h : (x : Q) → Prog Z V (R x)} (nd : ∀ x, NoDraw (h x)) (own : ∀ x, Avoids (¬ C x ·) (h x))
    (apart : ∀ x x' z, C x z → C x' z → x = x') (p : Prog Q R α) :
    (Env.random ν).law (p.via h) = (Env.random fun x => (Env.random ν).law (h x)).law p := by
  have key (T : Tab V) (U : Tab R) (a : ∀ x v, U x = some v → ∀ T', Ext T T' → lazyT ν (h x) T' = .pure (v, T'))
      (b : ∀ x, U x = none → ∀ z, C x z → T z = none) :
      lazy ν (p.via h) T = lazy (fun x => (Env.random ν).law (h x)) p U := by
    induction p generalizing T U with
    | ret a => rfl
    | draw d k ih => exact congrArg d.bind (funext fun c => ih c T U a b)
    | ask x k ih =>
      change lazy ν (h x >>= fun r => (k r).via h) T = _
      rw [lazy_bind]
      cases e : U x with
      | some v => rw [lazy_ask_some k e, a x v e T (Ext.refl T), PMF.pure_bind]; exact ih v T U a b
      | none =>
        rw [lazy_ask_none k e, Env.law_random, ← lazy_congr (own x) (T := T) fun z c => b x e z (not_not.1 c), lazy_eq_map, PMF.bind_map]
        refine bind_congr_support _ fun r hr => ih r.1 r.2 _ (fun y v e' T' l => ?_) fun y e' z c => ?_
        · by_cases m : y = x
          · subst m; rw [update_self] at e'; cases e'; exact again (nd y) hr l
          · rw [update_of_ne m] at e'; exact a y v e' T' ((grows _ _ r hr).trans l)
        · have m : y ≠ x := fun m => by subst m; simp at e'
          rw [update_of_ne m] at e'
          rw [keeps (own x) T r hr z fun c' => m (apart _ _ z c c'), b y e' z c]
  rw [Env.law_random, Env.law_random]
  exact key _ _ (fun _ _ e => by cases e) fun _ _ _ _ => rfl
theorem law (owner : Z → Option Q) {h : (x : Q) → Prog Z V (R x)} (nd : ∀ x, NoDraw (h x))
    (own : ∀ x, Avoids (owner · ≠ some x) (h x)) (p : Prog Q R α) :
    (Env.random ν).law (p.via h) = (Env.random fun x => (Env.random ν).law (h x)).law p :=
  law_on (C := fun x z => owner z = some x) nd own (fun _ _ _ a b => Option.some.inj (a.symm.trans b)) p
/-- The same, with the laws of the routines named. -/
theorem law_eq {C : Q → Z → Prop} {h : (x : Q) → Prog Z V (R x)} (nd : ∀ x, NoDraw (h x)) (own : ∀ x, Avoids (¬ C x ·) (h x))
    (apart : ∀ x x' z, C x z → C x' z → x = x') {μ : (x : Q) → PMF (R x)} (e : ∀ x, lazy ν (h x) (fun _ => none) = μ x)
    (p : Prog Q R α) : (Env.random ν).law (p.via h) = (Env.random μ).law p := by
  rw [law_on nd own apart]; congr 2; funext x; rw [Env.law_random, e]

theorem lazy_call (z : Z) (f : V z → α) : lazy ν (f <$> call z) (fun _ => none) = (ν z).map f := rfl
/-- Points under other names, with their answers read through a map. -/
theorem rename {e : Q → Z} (he : Injective e) (m : (x : Q) → V (e x) → R x) {μ : (x : Q) → PMF (R x)}
    (hm : ∀ x, (ν (e x)).map (m x) = μ x) (p : Prog Q R α) :
    (Env.random ν).law (p.via fun x => m x <$> call (e x)) = (Env.random μ).law p :=
  law_eq (C := fun x z => z = e x) (h := fun x => m x <$> call (e x)) (fun _ _ => trivial) (fun _ => ⟨fun c => c rfl, fun _ => trivial⟩)
    (fun _ _ _ a b => he (a.symm.trans b)) (fun x => (lazy_call _ _).trans (hm x)) p
/-- One oracle as two: the points that s marks go to the second. -/
def split (s : Z → Prop) (z : Z) : Prog (Z ⊕ Z) (Two (fun _ => Y) fun _ => Y) Y :=
  if s z then call (R := Two (fun _ => Y) fun _ => Y) (.inr z) else call (R := Two (fun _ => Y) fun _ => Y) (.inl z)
theorem law_split (μ : PMF Y) (s : Z → Prop) (p : Prog Z (fun _ => Y) α) :
    (Core.beside (.random fun _ => μ) (.random fun _ => μ)).law (p.via (split s)) = (Env.random fun _ => μ).law p := by
  rw [Vrf.Core.Proof.law_random_two]
  refine law_eq (C := fun x z => z = .inl x ∨ z = .inr x) (fun x => ?_) (fun x => ?_) ?_ (fun x => ?_) p
  · unfold split; split_ifs <;> exact fun _ => trivial
  · unfold split; split_ifs <;> exact ⟨by simp, fun _ => trivial⟩
  · rintro x x' z (rfl | rfl) (c | c) <;> simp_all
  · unfold split; split_ifs <;> exact PMF.bind_pure _
/-- The answer at a point z passes through f, which reads the private cell of z, if it has one. -/
def patched (cell : Z → Option Z') (f : (z : Z) → (c : Z') → V z → V' c → V z) (z : Z) : Prog (Z ⊕ Z') (Two V V') (V z) := do
  let σ ← call (R := Two V V') (.inl z)
  match cell z with
  | some c => f z c σ <$> call (R := Two V V') (.inr c)
  | none => pure σ
theorem law_patched (ν' : (z : Z') → PMF (V' z)) {cell : Z → Option Z'} {f : (z : Z) → (c : Z') → V z → V' c → V z}
    (one : ∀ z z' c, cell z = some c → cell z' = some c → z = z')
    (keep : ∀ z c, cell z = some c → (ν z).bind (fun σ => (ν' c).map (f z c σ)) = ν z) (p : Prog Z V α) :
    (Env.random ν).law (aside ν' (p.via (patched cell f))) = (Env.random ν).law p := by
  rw [Vrf.Core.Proof.law_aside, Vrf.Core.Proof.law_random_two]
  refine law_eq (C := fun x z => z = .inl x ∨ ∃ c, cell x = some c ∧ z = .inr c) (h := patched cell f) (fun x σ => ?_) (fun x => ⟨by simp, fun σ => ?_⟩) ?_
    (fun x => ?_) p
  · show NoDraw (match cell x with | some c => _ | none => _)
    cases cell x <;> first | trivial | exact fun _ => trivial
  · show Avoids _ (match cell x with | some c => _ | none => _)
    cases cell x <;> first | trivial | exact ⟨by simp, fun _ => trivial⟩
  · rintro x x' z (rfl | ⟨c, e, rfl⟩) (l | ⟨c', e', l⟩)
    · exact Sum.inl.inj l
    · cases l
    · cases l
    · cases l; exact one _ _ _ e e'
  · unfold patched
    cases e : cell x with
    | none => exact PMF.bind_pure _
    | some c =>
      refine .trans (congrArg (ν x).bind (funext fun σ => ?_)) (keep x c e)
      exact lazy_ask_none (z := Sum.inr c) _ (Core.Proof.up_ne Sum.inr_ne_inl)
end Vrf.Apart
