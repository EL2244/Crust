import Vrf.Math.Tables
import Common.Ladder.Proof.Convolve
/-! # Values read at unread points of a random oracle are independent draws -/
noncomputable section
namespace Vrf.Math
open Classical Common Function
variable {Z Z' Y α β σ : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)}

/-- The program calls no point of C. -/
def Avoids (C : Z → Prop) : Prog Z V α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Avoids C (k b)
  | .ask z k => ¬ C z ∧ ∀ v, Avoids C (k v)
namespace Avoids
variable {C C' : Z → Prop} {p : Prog Z V α}
theorem pure (a : α) : Avoids C (Pure.pure a : Prog Z V α) := trivial
theorem call {z : Z} (h : ¬ C z) : Avoids C (call z : Prog Z V _) := ⟨h, fun _ => trivial⟩
theorem bind {f : α → Prog Z V β} (h : Avoids C p) (h' : ∀ a, Avoids C (f a)) : Avoids C (p >>= f) := by
  induction p with
  | ret a => exact h' a
  | draw d k ih => exact fun b => ih b (h b)
  | ask z k ih => exact ⟨h.1, fun v => ih v (h.2 v)⟩
theorem map (f : α → β) (h : Avoids C p) : Avoids C (f <$> p) := h.bind fun _ => trivial
theorem each {n : ℕ} {f : Fin n → Prog Z V α} (h : ∀ i, Avoids C (f i)) : Avoids C (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => trivial
theorem mono (h : Avoids C p) (i : ∀ z, C' z → C z) : Avoids C' p := by
  induction p with
  | ret a => trivial
  | draw d k ih => exact fun b => ih b (h b)
  | ask z k ih => exact ⟨fun c => h.1 (i z c), fun v => ih v (h.2 v)⟩
theorem via {V' : Z' → Type} {p : Prog Z' V' α} {r : (z : Z') → Prog Z V (V' z)} (h : ∀ z, Avoids C (r z)) :
    Avoids C (p.via r) := by
  induction p with
  | ret a => trivial
  | draw d k ih => exact ih
  | ask z k ih => exact (h z).bind ih
theorem calls {o : Z → Bool} (h : Avoids (o ·) p) : Law.Calls o p 0 := by
  induction p with
  | ret a => trivial
  | draw d k ih => exact fun b _ => ih b (h b)
  | ask z k ih => exact ⟨by simpa using h.1, fun v => by simpa using ih v (h.2 v)⟩
theorem keeps (h : Avoids C p) (T : Tab V) : ∀ r ∈ (lawWith (ro ν) p T).support, ∀ z, C z → r.2 z = T z := by
  induction p generalizing T with
  | ret a => intro r hr z _; obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; rfl
  | draw d k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (h b) T r hb
  | ask y k ih =>
    intro r hr z c
    obtain ⟨u, hu, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr
    rw [ih _ (h.2 _) _ r hb z c, (mem_ro ν hu).1, update_of_ne fun e : z = y => h.1 (e ▸ c)]
end Avoids

theorem lazy_seq (p : Prog Z V α) (f : α → Prog Z V β) (T : Tab V) :
    lazy ν (p >>= f) T = (lawWith (ro ν) p T).bind fun r => lazy ν (f r.1) r.2 := by
  simp only [lazy_eq_lawWith]
  exact (congrArg _ (Common.lawWith_bind p f T)).trans (PMF.map_bind ..)
/-- After a part that avoids C, the rest meets C as it was. -/
theorem lazy_after {C : Z → Prop} {p : Prog Z V α} (h : Avoids C p) {f : α → Prog Z V β} {F : α → PMF β} {T : Tab V}
    (e : ∀ a T', (∀ z, C z → T' z = T z) → lazy ν (f a) T' = F a) : lazy ν (p >>= f) T = (lazy ν p T).bind F := by
  rw [lazy_seq, lazy_eq_lawWith, PMF.bind_map]
  exact bind_congr_support _ fun r hr => e _ _ (h.keeps T r hr)
/-- On each table that is empty on C, the program has the law μ. -/
def FreshOn (ν : (z : Z) → PMF (V z)) (C : Z → Prop) (p : Prog Z V α) (μ : PMF α) : Prop :=
  ∀ T : Tab V, (∀ z, C z → T z = none) → lazy ν p T = μ
theorem FreshOn.read {C : Z → Prop} {μ : PMF Y} {p : Prog Z (fun _ => Y) α} (h : Avoids C p) {pt : α → Z} (c : ∀ a, C (pt a))
    (f : Y → β) : FreshOn (fun _ => μ) C (p >>= fun a => f <$> call (pt a)) (μ.map f) := fun T e => by
  rw [lazy_after h (F := fun _ => μ.map f), PMF.bind_const]
  intro a T' e'
  have : T' (pt a) = none := (e' _ (c a)).trans (e _ (c a))
  change lazy _ (.ask (pt a) fun v => .ret (f v)) T' = _
  simp only [lazy, this]; rfl
/-- Programs that are fresh on their own points and avoid those of the others give independent draws. -/
theorem FreshOn.each {n : ℕ} {C : Fin n → Z → Prop} {p : Fin n → Prog Z V α} {μ : Fin n → PMF α}
    (h : ∀ i, FreshOn ν (C i) (p i) (μ i)) (a : ∀ i j, i ≠ j → Avoids (C j) (p i)) :
    FreshOn ν (fun z => ∃ i, C i z) (each n p) (each n μ) := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro T e
    have all (s : Finset (Fin n)) : Avoids (fun z => ∃ i ∈ s, C i.succ z) (p 0) := by
      clear h ih
      have := fun i : Fin n => a 0 i.succ (Fin.succ_ne_zero i).symm
      generalize p 0 = u at this
      induction u with
      | ret => trivial
      | draw d k ih => exact fun b => ih b fun i => this i b
      | ask z k ih => exact ⟨fun ⟨i, _, c⟩ => (this i).1 c, fun v => ih v fun i => (this i).2 v⟩
    rw [each_succ, lazy_after (all .univ) (F := fun y => (Common.each n fun i => μ i.succ).map (Fin.cons y)),
      h 0 T fun z c => e z ⟨0, c⟩]
    · rfl
    intro y T' e'
    have := ih (fun i => h i.succ) (fun i j l => a _ _ fun m => l (Fin.succ_injective _ m)) T'
      fun z ⟨i, c⟩ => (e' z ⟨i, Finset.mem_univ _, c⟩).trans (e z ⟨_, c⟩)
    rw [← this, lazy_seq, lazy_eq_lawWith, PMF.map_comp]; rfl
theorem FreshOn.law {C : Z → Prop} {p : Prog Z V α} {μ : PMF α} (h : FreshOn ν C p μ) : (Env.random ν).law p = μ := by
  rw [Env.law_random]; exact h _ fun _ _ => rfl

/-- Points under other names. -/
theorem lazy_rename {μ : PMF Y} {e : Z → Z'} (he : Injective e) (p : Prog Z (fun _ => Y) α) (T : Z' → Option Y) :
    lazy (fun _ => μ) (p.via fun z => call (R := fun _ => Y) (e z)) T = lazy (fun _ => μ) p fun z => T (e z) := by
  induction p generalizing T with
  | ret a => rfl
  | draw d k ih => exact congrArg d.bind (funext fun b => ih b T)
  | ask z k ih =>
    change lazy _ (.ask (e z) fun v => (k v).via _) T = _
    simp only [lazy]
    cases T (e z) with
    | some v => exact ih v T
    | none =>
      refine congrArg μ.bind (funext fun v => (ih v _).trans (congrArg _ (funext fun y => ?_)))
      by_cases h : y = z
      · subst h; simp
      · rw [update_of_ne (he.ne h), update_of_ne h]
/-- A host whose state stays. -/
theorem serve_stays {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {s : σ}
    {g : (x : Q) → Prog Q' R' (R x)} (e : ∀ x, h x s = (·, s) <$> g x) (p : Prog Q R α) : p.serve h s = (·, s) <$> p.via g := by
  induction p with
  | ret a => rfl
  | draw d k ih => exact congrArg (Prog.draw d) (funext ih)
  | ask x k ih =>
    change (h x s).bind _ = ((g x).bind _).bind _
    rw [e, Law.map_bind, Law.bind_assoc]; exact congrArg _ (funext ih)
end Vrf.Math
