import Vrf.Lattice.Proof.Secrecy.Plan
import Vrf.Math.Apart
/-! # One program for all simulated games, and random oracles with one value drawn ahead -/
noncomputable section
namespace Vrf.Lattice.Secrecy
open Classical Common Core Quantum Streams Function
variable {P : Params} {G G' D J : Type} {RG : G → Type} {RG' : G' → Type}

/-- The calls of the simulated prover: the hash, and the claim with the digits of an input. -/
abbrev Told (P : Params) : Bytes ⊕ Input → Type := Two (fun _ => P.Stream) fun _ => Option Bytes × Bytes
def hand (H : Bytes → Prog G RG P.Stream) (sec : Input → Prog G RG (Option Bytes × Bytes)) : (c : Bytes ⊕ Input) → Prog G RG (Told P c)
  | .inl p => H p
  | .inr x => sec x
/-- The host of simCode at one key. -/
def simHost (H : Bytes → Prog G RG P.Stream) (sec : Input → Prog G RG (Option Bytes × Bytes)) (k : Public P) :
    (c : Bytes ⊕ Ask) → Notes P → Prog G RG (Reply P c × Notes P)
  | .inl p, s => (·, s) <$> lookup H s p
  | .inr (.output e), s => do pure (some (output (← H (hashIn P k.pk e.2 2 (← sec e.2).2))), s)
  | .inr (.act (.prove _ x rnd)), s => simProve H (fun x => Prod.fst <$> sec x) k x rnd s
  | .inr (.act (.corrupt _)), s => pure (none, s)
  | .inr (.peek e), _ => e.elim
/-- The attacker under the simulated prover with the key k. -/
def play (A : Player P Prop) (k : Public P) : Prog (Bytes ⊕ Input) (Told P) Prop := Prod.fst <$> (A fun _ => k.pk).serve
  (simHost (fun p => call (R := Told P) (.inl p)) (fun x => call (R := Told P) (.inr x)) k) ([], [])

theorem via_untilBody (g : (x : G) → Prog G' RG' (RG x)) (f : ℕ → Prog G RG (Verdict P)) (l : List ℕ) :
    (untilBody f l).via g = untilBody (fun a => (f a).via g) l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [untilBody, via_bind, via_ite, via_pure, via_map, ih]
theorem via_foldlM {α β : Type} (g : (x : G) → Prog G' RG' (RG x)) (f : β → α → Prog G RG β) (l : List α) (b : β) :
    (l.foldlM f b).via g = l.foldlM (fun b a => (f b a).via g) b := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih => simp only [List.foldlM_cons, via_bind, ih]
theorem via_simProve (g : (x : G) → Prog G' RG' (RG x)) (H : Bytes → Prog G RG P.Stream) (c : Input → Prog G RG (Option Bytes))
    (k x rnd s) : (simProve H c k x rnd s).via g = simProve (fun p => (H p).via g) (fun x => (c x).via g) k x rnd s := by
  unfold simProve
  split
  · rfl
  · simp only [via_bind]
    refine congrArg _ (funext fun σ => congrArg _ (funext fun o => ?_))
    cases o with
    | none => rfl
    | some c =>
      simp only [via_bind, via_untilBody, via_sample, via_pure, via_foldlM]
      refine congrArg _ (funext fun r => congrArg (· >>= _) (congrArg (List.foldlM · _ _) (funext₂ fun l v => ?_)))
      cases v <;> simp only [via_pure, via_map, via_sample]
theorem via_simHost (g : (x : G) → Prog G' RG' (RG x)) (H : Bytes → Prog G RG P.Stream) (sec : Input → Prog G RG (Option Bytes × Bytes))
    (k c s) : (simHost H sec k c s).via g = simHost (fun p => (H p).via g) (fun x => (sec x).via g) k c s := by
  rcases c with p | e | (⟨i, x, rnd⟩ | i) | e
  · simp only [simHost, lookup, via_map]; cases s.1.find? (·.1 = p) <;> rfl
  · simp only [simHost, via_bind, via_pure]
  · simp only [simHost, via_simProve, via_map]
  · rfl
  · exact e.elim
theorem run_eq (first : J → Prog G RG (Public P × D)) (H : Public P × D → Bytes → Prog G RG P.Stream)
    (sec : Public P × D → Input → Prog G RG (Option Bytes × Bytes)) (A : Player P Prop) (j : J) :
    (simCode first H sec).run A j = first j >>= fun k => (play A k.1).via (hand (H k) (sec k)) := by
  simp only [Code.run, play, via_map, via_serve, via_simHost, via_call, hand]
  refine (bind_map_left ..).trans (congrArg _ (funext fun k => ?_))
  have := serve_abs (fun s : Notes P => (k, s)) (h := simHost (H k) (sec k) k.1) (h' := (simCode first H sec).host) (fun c s => by
    rcases c with p | e | (⟨i, x, rnd⟩ | i) | e
    · exact Functor.map_map ..
    · exact (_root_.map_bind ..).trans (congrArg _ (funext fun _ => _root_.map_bind ..))
    · rfl
    · rfl
    · exact e.elim) (A fun _ => k.1.pk) ([], [])
  exact (congrArg (· >>= _) this.symm).trans (bind_map_left ..)

/-! ## One value drawn ahead -/
variable {Z α β : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)}
theorem lazy_mapped (m : (z : Z) → V z → V z) (p : Prog Z V α) (T : Tab V) (h : ∀ z, T z = none → m z = id) :
    lazy ν (p.via fun z => m z <$> call z) T = lazy ν p fun z => (T z).map (m z) := by
  induction p generalizing T with
  | ret a => rfl
  | draw d k ih => exact congrArg d.bind (funext fun b => ih b T h)
  | ask z k ih =>
    change lazy ν (.ask z fun v => (k (m z v)).via _) T = _
    cases e : T z with
    | some v => rw [lazy_ask_some _ e, lazy_ask_some k (v := m z v) (by simp [e])]; exact ih _ T h
    | none =>
      rw [lazy_ask_none _ e, lazy_ask_none k (by simp [e])]
      refine congrArg _ (funext fun v => ?_)
      rw [ih _ _ fun y c => h y (by by_cases l : y = z; exacts [l ▸ e, by rwa [update_of_ne l] at c]), h z e]
      refine congrArg _ (funext fun y => ?_)
      by_cases l : y = z
      · subst l; simp [h y e]
      · simp [update_of_ne l]
/-- The table with one value. -/
def pin (z : Z) (v : V z) : Tab V := update (fun _ => none) z (some v)
theorem law_pin (z : Z) (p : Prog Z V α) : (Env.random ν).law p = (ν z).bind fun v => lazy ν p (pin z v) := by
  rw [Env.law_random]; exact (Common.fill p rfl).symm
theorem law_mapped (z : Z) (m : (z : Z) → V z → V z) (h : ∀ y, y ≠ z → m y = id) (p : Prog Z V α) :
    (Env.random ν).law (p.via fun z => m z <$> call z) = (ν z).bind fun v => lazy ν p (pin z (m z v)) := by
  rw [law_pin z]
  refine congrArg _ (funext fun v => ?_)
  rw [lazy_mapped m p _ fun y c => h y fun l => by subst l; simp [pin] at c]
  refine congrArg _ (funext fun y => ?_)
  by_cases l : y = z
  · subst l; simp [pin]
  · simp [pin, update_of_ne l]
/-- A later call of the point gets that value. -/
theorem lazy_pin (z : Z) (v : V z) (a : Prog Z V β) (f : β → V z → Prog Z V α) :
    lazy ν (a >>= fun b => call z >>= f b) (pin z v) = lazy ν (a >>= fun b => call z >>= fun _ => f b v) (pin z v) := by
  rw [lazy_bind, lazy_bind]
  refine bind_congr_support _ fun r hr => ?_
  have e : r.2 z = some v := grows _ _ r hr z v (by simp [pin])
  exact (lazy_ask_some _ e).trans (lazy_ask_some (fun _ => f r.1 v) e).symm
/-- Routines with one value on each table may stand for each other. -/
theorem law_via_congr {Q : Type} {R : Q → Type} {h h' : (x : Q) → Prog Z V (R x)} (nd : ∀ x, NoDraw (h x)) (nd' : ∀ x, NoDraw (h' x))
    (e : ∀ g x, Hop.eval g (h x) = Hop.eval g (h' x)) (p : Prog Q R α) (T : Tab V) : lazy ν (p.via h) T = lazy ν (p.via h') T := by
  induction p generalizing T with
  | ret a => rfl
  | draw d k ih => exact congrArg d.bind (funext fun b => ih b T)
  | ask x k ih =>
    refine (swap (nd x) (nd' x) (fun g _ => by rw [Hop.fixed_eval g (nd x), Hop.fixed_eval g (nd' x), e]) _).trans ?_
    change lazy ν (h' x >>= _) T = lazy ν (h' x >>= _) T
    rw [lazy_bind, lazy_bind]; exact congrArg _ (funext fun r => ih _ _)
end Vrf.Lattice.Secrecy
