import Vrf.Qrom.Proof.Normal.Base
import Vrf.Qrom.Proof.Samples.Top
import Vrf.Qrom.Statement.Inner
import Common.OracleGames.Proof.Move
/-! # Tools for the inner hash: tables drawn ahead, two hosts around one program, and code around an attacker -/
noncomputable section
namespace Vrf.Qrom.Normal.Rows
open Classical Vrf.Core Function Vrf.Math
open Quantum (Still Tabled Attacker Code Tree Regs low aside_eq_low low_some low_none)
open Common hiding right low map_bind
open scoped ENNReal
variable {Q G Z Z' F Y X I J α β σ τ : Type} {R : Q → Type} {RG : G → Type} {V : Z → Type} {V' : Z' → Type}

/-! ## Tables drawn ahead -/
/-- Calls of private oracles sent through a map of points and a map of values. -/
def sent (e : Z → Z') (m : (z : Z) → V' (e z) → V z) : (c : G ⊕ Z) → Prog (G ⊕ Z') (Two RG V') (Two RG V c)
  | .inl x => call (Sum.inl x)
  | .inr z => m z <$> call (Sum.inr (e z))
theorem aside_sent {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)} {e : Z → Z'} {m : (z : Z) → V' (e z) → V z}
    (he : Injective e) (hm : ∀ z, (ν' (e z)).map (m z) = ν z) (p : Prog (G ⊕ Z) (Two RG V) α) :
    (aside ν' (p.via (sent e m))).Same (aside ν p) := by
  have key (T : Tab V) (T' : Tab V') (h : ∀ z, T z = (T' (e z)).map (m z)) : (low ν' (p.via (sent e m)) T').Same (low ν p T) := by
    induction p generalizing T T' with
    | ret a => rfl
    | draw d k ih => exact same_draw _ d _ _ fun b _ => ih b T T' h
    | ask c k ih =>
      rcases c with x | z
      · exact Prog.Same.call_right x fun r => ih r T T' h
      · change (low ν' (.ask (.inr (e z)) fun v => (k (m z v)).via (sent e m)) T').Same _
        have hz := h z
        cases h' : T' (e z) with
        | some v => rw [h'] at hz; rw [low_some _ _ h', low_some _ _ hz]; exact ih _ T T' h
        | none =>
          rw [h'] at hz; rw [low_none _ _ h', low_none _ _ hz, ← hm z]
          refine .trans (same_draw _ _ _ _ fun v _ => ih _ (update T z (some (m z v))) _ fun y => ?_)
            (Prog.Same.sample_map _ (m z) fun v => low ν (k v) (update T z (some v))).symm
          by_cases hy : y = z
          · subst hy; simp only [update_self, Option.map_some]
          · rw [update_of_ne hy, update_of_ne (he.ne hy), h y]
  rw [aside_eq_low, aside_eq_low]; exact key _ _ fun _ => rfl
/-- Private calls answered from a table. -/
def held (O : (z : Z) → V z) : (c : G ⊕ Z) → Prog G RG (Two RG V c) | .inl x => call x | .inr z => pure (O z)
theorem fixSide_eq (O : (z : Z) → V z) (p : Prog (G ⊕ Z) (Two RG V) α) : Quantum.fixSide O p = p.via (held O) := by
  induction p with
  | ret a => rfl
  | draw d k ih => exact congrArg _ (funext ih)
  | ask c k ih => rcases c with x | z; exacts [congrArg _ (funext ih), ih _]
theorem aside_iid [Fintype X] [Fintype Y] (ν : PMF Y) (p : Prog (G ⊕ X) (Two RG fun _ => Y) α) :
    (aside (fun _ => ν) p).Same (sample (Samples.iid X ν) >>= fun O => p.via (held O)) := fun _ h s => ext_mean fun φ => by
  rw [mean_lawWith_sample_seq]
  refine (Samples.mean_aside ν h φ p s).trans ?_
  simp only [fixSide_eq]; exact (tsum_fintype _).symm
theorem iid_unif [Fintype X] [Fintype Y] [Nonempty Y] [i : Fintype (X → Y)] : Samples.iid X (unif Y) = unif (X → Y) := by
  obtain rfl := Subsingleton.elim i Pi.instFintype
  ext O; simp [Samples.iid, ENNReal.inv_pow]
theorem iid_map [Fintype X] [Fintype Y] [Fintype β] (ν : PMF Y) (m : Y → β) :
    Samples.iid X (ν.map m) = (Samples.iid X ν).map (m ∘ ·) := by
  ext O
  simp only [Samples.iid, PMF.ofFintype_apply, PMF.map_apply, tsum_fintype]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.prod_ite_zero]
  simp only [Finset.mem_univ, forall_const, funext_iff, comp]
theorem aside_unif [Fintype X] [Fintype Y] [Nonempty Y] [Fintype (X → Y)] (p : Prog (G ⊕ X) (Two RG fun _ => Y) α) :
    (aside (fun _ => unif Y) p).Same (sample (unif (X → Y)) >>= fun O => p.via (held O)) := iid_unif (X := X) (Y := Y) ▸ aside_iid _ p
theorem law_aside (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z)) (p : Prog (Z ⊕ Z') (Two V V') α) :
    (Env.random ν).law (aside ν' p) = (Env.random (laws ν ν')).law p := by
  rw [Env.law_random, Env.law_random]
  exact (moved _ _ _ _ _ ν ν' p _ _).trans (congrArg₂ (lazy · p ·) (funext fun c => by cases c <;> rfl) (funext fun c => by cases c <;> rfl))
theorem law_renamed {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)} {e : Z → Z'} {m : (z : Z) → V' (e z) → V z}
    (he : Injective e) (hm : ∀ z, (ν' (e z)).map (m z) = ν z) (p : Prog Z V α) :
    (Env.random ν').law (p.via fun z => m z <$> call (e z)) = (Env.random ν).law p := by
  rw [Env.law_random, Env.law_random, ← lazy_renamed he hm p (fun _ => none) (fun _ => none) fun _ => rfl, renamed]
  exact congrArg (lazy _ · _) (by simpa using (congrArg (Prod.fst <$> ·) (serve_still (fun z => m z <$> call (e z)) p ())).symm)
def flat : (c : Z ⊕ F) → Two (fun _ => Y) (fun _ => Y) c → Y | .inl _, y => y | .inr _, y => y
/-- The oracle with the values of O at the points that own names. -/
def preset (own : Z → Option F) (O : F → Y) (z : Z) : Prog Z (fun _ => Y) Y := (own z).elim (call z) fun f => pure (O f)
/-- Finitely many points of a random oracle may be drawn at the start. -/
theorem law_ahead [Fintype F] [Fintype Y] [Nonempty Y] [Fintype (F → Y)] {own : Z → Option F} (h : ∀ z z' f, own z = some f → own z' = some f → z = z')
    (p : Prog Z (fun _ => Y) α) : (Env.random fun _ => unif Y).law p =
      (unif (F → Y)).bind fun O => (Env.random fun _ => unif Y).law (p.via (preset own O)) := by
  let e (z : Z) : Z ⊕ F := (own z).elim (.inl z) .inr
  have he : Injective e := fun z z' c => by
    simp only [e] at c
    cases a : own z <;> cases a' : own z' <;> simp only [a, a', Option.elim, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at c
    exacts [c, h _ _ _ a (c ▸ a')]
  rw [← law_renamed (V' := Two (fun _ => Y) fun _ => Y) (ν' := laws (fun _ => unif Y) fun _ => unif Y) he
    (m := fun z => flat (e z)) (fun z => by cases e z <;> exact PMF.map_id _) p, ← law_aside, (aside_unif _).env_law, Env.law_sample_seq]
  congr 1; funext O; rw [via_via]; congr 2; funext z
  simp only [e, preset]; cases own z <;> rfl
theorem law_fill (ν : (z : Z) → PMF (V z)) (g : (x : Q) → R x) (p : Prog Q R α) (f : α → Prog Z V β) :
    (Env.random ν).law (p.via (fun x => pure (g x)) >>= f) = (fixed g p).bind fun a => (Env.random ν).law (f a) := by
  induction p with
  | ret a => exact (PMF.pure_bind a fun a => (Env.random ν).law (f a)).symm
  | draw d k ih => exact (Env.law_sample_seq _ d _).trans ((congrArg d.bind (funext ih)).trans (PMF.bind_bind ..).symm)
  | ask x k ih => exact ih _

/-! ## Hosts -/
theorem serve_keep {h : (x : Q) → σ → Prog G RG (R x × σ)} {f : (x : Q) → Prog G RG (R x)} {s : σ} (e : ∀ x, h x s = (·, s) <$> f x)
    (p : Prog Q R α) : p.serve h s = (·, s) <$> p.via f := by
  induction p using Prog.induction_do with
  | hp a => rfl
  | hs β l k ih => simp only [serve_seq, serve_sample, via_bind, via_sample, bind_map_left, map_bind, ih]
  | hc x k ih => simp only [serve_seq, serve_call, via_bind, via_call, bind_map_left, map_bind, ih, e]
theorem fixed_serve (g : (x : G) → RG x) (h : (x : Q) → σ → Prog G RG (R x × σ)) (p : Prog Q R α) (s : σ) :
    fixed g (p.serve h s) = lawWith (fun x s => fixed g (h x s)) p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw d k ih => exact congrArg d.bind (funext fun b => ih b s)
  | ask x k ih => exact (fixed_seq g (h x s) _).trans (congrArg _ (funext fun r => ih r.1 r.2))
/-- Two hosts whose answers keep a relation on states, for a program that makes no call that c marks. -/
theorem mean_rel {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {c : Q → Bool} (T : σ → τ → Prop)
    (step : ∀ x s t (F : R x × σ → ℝ≥0∞) (F' : R x × τ → ℝ≥0∞), ¬ c x → T s t → (∀ r s' t', T s' t' → F (r, s') ≤ F' (r, t')) →
      mean (h x s) F ≤ mean (h' x t) F') {P : α → Prop} {φ φ'} (fin : ∀ a s t, P a → T s t → φ (a, s) ≤ φ' (a, t))
    {p : Prog Q R α} (hc : Law.Calls c p 0) (hP : Leaves P p) {s t} (i : T s t) :
    mean (lawWith h p s) φ ≤ mean (lawWith h' p t) φ' := by
  induction p generalizing s t with
  | ret a => simpa only [lawWith, mean_pure] using fin a s t hP i
  | draw d k ih => simp only [lawWith, mean_bind]; exact mean_mono _ fun b hb => ih b (hc b hb) (hP b) i
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    have e : c x = false := by simpa using hc.1
    exact step x s t _ _ (by simp [e]) i fun r s' t' j => ih r (by simpa [e] using hc.2 r) (hP r) j
theorem mean_rel' {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} (T : σ → τ → Prop)
    (step : ∀ x s t (F : R x × σ → ℝ≥0∞) (F' : R x × τ → ℝ≥0∞), T s t → (∀ r s' t', T s' t' → F (r, s') ≤ F' (r, t')) →
      mean (h x s) F ≤ mean (h' x t) F') {φ φ'} (fin : ∀ a s t, T s t → φ (a, s) ≤ φ' (a, t))
    (p : Prog Q R α) {s t} (i : T s t) : mean (lawWith h p s) φ ≤ mean (lawWith h' p t) φ' :=
  mean_rel T (fun x s t F F' _ => step x s t F F') (fun a s t _ => fin a s t) (Prog.Calls.none p 0).law (Hop.leaves_true p) i
/-- A host of the first calls, which passes private calls on. -/
def past (V : Z → Type) (h : (x : Q) → σ → Prog G RG (R x × σ)) : (c : Q ⊕ Z) → σ → Prog (G ⊕ Z) (Two RG V) (Two R V c × σ)
  | .inl x, s => left (h x s)
  | .inr z, s => (·, s) <$> call (R := Two RG V) (.inr z)
theorem low_left (ν : (z : Z) → PMF (V z)) (p : Prog G RG α) (f : α → Prog (G ⊕ Z) (Two RG V) β) (T) :
    low ν (left p >>= f) T = p >>= fun a => low ν (f a) T := by
  induction p with
  | ret a => rfl
  | draw d k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)
theorem serve_aside (ν : (z : Z) → PMF (V z)) (h : (x : Q) → σ → Prog G RG (R x × σ)) (p : Prog (Q ⊕ Z) (Two R V) α) (s : σ)
    (f : α × σ → Prog G RG β) : (aside ν p).serve h s >>= f = aside ν (p.serve (past V h) s >>= fun r => left (f r)) := by
  rw [aside_eq_low, aside_eq_low]
  generalize (fun _ => none : (z : Z) → Option (V z)) = T
  induction p generalizing T s with
  | ret a => exact (bind_pure _).symm.trans ((low_left ν (f (a, s)) pure T).symm.trans (congrArg (low ν · T) (bind_pure _)))
  | draw d k ih => exact congrArg _ (funext fun b => ih b s T)
  | ask c k ih =>
    rcases c with x | z
    · change ((h x s).bind _).bind f = low ν (((left (h x s)).bind _).bind _) T
      rw [Law.bind_assoc, Law.bind_assoc]
      exact (congrArg _ (funext fun r : R x × σ => ih r.1 r.2 T)).trans (low_left ν _ _ T).symm
    · change _ = low (R := RG) ν (.ask (.inr z) fun v => (k v).serve (past V h) s >>= fun r => left (f r)) T
      cases e : T z with
      | some v => rw [low_some _ _ e, low_some _ _ e]; exact ih _ s T
      | none => rw [low_none _ _ e, low_none _ _ e]; exact congrArg _ (funext fun v => ih v s _)

/-! ## Code around an attacker -/
section
variable {A : Attacker I Q R α} {c : Code I R α J RG β} {w o : Q → Bool} {q d h : ℕ} (hA : A.Meets w (Law.Plain o · 1) q d h)
include hA
theorem inside_same (hh : ∀ x s, o x → ∃ f, c.host x s = (·, s) <$> f) (j : J) : (c.run A.shadow j).Same ((A.inside c).shadow j) := by
  have stays {γ : Type} (f : Prog Q R γ) (n) (u : Law.Plain o f n) (s) : ∃ g : Prog G RG γ, f.serve c.host s = (·, s) <$> g := by
    induction f generalizing n with
    | ret a => exact ⟨.ret a, rfl⟩
    | draw => exact u.elim
    | ask x k ih =>
      obtain ⟨f, e⟩ := hh x s u.1
      choose g hg using fun r => ih r _ (u.2.2 r)
      exact ⟨f >>= g, by rw [Prog.ask_eq, serve_seq, serve_call, e]; simp only [bind_map_left, map_bind, hg]⟩
  refine .of_alike ((congrArg (Alike _) (Quantum.shadow_after (c.first j) _ A.start)).mpr ?_)
  exact Alike.bind_right _ fun y => Quantum.shadow_serve c.last (hA.2 y.1) (fun f v => Quantum.stays_of_eq (stays f _ v)) _ _
theorem inside_caps (hh : Law.Pointwise o all 1 c.host) (h0 : ∀ j, Law.Calls all (c.first j) 0)
    (h1 : ∀ x s, Law.Calls all (c.host x s) (w x).toNat) (h2 : ∀ a s, Law.Calls all (c.last a s) 0) : (A.inside c).Caps all 1 q d h := by
  have key {t : Tree A.S Q R α} {q d h} (u : t.Caps w (Law.Plain o · 1) q d h) (s) {n} (l : h ≤ n) :
      (t.serve c.host c.last s).Caps all (Law.Plain all · 1) q d n := by
    induction t generalizing q d h n s with
    | ret y => exact Quantum.caps_after.2 (Law.spends_of_calls (h2 y s) (by omega) fun _ _ _ => trivial)
    | draw p f ih => exact fun b hb => ih b (u b hb) s l
    | ask x f ih =>
      have := u.1
      exact Quantum.caps_after.2 (Law.spends_of_calls (h1 x s) (by omega) fun y _ _ => ih y.1 (u.2 y.1) y.2 (by omega))
    | act i op f ih => exact ⟨u.1, fun i => ih i (u.2 i) s l⟩
    | layer i f t ih => exact ⟨fun x => Quantum.plain_served hh (u.1 x) s, u.2.1, u.2.2.1, ih u.2.2.2 s l⟩
  exact ⟨hA.1, fun j => Quantum.caps_after.2 (Law.spends_of_calls (h0 j) (by omega) fun y _ _ => key (hA.2 y.1) _ (by omega))⟩
end
theorem le_of_within {p p' : PMF α} {φ : α → Prop} {η : ℝ} (u : Samples.Within (Core.mass p {a | φ a}) (Core.mass p' {a | φ a}) η) :
    mean p (fun a => ind (φ a)) ≤ mean p' (fun a => ind (φ a)) + .ofReal (2 * η) ∧
      mean p' (fun a => ind (φ a)) ≤ mean p (fun a => ind (φ a)) + .ofReal (2 * η) := by
  have key {p p' : PMF α} (l : Core.mass p {a | φ a} - Core.mass p' {a | φ a} ≤ 2 * η) (h : 0 ≤ 2 * η) :
      mean p (fun a => ind (φ a)) ≤ mean p' (fun a => ind (φ a)) + .ofReal (2 * η) := by
    rw [← ENNReal.ofReal_toReal (mean_ind_ne_top p φ), ← ENNReal.ofReal_toReal (mean_ind_ne_top p' φ),
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg h, mean_ind, mean_ind]
    exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.1 l)
  have h := (abs_nonneg _).trans u.2
  exact ⟨key (abs_le.1 u.2).2 h, key (by linarith [(abs_le.1 u.2).1]) h⟩
end Vrf.Qrom.Normal.Rows
