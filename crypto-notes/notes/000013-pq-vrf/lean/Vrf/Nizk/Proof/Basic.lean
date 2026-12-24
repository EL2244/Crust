import Vrf.Nizk.Statement
import Common.Tools.OracleTable
import Common.OracleGames.Proof.RelayComp
import Common.Hops.Proof.Basic
/-! # Algebra of programs, and the environment `rom` -/
noncomputable section
namespace Vrf.Nizk
open Classical Common Function

section General
variable {Q Q' α β σ τ : Type} {R : Q → Type} {R' : Q' → Type}
theorem leaves_mono {A B : α → Prop} {p : Prog Q R α} (h : Leaves A p) (i : ∀ a, A a → B a) : Leaves B p := by
  induction p with
  | ret a => exact i a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
theorem leaves_and {A B : α → Prop} {p : Prog Q R α} (h : Leaves A p) (h' : Leaves B p) : Leaves (fun a => A a ∧ B a) p := by
  induction p with
  | ret a => exact ⟨h, h'⟩
  | draw q k ih => exact fun b => ih b (h b) (h' b)
  | ask x k ih => exact fun b => ih b (h b) (h' b)
theorem leaves_pure {A : α → Prop} {a : α} : Leaves A (pure a : Prog Q R α) ↔ A a := Iff.rfl
theorem leaves_map_iff {B : β → Prop} {f : α → β} {p : Prog Q R α} : Leaves B (f <$> p) ↔ Leaves (fun a => B (f a)) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact forall_congr' ih
  | ask x k ih => exact forall_congr' ih
theorem leaves_via {A : α → Prop} {p : Prog Q R α} (h : Leaves A p) (g : (x : Q) → Prog Q' R' (R x)) : Leaves A (p.via g) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact Hop.leaves_bind (Hop.leaves_true _) fun r _ => ih r (h r)
/-- What each step of a host keeps is kept by the run. -/
theorem leaves_serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {Inv : σ → Prop}
    (keep : ∀ x s, Inv s → Leaves (fun r => Inv r.2) (h x s)) (p : Prog Q R α) {s : σ} (hs : Inv s) :
    Leaves (fun r => Inv r.2) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hs
  | draw q k ih => exact fun b => ih b hs
  | ask x k ih => exact Hop.leaves_bind (keep x s hs) fun r hr => ih r.1 hr
theorem leaves_served {A : α → Prop} {p : Prog Q R α} (hp : Leaves A p) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) :
    Leaves (fun r => A r.1) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hp
  | draw q k ih => exact fun b => ih b (hp b) s
  | ask x k ih => exact Hop.leaves_bind (Hop.leaves_true _) fun r _ => ih r.1 (hp _) r.2
theorem bind_congr_leaves {A : α → Prop} {p : Prog Q R α} (h : Leaves A p) {f g : α → Prog Q R β} (e : ∀ a, A a → f a = g a) :
    p >>= f = p >>= g := by
  induction p with
  | ret a => exact e a h
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b (h b))
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun b => ih b (h b))
theorem map_congr_leaves {A : α → Prop} {p : Prog Q R α} (h : Leaves A p) {f g : α → β} (e : ∀ a, A a → f a = g a) :
    f <$> p = g <$> p := bind_congr_leaves h fun a ha => congrArg Prog.ret (e a ha)
/-- A host seen through a map of its states, on the states that meet an invariant. -/
theorem serve_abs_inv (abs : σ → τ) {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {h' : (x : Q) → τ → Prog Q' R' (R x × τ)}
    {Inv : σ → Prop} (keep : ∀ x s, Inv s → Leaves (fun r => Inv r.2) (h x s))
    (e : ∀ x s, Inv s → (fun r => (r.1, abs r.2)) <$> h x s = h' x (abs s)) (p : Prog Q R α) {s : σ} (hs : Inv s) :
    (fun r => (r.1, abs r.2)) <$> p.serve h s = p.serve h' (abs s) := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b hs)
  | ask x k ih =>
    show _ <$> (h x s >>= _) = h' x (abs s) >>= _
    rw [← e x s hs, _root_.map_bind, bind_map_left]
    exact bind_congr_leaves (keep x s hs) fun r hr => ih r.1 hr
/-- A host whose answers do not depend on its state, on the states that meet an invariant. -/
theorem serve_fst {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {g : (x : Q) → Prog Q' R' (R x)} {Inv : σ → Prop}
    (keep : ∀ x s, Inv s → Leaves (fun r => Inv r.2) (h x s)) (e : ∀ x s, Inv s → Prod.fst <$> h x s = g x)
    (p : Prog Q R α) {s : σ} (hs : Inv s) : Prod.fst <$> p.serve h s = p.via g := by
  have := serve_abs_inv (fun _ => ()) (h' := fun x u => (·, u) <$> g x) keep
    (fun x s hs => by rw [← e x s hs, Functor.map_map]) p hs
  rw [serve_still] at this
  simpa using congrArg (Prod.fst <$> ·) this
variable (E : Env Q R)
theorem law_leaves {A : α → Prop} {p : Prog Q R α} (h : Leaves A p) : ∀ a ∈ (E.law p).support, A a := by
  intro a ha
  simp only [Env.law, PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image] at ha
  obtain ⟨s, _, r, hr, rfl⟩ := ha
  exact lawWith_leaves h s r hr
theorem pr_mono_leaves {p : Prog Q R α} {A B : α → Prop} (h : Leaves (fun a => A a → B a) p) : E.Pr (A <$> p) ≤ E.Pr (B <$> p) :=
  E.pr_mono_map p (law_leaves E h)
theorem pr_le_add_leaves {p : Prog Q R α} {A B C : α → Prop} (h : Leaves (fun a => A a → B a ∨ C a) p) :
    E.Pr (A <$> p) ≤ E.Pr (B <$> p) + E.Pr (C <$> p) := E.pr_le_add_of_imp p (law_leaves E h)
theorem pr_pure (a : Prop) : E.Pr (pure a) = if a then 1 else 0 := by
  rw [Env.Pr, Env.law_pure, PMF.pure_apply]; by_cases h : a <;> simp [h]
theorem pr_zero {p : Prog Q R Prop} (h : Leaves Not p) : E.Pr p = 0 := by
  rw [Env.Pr, (PMF.apply_eq_zero_iff _ _).2 fun m => law_leaves E h _ m trivial]; rfl
theorem pr_one {p : Prog Q R Prop} (h : Leaves id p) : E.Pr p = 1 := by
  have := E.pr_not p
  rw [pr_zero E (leaves_map_iff.2 (leaves_mono h fun a ha n => n ha))] at this; linarith
/-- Counts of calls under a host whose steps cost `k i` for a call of the kind `i`. -/
theorem calls_serve {ι : Type} (I : Finset ι) (c : ι → Q → Bool) (k : ι → ℕ) {o' : Q' → Bool}
    {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x s, Law.Calls o' (h x s) (∑ i ∈ I, k i * (c i x).toNat))
    {p : Prog Q R α} {m : ι → ℕ} (hp : ∀ i ∈ I, Law.Calls (c i) p (m i)) (s : σ) :
    Law.Calls o' (p.serve h s) (∑ i ∈ I, k i * m i) := by
  induction p generalizing s m with
  | ret a => trivial
  | draw q f ih => exact fun b hb => ih b (fun i hi => hp i hi b hb) s
  | ask x f ih =>
    refine Hop.calls_le (hh x s) (fun r => ih r.1 (fun i hi => (hp i hi).2 r.1) r.2) (le_of_eq ?_)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi => by rw [← mul_add, Nat.add_sub_cancel' (hp i hi).1]
theorem calls_serve_one {o : Q → Bool} {o' : Q' → Bool} {k n : ℕ} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (hh : ∀ x s, Law.Calls o' (h x s) (k * (o x).toNat)) {p : Prog Q R α} (hp : Law.Calls o p n) (s : σ) :
    Law.Calls o' (p.serve h s) (k * n) := by
  simpa using calls_serve (Finset.univ : Finset Unit) (fun _ => o) (fun _ => k) (h := h) (by simpa using hh)
    (m := fun _ => n) (fun _ _ => hp) s
/-- A host that never makes a marked call. -/
theorem calls_serve_zero {o' : Q' → Bool} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x s, Law.Calls o' (h x s) 0)
    (p : Prog Q R α) (s : σ) : Law.Calls o' (p.serve h s) 0 := by
  simpa using calls_serve (∅ : Finset Unit) (fun _ _ => true) (fun _ => 0) (h := h) (by simpa using hh)
    (m := fun _ => 0) (p := p) (by simp) s
theorem calls_via_zero {o' : Q' → Bool} {g : (x : Q) → Prog Q' R' (R x)} (hg : ∀ x, Law.Calls o' (g x) 0) (p : Prog Q R α) :
    Law.Calls o' (p.via g) 0 := by
  have := calls_serve_zero (o' := o') (h := fun x (s : Unit) => (·, s) <$> g x) (fun x _ => Law.calls_map.2 (hg x)) p ()
  rwa [serve_still, Law.calls_map] at this
theorem calls_via_one {o : Q → Bool} {o' : Q' → Bool} {n : ℕ} {g : (x : Q) → Prog Q' R' (R x)}
    (hg : ∀ x, Law.Calls o' (g x) (o x).toNat) {p : Prog Q R α} (hp : Law.Calls o p n) : Law.Calls o' (p.via g) n := by
  simpa using Hop.calls_via (k := 1) hp (by simpa using hg)
end General

variable {G Z α β σ : Type} {RG : G → Type} {V : Z → Type}
@[simp] theorem own_pure (a : α) : (own (pure a : Prog Z V α) : World RG V α) = pure a := rfl
@[simp] theorem own_bind (p : Prog Z V α) (f : α → Prog Z V β) : (own (p >>= f) : World RG V β) = own p >>= fun a => own (f a) :=
  via_bind _ _ _
@[simp] theorem own_map (f : α → β) (p : Prog Z V α) : (own (f <$> p) : World RG V β) = f <$> own p := via_map _ _ _
@[simp] theorem own_call (z : Z) : (own (call z : Prog Z V (V z)) : World RG V _) = call (Sum.inr z) := via_call _ _
@[simp] theorem own_sample (l : PMF α) : (own (sample l : Prog Z V α) : World RG V α) = sample l := rfl
theorem own_serve {Q : Type} {R : Q → Type} (h : (x : Q) → σ → Prog Z V (R x × σ)) (p : Prog Q R α) (s : σ) :
    (own (p.serve h s) : World RG V _) = p.serve (fun x s => own (h x s)) s := via_serve _ _ _ _
theorem leaves_own {A : α → Prop} {p : Prog Z V α} (h : Leaves A p) : Leaves A (own p : World RG V α) := leaves_via h _
theorem calls_own {p : Prog Z V α} {n : ℕ} (h : Law.Calls (fun _ => true) p n) : Law.Calls Sum.isRight (own p : World RG V α) n :=
  calls_via_one (fun _ => Hop.calls_one _) h
theorem calls_own_left {o : G → Bool} (p : Prog Z V α) : Law.Calls (Sum.elim o fun _ => false) (own p : World RG V α) 0 :=
  calls_via_zero (g := fun z => call (R := Two RG V) (Sum.inr z)) (fun _ => Hop.calls_call _ le_rfl) p
@[simp] theorem record_fst (p : Prog Z V α) (L : Log V) : Prod.fst <$> record p L = p :=
  (serve_fst (Inv := fun _ => True) (g := call) (fun _ _ _ => Hop.leaves_true _) (fun _ _ _ => by simp) p trivial).trans (via_self p)
theorem calls_record {o : Z → Bool} {p : Prog Z V α} {n : ℕ} (h : Law.Calls o p n) (L : Log V) : Law.Calls o (record p L) n := by
  rwa [← record_fst p L, Law.calls_map] at h

/-! ## The environment `rom` -/
variable (E : Env G RG) (ν : (z : Z) → PMF (V z))
theorem lawWith_rom (p : World RG V α) (s : E.σ) (T : Tab V) : lawWith (rom E ν).answer p (s, T) =
    (lawWith E.answer (p.serve (keeps ν) T) s).map fun r => (r.1.1, r.2, r.1.2) := by
  induction p generalizing s T with
  | ret a => exact (PMF.pure_map (fun r : (α × Tab V) × E.σ => (r.1.1, r.2, r.1.2)) ((a, T), s)).symm
  | draw q k ih => exact (congrArg q.bind (funext fun b => ih b s T)).trans (PMF.map_bind ..).symm
  | ask x k ih =>
    rcases x with g | z
    · simp only [lawWith, rom, PMF.bind_map]
      exact (congrArg (E.answer g s).bind (funext fun r => ih r.1 r.2 T)).trans (PMF.map_bind ..).symm
    · cases e : T z with
      | some v =>
        simp only [lawWith, rom, Env.random, e, Prog.serve, keeps, PMF.pure_map, PMF.pure_bind]
        exact ih v s T
      | none =>
        simp only [lawWith, rom, Env.random, e, Prog.serve, keeps, PMF.bind_map]
        exact (congrArg (ν z).bind (funext fun v => ih v s _)).trans (PMF.map_bind ..).symm
/-- The system's random oracles may be run by the program itself. -/
theorem rom_law (p : World RG V α) : (rom E ν).law p = E.law (aside ν p) := by
  unfold Env.law aside
  refine (PMF.bind_map E.start _ _).trans (congrArg E.start.bind (funext fun s => ?_))
  rw [lawWith_map]
  exact (congrArg _ (lawWith_rom E ν p s _)).trans ((PMF.map_comp ..).trans (Eq.symm (PMF.map_comp ..)))
theorem rom_pr (p : World RG V Prop) : (rom E ν).Pr p = E.Pr (aside ν p) := by rw [Env.Pr, rom_law, Env.Pr]
theorem law_abs {Q : Type} {R : Q → Type} {E E' : Env Q R} (abs : E.σ → E'.σ) (h0 : E.start.map abs = E'.start)
    (e : ∀ x s, (E.answer x s).map (fun r => (r.1, abs r.2)) = E'.answer x (abs s)) (p : Prog Q R α) : E.law p = E'.law p := by
  unfold Env.law
  rw [← h0, PMF.bind_map]
  refine congrArg E.start.bind (funext fun s => ?_)
  simp only [Function.comp, ← lawWith_abs abs e, PMF.map_comp]; rfl
theorem rom_inl (g : G) (u : E.σ × Tab V) :
    (rom E ν).answer (.inl g) u = (E.answer g u.1).map fun r => (r.1, (r.2, u.2)) := rfl
theorem rom_inr (z : Z) (u : E.σ × Tab V) :
    (rom E ν).answer (.inr z) u = (ro ν z u.2).map fun r => (r.1, (u.1, r.2)) := rfl
/-- A random oracle seen through a map of tables that commutes with one new entry. -/
theorem ro_abs {Y τ : Type} {U : Y → Type} {μ : (y : Y) → PMF (U y)} {z : Z} {y : Y} (m : V z → U y) (hm : (ν z).map m = μ y)
    {T : Tab V} {T' : Tab U} (a : Tab V → τ) (b : Tab U → τ) (h : T' y = (T z).map m) (h0 : a T = b T')
    (h1 : ∀ v, a (update T z (some v)) = b (update T' y (some (m v)))) :
    (ro ν z T).map (fun r => (m r.1, a r.2)) = (ro μ y T').map fun r => (r.1, b r.2) := by
  cases e : T z with
  | some v => rw [ro_some ν e, ro_some μ (h.trans (by rw [e]; rfl)), PMF.pure_map, PMF.pure_map, h0]
  | none =>
    rw [ro_none ν e, ro_none μ (h.trans (by rw [e]; rfl)), ← hm, PMF.map_comp, PMF.map_comp, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun v => congrArg (Prod.mk _) (h1 v))
/-- Random oracles beside random oracles are random oracles on both families. -/
theorem rom_random (μ : (g : G) → PMF (RG g)) (p : World RG V α) :
    (rom (Env.random μ) ν).law p = (Env.random (laws μ ν)).law p := by
  let j (u : Tab RG × Tab V) : Tab (Two RG V) := fun | .inl g => u.1 g | .inr z => u.2 z
  refine law_abs (E := rom (Env.random μ) ν) (E' := Env.random (laws μ ν)) j ?_ (fun x (u : Tab RG × Tab V) => ?_) p
  · exact (PMF.map_comp ..).trans ((PMF.pure_map ..).trans (congrArg PMF.pure (funext fun x => by cases x <;> rfl)))
  · rcases x with g | z
    · refine (PMF.map_comp ..).trans ((ro_abs μ (μ := laws μ ν) (y := .inl g) id (PMF.map_id _) (T := u.1) (T' := j u)
        (fun T => j (T, u.2)) id (by simp [j]) rfl fun v => funext fun y => ?_).trans (PMF.map_id _))
      rcases y with y | y
      · by_cases h : y = g
        · subst h; simp [j]
        · simp [j, h]
      · simp [j]
    · refine (PMF.map_comp ..).trans ((ro_abs ν (μ := laws μ ν) (y := .inr z) id (PMF.map_id _) (T := u.2) (T' := j u)
        (fun T => j (u.1, T)) id (by simp [j]) rfl fun v => funext fun y => ?_).trans (PMF.map_id _))
      rcases y with y | y
      · simp [j]
      · by_cases h : y = z
        · subst h; simp [j]
        · simp [j, h]
theorem rom_random_pr (μ : (g : G) → PMF (RG g)) (p : World RG V Prop) :
    (rom (Env.random μ) ν).Pr p = (Env.random (laws μ ν)).Pr p := by rw [Env.Pr, rom_random, Env.Pr]
end Vrf.Nizk
