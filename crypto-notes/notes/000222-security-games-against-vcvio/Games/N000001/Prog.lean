import Common.Oracle
import Games.Dice
/-! The programs of note 000001 are those of note 000005 under other names. -/
open Sylvanite Common
namespace Games.N000001
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}

def up : Prog Q R α → Comp Q R α
  | .ret a => .pure a
  | .draw p k => .sample p fun b => up (k b)
  | .ask x k => .query x fun r => up (k r)

def down : Comp Q R α → Prog Q R α
  | .pure a => .ret a
  | .sample p k => .draw p fun b => down (k b)
  | .query x k => .ask x fun r => down (k r)

@[simp] theorem down_up (p : Prog Q R α) : down (up p) = p := by induction p <;> simp_all [up, down]
@[simp] theorem up_down (p : Comp Q R α) : up (down p) = p := by induction p <;> simp_all [up, down]

/-- The two types are isomorphic. -/
theorem up_bijective : Function.Bijective (up : Prog Q R α → _) := (Equiv.mk up down down_up up_down).bijective

/-- `bind` is kept. -/
theorem up_bind (p : Prog Q R α) (f : α → Prog Q R β) : up (p >>= f) = (up p).bind fun a => up (f a) := by
  change up (p.bind f) = _
  induction p <;> simp_all [up, Prog.bind, Comp.bind]

theorem up_map (f : α → β) (p : Prog Q R α) : up (f <$> p) = (up p).bind fun a => .pure (f a) := up_bind p _
theorem up_pure (a : α) : up (pure a : Prog Q R α) = .pure a := rfl
theorem up_sample (p : PMF α) : up (sample p : Prog Q R α) = .sample p .pure := rfl
theorem up_call (x : Q) : up (call x : Prog Q R _) = .query x .pure := rfl

/-- `lawWith` is `run`. -/
theorem lawWith_eq (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog Q R α) (s : σ) : lawWith h p s = (up p).run h s := by
  induction p generalizing s <;> simp_all [up, lawWith, Comp.run]

/-- `serve` is `sim`. -/
theorem up_serve (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α) (s : σ) :
    up (p.serve h s) = (up p).sim (fun x s => up (h x s)) s := by
  induction p generalizing s with
  | ask x k ih => exact (up_bind _ _).trans (congrArg _ (funext fun r => ih _ _))
  | _ => simp_all [up, Prog.serve, Comp.sim]

/-- `via` is `subst`. -/
theorem up_via (h : (x : Q) → Prog Q' R' (R x)) (p : Prog Q R α) : up (p.via h) = (up p).subst fun x => up (h x) := by
  induction p with
  | ask x k ih => exact (up_bind _ _).trans (congrArg _ (funext ih))
  | _ => simp_all [up, Prog.via, Comp.subst]

/-- `fixed` is `eval`. -/
theorem fixed_eq (g : (x : Q) → R x) (p : Prog Q R α) : fixed g p = (up p).eval g := by
  induction p <;> simp_all [up, fixed, Comp.eval]

/-- `NoDraw` is `Det`. -/
theorem noDraw_iff (p : Prog Q R α) : NoDraw p ↔ (up p).Det := by
  induction p with
  | ret a => exact ⟨fun _ => .pure a, fun _ => trivial⟩
  | draw => exact ⟨False.elim, nofun⟩
  | ask x k ih => exact ⟨fun h => .query _ _ fun r => (ih r).1 (h r), fun h => by cases h with | query _ _ h => exact fun r => (ih r).2 (h r)⟩

/-- `Calls` is `Cost`. -/
theorem calls_iff (o : Q → Bool) (p : Prog Q R α) (n : ℕ) : p.Calls o n ↔ (up p).Cost (fun x => (o x).toNat) n := by
  induction p generalizing n with
  | ret a => exact ⟨fun _ => .pure _ _, fun _ => trivial⟩
  | draw p k ih =>
    exact ⟨fun h => .sample _ _ _ fun b => (ih b _).1 (h b), fun h => by cases h with | sample _ _ _ h => exact fun b => (ih b _).2 (h b)⟩
  | ask x k ih =>
    constructor
    · rintro ⟨h0, h⟩
      rw [show n = (o x).toNat + (n - (o x).toNat) by omega]; exact .query _ _ _ fun r => (ih r _).1 (h r)
    · intro h
      simp only [up] at h
      generalize hc : Comp.query x (fun i => up (k i)) = c at h
      cases h with
      | pure => cases hc
      | sample => cases hc
      | query q' k' n' h => cases hc; exact ⟨by simp, fun u => by simpa using (ih u _).2 (h u)⟩

/-- The count along possible paths asks less. -/
theorem lawCalls_of_cost (o : Q → Bool) (p : Prog Q R α) (n : ℕ) (h : (up p).Cost (fun x => (o x).toNat) n) : Law.Calls o p n := by
  rw [← calls_iff] at h
  induction p generalizing n with
  | ret => trivial
  | draw p k ih => exact fun b _ => ih b _ (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r _ (h.2 r)⟩

open Classical

theorem get_cons (L : Log Q R) (x : Q) (v : R x) : Function.update L.get x (some v) = Log.get (⟨x, v⟩ :: L : Log Q R) := by
  funext y; by_cases e : y = x
  · subst e; simp [Log.get]
  · rw [Function.update_of_ne e]; exact (List.dlookup_cons_ne L ⟨x, v⟩ e).symm

/-- `lazy` is the lazy oracle `ro`. -/
theorem lazy_eq (ν : (z : Q) → PMF (R z)) (p : Prog Q R α) (L : Log Q R) : lazy ν p L.get = ((up p).run (ro ν) L).map Prod.fst := by
  induction p generalizing L with
  | ret a => simp [up, lazy, Comp.run, PMF.pure_map]
  | draw p k ih => simp [up, lazy, Comp.run, PMF.map_bind, ih]
  | ask x k ih =>
    simp only [up, lazy, Comp.run, ro]
    cases h : L.get x with
    | some v => simp [ih]
    | none => simp only [PMF.map_bind, PMF.bind_map]; exact congrArg _ (funext fun v => by rw [get_cons]; exact ih _ _)

/-- The law of a program of note 000005 in an environment. -/
noncomputable def law (E : Env Q R) (c : Comp Q R α) : PMF α := E.start.bind fun s => (c.run E.answer s).map Prod.fst

theorem law_eq (E : Env Q R) (p : Prog Q R α) : E.law p = law E (up p) := by simp only [Env.law, law, lawWith_eq]

/-- `Env.random` is the lazy oracle. -/
theorem law_random [i : DecidableEq Q] (ν : (z : Q) → PMF (R z)) (c : Comp Q R α) : law (.random ν) c = rom ν c := by
  obtain rfl : i = fun _ _ => propDecidable _ := Subsingleton.elim ..
  suffices ∀ L : Log Q R, (c.run (Env.random ν).answer L.get).map Prod.fst = (c.run (ro ν) L).map Prod.fst from
    (PMF.pure_bind ..).trans (this [])
  induction c with
  | pure a => intro; simp [Comp.run, PMF.pure_map]
  | sample p k ih => intro; simp only [Comp.run, PMF.map_bind, ih]
  | query x k ih =>
    intro L
    simp only [Comp.run, PMF.map_bind, ro, Env.random]
    cases h : L.get x with
    | some v => simp only [PMF.pure_bind]; exact ih v L
    | none => simp only [PMF.bind_map]; exact congrArg _ (funext fun v => by simp only [Function.comp, get_cons]; exact ih _ _)

/-- `Env.fixed` is `eval`. -/
theorem law_fixed (g : (x : Q) → R x) (c : Comp Q R α) : law (.fixed g) c = c.eval g := by
  refine (PMF.pure_bind ..).trans ?_
  induction c <;> simp_all [Comp.run, Comp.eval, Env.fixed, PMF.pure_map, PMF.map_bind]

/-- A proposition as a bit. -/
noncomputable def bit (c : Comp Q R Prop) : Comp Q R Bool := c.bind fun P => .pure (decide P)

theorem law_bind_pure (E : Env Q R) (c : Comp Q R α) (f : α → β) : law E (c.bind fun a => .pure (f a)) = (law E c).map f := by
  simp [law, run_bind, Comp.run, ← PMF.bind_pure_comp, Function.comp_def]

/-- `Env.Pr` is the mass of `true`. -/
theorem pr_eq (E : Env Q R) (p : Prog Q R Prop) : E.Pr p = (law E (bit (up p)) true).toReal := by
  rw [Env.Pr, law_eq, bit, law_bind_pure, PMF.map_apply, tsum_eq_single True] <;> simp +contextual

end Games.N000001
