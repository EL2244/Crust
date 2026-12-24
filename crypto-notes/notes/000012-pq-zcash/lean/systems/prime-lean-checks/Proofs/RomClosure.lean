import Proofs.StepEquations
import Lean
import Proofs.Names
import LedgerSpec.Statement
import LedgerSpec.TickHistory
/-! Closure facts: on world the tests only refuse (le_world); every logged pair of lists comes from a product test (the class Sy, with instances for the program parts, and SyH for histories). -/
namespace PrimeDesign
variable {α β : Type} {c : Cfg}
theorem vf_wide {E : Env} (p : Pg α) {a : α} (h1 : p.run E = some a) :
    p.run ⟨E.H, fun _ _ _ _ => true⟩ = some a ∧ p.log ⟨E.H, fun _ _ _ _ => true⟩ = p.log E := by
  induction p with
  | done b => exact ⟨h1, rfl⟩
  | fail => cases h1
  | ask u k ih => exact ⟨(ih _ h1).1, congrArg _ (ih _ h1).2⟩
  | sig n y m g k ih =>
    simp only [Pg.run, Pg.log] at h1 ⊢
    split at h1
    · simp [*, ih h1]
    · cases h1
  | say l r k ih => exact ⟨(ih h1).1, congrArg _ (ih h1).2⟩
/-- q returns what p returns, with the same log. -/
def Le (p q : Pg α) : Prop := ∀ E a, p.run E = some a → q.run E = some a ∧ q.log E = p.log E
theorem Le.rfl {p : Pg α} : Le p p := fun _ _ h => ⟨h, Eq.refl _⟩
theorem Le.bind {p q : Pg α} {f g : α → Pg β} (h1 : Le p q) (h2 : ∀ a, Le (f a) (g a)) : Le (p >>= f) (q >>= g) := fun E b hb => by
  change (p.bind f).run E = _ at hb
  change (q.bind g).run E = _ ∧ (q.bind g).log E = (p.bind f).log E
  rw [run_bind] at hb
  cases hp : p.run E with
  | none => simp [hp] at hb
  | some a =>
    simp only [hp, Option.bind_some] at hb
    simp [run_bind, log_bind, hp, h1 E a hp, h2 a E b hb]
theorem Le.need {p q : Prop} [Decidable p] [Decidable q] (h1 : p → q) : Le (need p) (need q) := fun E a ha => by
  by_cases hp : p
  · simp only [PrimeDesign.need, hp, h1 hp, ite_true] at ha ⊢; exact ⟨ha, trivial⟩
  · simp [PrimeDesign.need, hp, Pg.run] at ha
theorem Le.mapM {f g : α → Pg β} (h1 : ∀ a, Le (f a) (g a)) : ∀ l : List α, Le (l.mapM f) (l.mapM g)
  | [] => by simp only [List.mapM_nil]; exact .rfl
  | a :: l => by simp only [List.mapM_cons]; exact (h1 a).bind fun _ => (Le.mapM h1 l).bind fun _ => .rfl
theorem Le.foldlM {f g : β → α → Pg β} (h1 : ∀ b a, Le (f b a) (g b a)) : ∀ (l : List α) b, Le (l.foldlM f b) (l.foldlM g b)
  | [], _ => by simp only [List.foldlM_nil]; exact .rfl
  | a :: l, b => by simp only [List.foldlM_cons]; exact (h1 b a).bind fun _ => Le.foldlM h1 l _
macro "le_go" : tactic => `(tactic| repeat' first
  | with_reducible exact Le.rfl | with_reducible apply_assumption | (with_reducible apply Le.bind)
  | (with_reducible apply Le.mapM) | (with_reducible apply Le.foldlM) | (with_reducible apply Le.need; simp +contextual; done) | intro _)
theorem le_world (Hi : Hist) (acc : W → W → Str → Bool) (bs : List Str) (D : Dag Hi) (N : Named) :
    Le (world c Hi acc bs D N) (world c Hi (fun _ _ _ => true) bs D N) := by
  have h1 : ∀ s ht cov t, Le (stamp c Hi acc s ht cov t) (stamp c Hi (fun _ _ _ => true) s ht cov t) := by
    intros; simp only [stamp]; le_go
  have h2 : ∀ v s, Le (block c Hi acc v s) (block c Hi (fun _ _ _ => true) v s) := by
    intros; simp only [block]; le_go
  have h3 : Le (validate c Hi acc bs) (validate c Hi (fun _ _ _ => true) bs) := by
    simp only [validate]; le_go
  simp only [world]; le_go

/-- Each logged pair of lists is that of a product test whose calls are in the log. -/
class Sy (c : Cfg) (p : Pg α) : Prop where
  out : ∀ E l r, .same l r ∈ p.log E → ∃ ctx L R, (l = L.flatMap (·.mem) ∧ c.X = false) ∧ r = R.flatMap (·.mem) ∧ Ok E (· ∈ p.log E) (same c ctx L R) ()
theorem Sy.bind {p : Pg α} {f : α → Pg β} (h1 : Sy c p) (h2 : ∀ a, Sy c (f a)) : Sy c (p >>= f) := ⟨fun E l r hm => by
  change _ ∈ (p.bind f).log E at hm
  change ∃ ctx L R, _ ∧ _ ∧ Ok E (· ∈ (p.bind f).log E) _ _
  rw [log_bind] at hm ⊢
  rcases List.mem_append.mp hm with hm | hm
  · obtain ⟨x, L, R, a, b, d⟩ := h1.out E l r hm
    exact ⟨x, L, R, a, b, d.mono fun _ h => List.mem_append_left _ h⟩
  · cases hp : p.run E with
    | none => simp [hp] at hm
    | some y =>
      simp only [hp, Option.map_some, Option.getD_some] at hm ⊢
      obtain ⟨x, L, R, a, b, d⟩ := (h2 y).out E l r hm
      exact ⟨x, L, R, a, b, d.mono fun _ h => List.mem_append_right _ h⟩⟩
instance {a : α} : Sy c (pure a : Pg α) := ⟨fun _ _ _ h => by cases h⟩
instance {a : α} : Sy c (Pg.done a) := ⟨fun _ _ _ h => by cases h⟩
instance : Sy c (Pg.fail : Pg α) := ⟨fun _ _ _ h => by cases h⟩
instance {t : Tag} {l : List W} : Sy c (h t l) := ⟨fun _ _ _ h => by simp [PrimeDesign.h, Pg.log] at h⟩
instance {p : Prop} [Decidable p] : Sy c (need p) := by unfold need; split <;> infer_instance
instance {o : Option α} : Sy c (get o) := by cases o <;> unfold get <;> infer_instance
instance {n : Nat} {y g : Str} {m : W} {a : α} : Sy c (Pg.sig n y m g (pure a)) := ⟨fun E _ _ h => by
  change _ ∈ (if _ then _ :: [] else []) at h
  split at h <;> simp at h⟩
theorem Sy.map {p : Pg α} {f : α → β} (h1 : Sy c p) : Sy c (f <$> p) := Sy.bind (f := fun a => pure (f a)) h1 fun _ => inferInstance
theorem Sy.mapM {f : α → Pg β} (h1 : ∀ a, Sy c (f a)) : ∀ l : List α, Sy c (l.mapM f)
  | [] => by simp only [List.mapM_nil]; infer_instance
  | a :: l => by simp only [List.mapM_cons]; exact (h1 a).bind fun _ => (Sy.mapM h1 l).bind fun _ => inferInstance
theorem Sy.foldlM {f : β → α → Pg β} (h1 : ∀ b a, Sy c (f b a)) : ∀ (l : List α) b, Sy c (l.foldlM f b)
  | [], _ => by simp only [List.foldlM_nil]; infer_instance
  | a :: l, b => by simp only [List.foldlM_cons]; exact (h1 b a).bind fun _ => Sy.foldlM h1 l _
theorem Sy.tree {t : Tag} {leaf : List α → Pg W} {s : Nat} (h1 : ∀ l, Sy c (leaf l)) : ∀ d l, Sy c (tree t leaf s d l)
  | 0, l => h1 l
  | d + 1, _ => (Sy.tree h1 d _).bind fun _ => (Sy.tree h1 d _).bind fun _ => inferInstance
instance sy_path {t : Tag} {x : W} {i : Nat} : ∀ {l}, Sy c (path t x i l)
  | [] => inferInstanceAs (Sy c (pure x))
  | _ :: _ => Sy.bind sy_path fun _ => inferInstance
instance sy_sparse {t : Tag} : ∀ {d l}, Sy c (SparseTrees.sparse t d l)
  | _, [] => by simp only [SparseTrees.sparse]; infer_instance
  | 0, _ :: _ => by simp only [SparseTrees.sparse]; infer_instance
  | d + 1, _ :: _ => by simp only [SparseTrees.sparse]; exact Sy.bind sy_sparse fun _ => Sy.bind sy_sparse fun _ => inferInstance
instance sy_void : ∀ {d}, Sy c (void c d)
  | 0 => inferInstanceAs (Sy c (h _ _))
  | _ + 1 => Sy.bind sy_void fun _ => inferInstance
instance sy_raise {r d} : ∀ {n}, Sy c (raise c r d n)
  | 0 => inferInstanceAs (Sy c (pure r))
  | _ + 1 => Sy.bind sy_raise fun _ => Sy.bind sy_void fun _ => inferInstance
theorem Sy.ite {p : Prop} [Decidable p] {x y : Pg α} (h1 : Sy c x) (h2 : Sy c y) : Sy c (if p then x else y) := by split <;> assumption
open Lean Elab Tactic Meta in
/-- One step, by the head of the program. -/
elab "sy_one" : tactic => withMainContext do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData
  if t.isForall then evalTactic (← `(tactic| intro _)); return
  unless t.isAppOfArity ``Sy 3 do throwError "no Sy"
  let p0 := t.appArg!
  let p := p0.consumeMData.headBeta
  let to (q : Expr) : TacticM Unit := do replaceMainGoal [← g.replaceTargetDefEq (mkApp t.appFn! q.headBeta)]
  if p != p0 then to p; return
  if let .letE _ _ v b _ := p then to (b.instantiate1 v); return
  let some n := p.getAppFn.constName? | throwError "no head"
  if n == ``letFun then let a := p.getAppArgs; to (mkAppN a[3]! (#[a[2]!] ++ a[4:])); return
  let tab := [(``Bind.bind, ``Sy.bind), (``Functor.map, ``Sy.map), (``List.mapM, ``Sy.mapM), (``List.foldlM, ``Sy.foldlM), (``tree, ``Sy.tree), (``ite, ``Sy.ite)]
  if let some l := tab.lookup n then evalTactic (← `(tactic| apply $(mkIdent l))); return
  if (← isMatcher n) then evalTactic (← `(tactic| split)); return
  if (`PrimeDesign.Hist).isPrefixOf n then evalTactic (← `(tactic| apply_assumption)); return
  if [``Pure.pure, ``Pg.done, ``Pg.fail, ``Pg.sig, ``h, ``need, ``PrimeDesign.get, ``path, ``SparseTrees.sparse, ``Op.name, ``same].contains n then
    evalTactic (← `(tactic| infer_instance)); return
  if let .some i ← trySynthInstance t then g.assign i; replaceMainGoal []; return
  let some q ← unfoldDefinition? p | throwError "stuck"
  to q
macro "sy_go" : tactic => `(tactic| repeat' sy_one)
instance sy_op : ∀ {o : Op}, Sy c (o.name c)
  | .list _ _ => by simp only [Op.name]; sy_go
  | .join _ _ => Sy.bind sy_op fun _ => Sy.bind sy_op fun _ => inferInstance
  | .cells _ => by simp only [Op.name]; sy_go
theorem log_say {E : Env} {p : Pg α} {f g : α → List W} {l r : List W} (hm : .same l r ∈ (p >>= fun a => Pg.say (f a) (g a) (pure ())).log E) :
    .same l r ∈ p.log E ∨ ∃ a, p.run E = some a ∧ l = f a ∧ r = g a := by
  change _ ∈ (p.bind _).log E at hm
  rw [log_bind] at hm
  rcases List.mem_append.mp hm with hm | hm
  · exact .inl hm
  · cases hp : p.run E with
    | none => simp [hp] at hm
    | some y =>
      simp only [hp, Option.map_some, Option.getD_some] at hm
      change _ ∈ [_] at hm
      exact .inr ⟨y, rfl, by simpa using hm⟩
instance {ctx : W} {L R : List Part} : Sy c (same c ctx L R) := ⟨fun E l r hm => by
  cases hX : c.X
  rotate_left
  · have s : Sy c (same c ctx L R) := by simp only [same, hX, ite_true]; sy_go
    exact hX ▸ s.out E l r hm
  rw [← hX]
  obtain ⟨p, hs, e⟩ : ∃ p : Pg Unit, Sy c p ∧ same c ctx L R = p >>= fun _ => Pg.say (L.flatMap (·.mem)) (R.flatMap (·.mem)) (pure ()) := by
    refine ⟨_, ?_, by simp only [same, hX, Bool.false_eq_true, ite_false, ← bind_assoc]; rfl⟩
    sy_go
  have hm' := hm
  rw [e] at hm'
  rcases log_say hm' with h1 | ⟨a, h1, rfl, rfl⟩
  · obtain ⟨x, L', R', a, b, d⟩ := hs.out E l r h1
    refine ⟨x, L', R', ⟨a.1, rfl⟩, b, d.mono fun _ h => ?_⟩
    rw [e]; change _ ∈ (p.bind _).log E; rw [log_bind]; exact List.mem_append_left _ h
  · refine ⟨ctx, L, R, ⟨rfl, rfl⟩, rfl, ok_self ?_⟩
    rw [e]; change (p.bind _).run E = _; rw [run_bind, h1]; rfl⟩
instance {k l} : Sy c (name c k l) := by sy_go
instance {a : Acct} : Sy c a.avk := by sy_go
instance {x : Eff} : Sy c x.txid := by sy_go
instance {x : Eff} : Sy c x.m := by sy_go
structure SyH (c : Cfg) (Hi : Hist) : Prop where
  init : Sy c Hi.init
  tick : ∀ a b d, Sy c (Hi.tick a b d)
  step : ∀ a b d, Sy c (Hi.step a b d)
  born : ∀ a b d, Sy c (Hi.born a b d)
  lift : ∀ a b d, Sy c (Hi.lift a b d)
  absent : ∀ a b d, Sy c (Hi.absent a b d)
  member : ∀ a b d, Sy c (Hi.member a b d)
  head : ∀ a, Sy c (Hi.head a)
  cross : ∀ a b, Sy c (Hi.cross a b)
end PrimeDesign
