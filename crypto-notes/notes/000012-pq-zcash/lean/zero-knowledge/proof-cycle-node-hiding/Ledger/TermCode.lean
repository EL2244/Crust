import PrunedLedger.BaseSimulation
import PrunedLedger.LeakVerdicts
/-! The code on terms, with rcm* read first when a change is opened, and the cm of the note as named in Accept and Prove. It evaluates to the same real game. -/
namespace PrunedLedger
open Hide Classical
noncomputable section
variable (P : Params) (S : Scheme Nat) {U : Nat}
def acceptT' (K : Keys T) (ch : Chain) (k : Nat) (N : Note T) : M Bool := do
  let a ← eqT N.pk ((K.full .h k N).pk .h)
  let b ← memT (cmT N) ((ch.flatMap leaves).map .w)
  let c ← each (fun s : Shown => eqT (.w s.tg.1) ((K.full .h k N).nf .h s.e)) (shown P ch)
  return a && b && !c.any id
def evidT' (ch : Chain) (cm : T) (N : Full T) : M (Bool × Nat) := do
  let i := (← each (fun b => memT cm ((leaves b).map .w)) ch).findIdx id
  let n := ep P ch.length - i / P.E
  let c ← each (fun f => memT (N.nf .h f) ((0 :: F P ch f).map .w)) (List.range' (i / P.E) n)
  return (i < ch.length && !c.any id, n)
def cmIn (E : Env U T) (e : Entry U T) (N : Full T) : T :=
  match e.q.ins.find? fun x => (E.K e.a).full .h x.1 x.2 = N with | some x => cmT x.2 | none => N.cm .h
def proveT' (E : Env U T) (e : Entry U T) (ch : Chain) (ℓ fee : Nat) : M Bool := do
  let a ← each (fun x : Nat × Note T => acceptT' P (E.K e.a) ch x.1 x.2) e.q.ins
  let b ← each (fun c : Cell T => each (fun N => evidT' P (ch.take ℓ) (cmIn E e N) N) c.ins) (e.plan P E).cells
  return ℓ ≤ ch.length ∧ a.all id ∧ ep P ℓ ≤ e.q.eb ∧ fee ≤ e.q.cap ∧
    ∀ l ∈ b, l.all (·.1) ∧ (l.map (·.2)).sum ≤ P.K
/-- what Release does after the verdict r -/
def relT (E : Env U T) (h : Hon U T) (B : Box) (e : Entry U T) (ch : Chain) (ℓ fee : Nat) (r : Bool) :
    M (Reply × Hon U T × Box) := do
  if RulesM P ch ∧ r then
    let x := e.eff P E
    let A ← each shw x.A
    let ps ← each (fun p : T × T => do return (← shw p.1, ← shw p.2)) (e.pairs P E (ep P ℓ))
    let cms ← shw (((e.change P E fee).tri .h).cm .h)
    let an ← shw (anchorT P (ch.take ℓ))
    let tx ← shw (x.tx .h)
    let Y : Form := ⟨⟨x.n, x.vb, x.id, x.ext, x.memo, A⟩, ℓ, ep P ℓ, ps, fee, cms⟩
    let js := List.range Y.eff.c
    return (.form Y an, h, ⟨js.map (Y.inst P an) ++ B.v, js.map (fun j => (Y.eff.a j, j, tx)) ++ B.s⟩)
  else return (.refuse, h, B)
def moveT' (rs : List Nat) (h : Hon U T) (B : Box) : Move U → M (Reply × Hon U T × Box)
  | .opn (.change p fee) => dec ((NoteName.change p fee).get P (envT S rs) h).rcm >>= fun _ =>
      moveT P S rs h B (.opn (.change p fee))
  | .credit a k N ch => do
      return (.words [(← acceptT' P ((envT S rs).K a) ch k (N.get P (envT S rs) h)).toNat], h, B)
  | .release p ch ℓ fee => match h.plans[p]? with
    | none => pure (.refuse, h, B)
    | some e => proveT' P (envT S rs) e ch ℓ fee >>= relT P (envT S rs) h B e ch ℓ fee
  | m => moveT P S rs h B m
def gameT' (rs : List Nat) : Adv U → Hon U T → Box → Play Tag
  | .out b, _, _ => .ret b
  | .ask c k, h, B => .ask c.1 c.2 fun v => gameT' rs (k v) h B
  | .boxV x w D k, h, B => askAll D fun H => gameT' rs k h (B.addV P H x w D)
  | .boxS x s D k, h, B => askAll D fun H => gameT' rs k h (B.addS P S H x s D)
  | .look k, h, B => gameT' rs (k B) h B
  | .move m k, h, B => moveT' P S rs h B m fun r => gameT' rs (k r.1) r.2.1 r.2.2
def play' (A : Adv U) : Play Tag :=
  each (fun a => dec (sigKey .h (.atom (2 * a)))) (List.range U) fun rs => gameT' P S rs A ⟨[], [], []⟩ ⟨[], []⟩
variable {P S} {ω : K Tag Nat → Nat}
/-- q holds of a test exactly if it holds of the branch that φ takes -/
structure Via {X} (φ : T → X) (q : Play Tag → Prop) : Prop where
  test : ∀ x y k, q (.test x y k) ↔ q (k (decide (φ x = φ y)))
  cong : ∀ t a b, a.map φ = b.map φ → φ (.h t a) = φ (.h t b)
def Eva (q : Play Tag → Prop) {α} (m : M α) (a : α) : Prop := ∀ k, q (m k) ↔ q (k a)
variable {X : Type} {φ : T → X} {q : Play Tag → Prop}
theorem Eva.pure {α} {a b : α} (h : a = b) : Eva q (pure a : M α) b := fun _ => h ▸ .rfl
theorem Eva.bind {α β} {m : M α} {f : α → M β} {a b} (h : Eva q m a) (h' : Eva q (f a) b) : Eva q (m >>= f) b :=
  fun k => (h fun a => f a k).trans (h' k)
theorem Eva.each {α β} {f : α → M β} (g : α → β) : ∀ l : List α, (∀ a ∈ l, Eva q (f a) (g a)) →
    Eva q (each f l) (l.map g)
  | [], _ => .pure rfl
  | a :: l, h => (h a (by simp)).bind ((Eva.each g l fun b m => h b (by simp [m])).bind (.pure rfl))
theorem Via.eq (v : Via φ q) (x y) : Eva q (eqT x y) (decide (φ x = φ y)) := v.test x y
theorem Via.mem (v : Via φ q) (x l) : Eva q (memT x l) ((l.map fun y => decide (φ x = φ y)).any id) :=
  (Eva.each _ _ fun _ _ => v.eq _ _).bind (.pure rfl)
theorem Via.accept (v : Via φ q) (K : Keys T) (ch k N) : ∃ r, Eva q (acceptT P K ch k N) r ∧
    Eva q (acceptT' P K ch k N) r ∧ (r → φ (cmT N) = φ ((K.full .h k N).cm .h)) := by
  have c : φ N.pk = φ ((K.full .h k N).pk .h) → φ (cmT N) = φ ((K.full .h k N).cm .h) := fun e =>
    v.cong _ _ _ (List.cons_eq_cons.2 ⟨v.cong _ _ _ (List.cons_eq_cons.2 ⟨rfl, congrArg (· :: []) e⟩), rfl⟩)
  refine ⟨_, (v.eq _ _).bind ((v.mem _ _).bind ((Eva.each _ _ fun _ _ => v.eq _ _).bind (.pure rfl))),
    (v.eq _ _).bind ((v.mem _ _).bind ((Eva.each _ _ fun _ _ => v.eq _ _).bind (.pure ?_))), fun r => c ?_⟩
  · by_cases e : φ N.pk = φ ((K.full .h k N).pk .h)
    · rw [c e]
    · simp [e]
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at r; exact r.1.1
theorem Via.evid (v : Via φ q) (ch N) : ∃ f : X → Bool × Nat, ∀ cm, Eva q (evidT' P ch cm N) (f (φ cm)) := by
  refine ⟨fun x => let i := (ch.map fun b => (((leaves b).map Tm.w).map fun y => decide (x = φ y)).any id).findIdx id
    (i < ch.length && !((List.range' (i / P.E) (ep P ch.length - i / P.E)).map fun f => (((0 :: F P ch f).map Tm.w).map
      fun y => decide (φ (N.nf .h f) = φ y)).any id).any id, ep P ch.length - i / P.E), fun cm => ?_⟩
  refine Eva.bind (Eva.each _ _ fun _ _ => v.mem _ _) ?_
  exact Eva.bind (Eva.each _ _ fun _ _ => v.mem _ _) (.pure rfl)
theorem Via.prove (v : Via φ q) (E : Env U T) (e ch ℓ fee) :
    ∃ r, Eva q (proveT P E e ch ℓ fee) r ∧ Eva q (proveT' P E e ch ℓ fee) r := by
  choose r r1 r2 r3 using fun x : Nat × Note T => v.accept (P := P) (E.K e.a) ch x.1 x.2
  choose f hf using v.evid (P := P) (ch.take ℓ)
  refine ⟨_, (Eva.each r _ fun x _ => r1 x).bind ((Eva.each (fun c => c.ins.map fun N => f N (φ (N.cm .h))) _ fun c _ =>
    Eva.each _ _ fun N _ => hf N _).bind (.pure rfl)), (Eva.each r _ fun x _ => r2 x).bind
    ((Eva.each (fun c => c.ins.map fun N => f N (φ (cmIn E e N))) _ fun c _ => Eva.each _ _ fun N _ => hf N _).bind
      (.pure ?_))⟩
  by_cases a : (e.q.ins.map r).all id = true
  swap; · simp only [a, Bool.false_eq_true, false_and, and_false]
  have : ∀ N, φ (cmIn E e N) = φ (N.cm .h) := fun N => by
    unfold cmIn; split
    · rename_i x h
      have := List.find?_some h
      rw [← of_decide_eq_true this]
      exact r3 x (by simpa using List.all_eq_true.1 a _ (List.mem_map_of_mem (List.mem_of_find?_eq_some h)))
    · rfl
  simp only [this]
theorem Via.move (v : Via φ q) (rs) (h : Hon U T) (B) {m} (ne : ∀ p fee, m ≠ .opn (.change p fee)) (k) :
    q (moveT P S rs h B m k) ↔ q (moveT' P S rs h B m k) := by
  unfold moveT'; split
  · exact absurd rfl (ne _ _)
  · rename_i a j N ch
    obtain ⟨r, a, b, -⟩ := v.accept (P := P) ((envT S rs).K a) ch j (N.get P (envT S rs) h)
    exact (a _).trans (b fun r => k (.words [r.toNat], h, B)).symm
  · rename_i p ch ℓ fee
    rcases m : h.plans[p]? with _ | e <;> simp only [moveT, m]
    obtain ⟨r, a, b⟩ := v.prove (P := P) (envT S rs) e ch ℓ fee
    exact (a _).trans (b fun r => relT P _ h B e ch ℓ fee r k).symm
  · rfl
theorem moveT'_ub {N b L ans n u} (F : Fix ω L ans n) (rs) (h : Hon U T) (B) {m}
    (ne : ∀ p fee, m ≠ .opn (.change p fee)) (k) :
    UB N ω b (moveT P S rs h B m k) L ans n u → UB N ω b (moveT' P S rs h B m k) L ans n u :=
  (Via.move (φ := n) (q := fun p => UB N ω b p L ans n u) ⟨fun _ _ _ => .rfl, fun _ _ _ e => F.congr ⟨rfl, e⟩⟩
    rs h B ne k).1
theorem game_eq' (hP : P.Ok) (hS : S.Correct) (A : Adv U) : ∀ (h : Hon U T) B, HOk P S ω h →
    (gameT' P S (rsOf ω U) A h B).run ω = gameR P S (envR S ω) A (h.ev ω) B := by
  induction A with
  | out b => intros; rfl
  | ask c k ih => exact fun h B ok => ih _ h B ok
  | boxV x w D k ih =>
    intro h B ok; obtain ⟨H', d, a⟩ := Den.askAll (ω := ω) D
    rw [gameT', d, addV_eq a]; exact ih h _ ok
  | boxS x w D k ih =>
    intro h B ok; obtain ⟨H', d, a⟩ := Den.askAll (ω := ω) D
    rw [gameT', d, addS_eq a]; exact ih h _ ok
  | look k ih => exact fun h B ok => ih _ h B ok
  | move m k ih =>
    intro h B ok; obtain ⟨r, d, ok', e⟩ := den_move hP hS ok B m
    have d' : Den ω (moveT' P S (rsOf ω U) h B m) r := by
      by_cases q : ∃ p fee, m = .opn (.change p fee)
      · obtain ⟨p, fee, rfl⟩ := q; exact (Den.dec _).bind d
      · exact fun k => (Via.move (φ := Tm.ev ω) (q := fun p => p.run ω = (k r).run ω)
          ⟨fun x y k => by rw [Play.run]; congr!, fun _ _ _ e => by simp only [Tm.ev, Tm.evs_eq, e]⟩ _ h B
          (fun p fee e => q ⟨p, fee, e⟩) k).1 (d k)
    rw [gameT', d', gameR, e]; exact ih _ _ _ ok'
theorem play_eq' (hP : P.Ok) (hS : S.Correct) (A : Adv U) :
    (play' P S A).run ω = gameR P S (envR S ω) A ⟨[], [], []⟩ ⟨[], []⟩ :=
  (Den.each _ _ (fun _ _ => .dec _) _).trans (game_eq' hP hS A _ _ (by simp [HOk]))
end
end PrunedLedger
