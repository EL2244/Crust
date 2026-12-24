import Vrf.Qrom.Proof.Normal.Join
import Vrf.Qrom.Proof.Normal.Plan
/-! # The game on outputs and its challenger as one layer -/
noncomputable section
namespace Vrf.Qrom.Normal
open Classical Quantum Vrf.Core Function
open Common hiding right
variable {Q J Y En Z α : Type} {R : Q → Type} {V : Z → Type} {S : System Q R} (W : Valued S) (cell : En → S.Entry)
  (name : S.Pub → En → J) (μ : PMF Y)

theorem leaves_up {P : α → Prop} {p : Prog Q R α} (u : Leaves P p) : Leaves P (up p : Prog (Q ⊕ Z) (Two R V) α) := by
  induction p with
  | ret a => exact u
  | draw l k ih => exact fun b => ih b (u b)
  | ask x k ih => exact fun r => ih r (u r)
theorem pointwise_beside {G σ : Type} {RG : G → Type} {g : (y : G) → σ → Prog Q R (RG y × σ)} {a a' k} (u : Law.Pointwise a a' (k + 1) g) :
    Law.Pointwise (Sum.elim a fun _ : Z => true) (Sum.elim a' fun _ => true) (k + 1) (Quantum.beside (V := V) g)
  | .inl y, s, hy => let ⟨f, p, e⟩ := u y s hy; ⟨up f, plain_up p, by rw [Quantum.beside, e, up_map]⟩
  | .inr z, _, _ => ⟨call (R := Two R V) (.inr z), And.intro rfl ⟨k.succ_pos, fun _ => trivial⟩, rfl⟩
theorem leaves_plain {G σ : Type} {RG : G → Type} {g : (y : G) → σ → Prog Q R (RG y × σ)} {a : G → Bool} {Inv : σ → Prop}
    (step : ∀ y s, a y → Inv s → Leaves (fun r => Inv r.2) (g y s)) {p : Prog G RG α} {k} (u : Law.Plain a p k) (s) (i : Inv s) :
    Leaves (fun r => Inv r.2) (p.serve g s) := by
  induction p generalizing s k with
  | ret a => exact i
  | draw l f ih => exact u.elim
  | ask y f ih => exact Hop.leaves_bind (step y s u.1 i) fun r hr => ih r.1 (u.2.2 _) r.2 hr
theorem pr_Pr (E : Env Q R) (p : Prog Q R α) (P : α → Prop) : Textbook.pr (E.law p) P = E.Pr (P <$> p) := by
  rw [Env.Pr, Puncture.law_map, Textbook.pr, PMF.map_apply, PMF.toOuterMeasure_apply]
  exact congrArg _ (tsum_congr fun a => by by_cases h : P a <;> simp [h])
/-- The log does not change the real game. -/
theorem real_logged (T : System Q R) (E : Env Q R) (A : T.Player Prop) : T.real E A =
    E.Pr ((T.game fun a _ => pure a).first () >>= fun y => Prod.fst <$> (A y.1).serve T.host y.2) := by
  refine congrArg E.Pr ?_
  simp only [Code.run, System.bare, System.game, bind_map_left]
  refine bind_congr fun y => ?_
  rw [← serve_abs (h := T.host) (fun s => (s.1, s.2.1)) ?_ (A y.1) (y.1, y.2, []), bind_map_left, bind_pure_comp]
  rintro (x | e | a | p) s <;> simp only [System.host, Functor.map_map]

/-- The first step of the challenger. -/
abbrev opening (any : Bool) := ((probed W any).game fun (a : Prop) _ => pure a).first ()
def whole (any wide : Bool) : Layer S.Pub (Above cell name (Y := Y)) Prop Unit R Prop :=
  let L := toChecks W cell name μ any wide
  ⟨S.Pub × (probed W any).State, L.Z, L.V, L.ν, fun _ => (fun y => (y.1, y)) <$> up (opening W any),
    Law.nest L.host (Quantum.beside (probed W any).host), fun a _ => pure a⟩
theorem run_whole (any wide E A) : Textbook.pr (E.law ((whole W cell name μ any wide).run A ())) id =
    (probed W any).real E ((toChecks W cell name μ any wide).run A) := by
  rw [pr_Pr, id_map, real_logged]
  refine congrArg E.Pr ?_
  refine (congrArg (aside _) (Law.map_bind ..)).trans ((aside_up_bind _ _ _).trans (congrArg _ (funext fun y => ?_)))
  simp only [Layer.run, whole]
  rw [aside_serve, ← Weak.aside_fmap]
  refine congrArg _ ((congrArg (· >>= _) (Law.serve_serve _ y.1 y.2)).trans ?_)
  exact (Law.map_bind ..).trans ((congrArg (Prod.fst <$> ·) (Quantum.serve_map Prod.fst _ _)).trans (Law.map_bind ..)).symm

/-- Calls other than requests for an output. -/
def noOutput {T : System Q R} : (Q ⊕ T.Ask) ⊕ Z → Bool | .inl (.inr (.output _)) => false | _ => true
theorem plain_checks (any wide c k) : Law.Plain noOutput ((toChecks W cell name μ any wide).host c k) 2 := by
  refine (plain_map _).2 ?_
  rcases c with (x | z) | e | a | p
  · exact ⟨rfl, two_pos, fun _ => trivial⟩
  · dsimp only; cases owner name k z.1
    exacts [⟨rfl, two_pos, fun _ => trivial⟩, ⟨rfl, two_pos, fun b => by cases b <;> exact ⟨rfl, one_pos, fun _ => trivial⟩⟩]
  · exact ⟨rfl, two_pos, fun b => by cases b; exacts [trivial, ⟨rfl, one_pos, fun _ => trivial⟩]⟩
  all_goals exact ⟨rfl, two_pos, fun _ => trivial⟩
theorem pointwise_checks (any wide) : Law.Pointwise (hashed S Y cell name).mark (Sum.elim (probed W any).mark fun _ => true) 2
    (toChecks W cell name μ any wide).host := by
  refine fun c k hc => ⟨_, ?_, rfl⟩
  rcases c with (x | z) | e | a | p
  · exact ⟨rfl, two_pos, fun _ => trivial⟩
  · dsimp only; cases owner name k z.1
    exacts [⟨rfl, two_pos, fun _ => trivial⟩, ⟨rfl, two_pos, fun b => by cases b <;> exact ⟨rfl, one_pos, fun _ => trivial⟩⟩]
  · cases hc
  · cases hc
  · exact ⟨rfl, two_pos, fun _ => trivial⟩
variable {W} in
theorem pointwise_probed {m} (sh : W.Short m) (any) : Law.Pointwise (probed W any).mark all (m + 1) (probed W any).host := by
  rintro (x | e | a | (p | c) | g) s hc
  · exact ⟨call x, And.intro rfl ⟨m.succ_pos, fun _ => trivial⟩, rfl⟩
  · cases hc
  · cases hc
  · exact ⟨_, (sh.2 _ _ _).mono m.le_succ, rfl⟩
  · refine ⟨_, (plain_map _).2 ?_, rfl⟩
    rcases W.shows s.1 c s.2.1.1 with e | e <;> rw [e]
    exacts [(sh.1 ..).mono m.le_succ, trivial]
  · exact ⟨_, (plain_map _).2 ((sh.1 ..).mono m.le_succ), rfl⟩
variable {W} in
theorem pointwise_whole {m} (sh : W.Short m) (any wide) : Law.Pointwise (hashed S Y cell name).mark (Sum.elim all fun _ => true)
    (2 * (m + 1)) (whole W cell name μ any wide).host :=
  (pointwise_checks W cell name μ any wide).nest (pointwise_beside (pointwise_probed sh any))

/-! ## The test, and what the challenger's state keeps -/
/-- The call names the value of an entry that is not open. -/
def secret (any wide : Bool) (x : (Q ⊕ J × S.Out) ⊕ (hashed S Y cell name).Ask) (s : (whole W cell name μ any wide).σ) :
    Prog _ (Two R (whole W cell name μ any wide).V) Bool := (guess cell name s.1 x).elim (pure false) fun g =>
  (fun y => decide (¬ System.Opened s.2.2.1.2 g.1 ∧ y = some g.2)) <$> up (W.val s.2.1 g.1 s.2.2.1.1)
variable {W} in
theorem plain_secret {m} (sh : W.Short m) (any wide x s) : Law.Plain (Sum.elim all fun _ => true) (secret W cell name μ any wide x s) m := by
  unfold secret; cases guess cell name s.1 x
  exacts [trivial, (plain_map _).2 (plain_up (sh.1 ..))]
theorem host_hash (any wide z) (s : (whole W cell name μ any wide).σ) {e} (he : owner name s.1 z.1 = some e) :
    (whole W cell name μ any wide).host (.inl (.inr z)) s = up (W.val s.2.1 (cell e) s.2.2.1.1) >>= fun y => (·, s) <$>
      call (R := Two R (Tables (J × S.Out) En Y)) (.inr (cond (decide (y = some z.2 ∧ ((any ∧ wide) ∨ System.Opened s.2.2.1.2 (cell e)))) (.inr e) (.inl z))) := by
  simp only [whole, Law.nest, toChecks, he, Option.elim, Common.serve_map, Common.serve_seq, Functor.map_map, _root_.map_bind]
  erw [Common.serve_call]
  simp only [Quantum.beside, System.host, up_map, bind_map_left]
  refine bind_congr fun y => ?_
  by_cases b : y = some z.2 ∧ ((any ∧ wide) ∨ System.Opened s.2.2.1.2 (cell e))
  · rw [decide_eq_true b]; rfl
  · rw [decide_eq_false b]; rfl
theorem twin {m} (sh : W.Short m) (any) : Damp.Twin (whole W cell name μ any false) (whole W cell name μ true true).host
    (hashed S Y cell name).mark all (2 * (m + 1)) := by
  refine ⟨pointwise_whole cell name μ sh true true, ?_⟩
  rintro (x | e | a | p) s hc
  · exact (hc rfl).elim
  · simp only [whole, Law.nest, toChecks, Common.serve_map, Common.serve_seq]
    refine congrArg _ (congrArg _ (bind_congr fun r => ?_)); split_ifs <;> rfl
  · rfl
  · exact (hc rfl).elim
theorem differ (any g x s) (ox : (hashed S Y cell name).mark x) (ne : fixed g ((whole W cell name μ any false).host x s) ≠
    fixed g ((whole W cell name μ true true).host x s)) : onHash x ∧ fixed g (secret W cell name μ any false x s) = .pure true := by
  rcases x with (x | z) | e | a | p
  · exact (ne rfl).elim
  · refine ⟨rfl, ?_⟩
    cases he : owner name s.1 z.1 with
    | none => exact (ne (by simp only [whole, Law.nest, toChecks, he]; rfl)).elim
    | some e =>
      have nd : NoDraw (up (W.val s.2.1 (cell e) s.2.2.1.1) : Prog _ (Two R (whole W cell name μ any false).V) _) := by
        have := W.plain s.2.1 (cell e) s.2.2.1.1
        generalize W.val s.2.1 (cell e) s.2.2.1.1 = p at this
        induction p with
        | ret a => trivial
        | draw l k ih => exact this
        | ask x k ih => exact fun r => ih r (this r)
      rw [host_hash W cell name μ any false z s he, host_hash W cell name μ true true z s he] at ne
      simp only [secret, guess, he, Option.map_some, Option.elim]
      rw [Hop.fixed_map, Hop.fixed_eval g nd, PMF.pure_map]
      refine congrArg _ (decide_eq_true ?_)
      by_contra c
      refine ne ?_
      have one (K : _ → Prog _ _ (Y × (whole W cell name μ any false).σ)) :=
        (Hop.fixed_bind g _ K).trans ((congrArg (PMF.bind · _) (Hop.fixed_eval g nd)).trans (PMF.pure_bind _ _))
      refine (one _).trans (Eq.trans ?_ (one _).symm)
      refine congrArg (fun z => fixed g (_ <$> call (Sum.inr (cond z _ _)))) (decide_eq_decide.2 ?_)
      simp only [Bool.false_eq_true, and_false, false_or, and_self, true_or, and_true]
      tauto
  · cases ox
  · cases ox
  · exact (ne rfl).elim
/-- The challenger's list of acts is the one of its log, and no output was asked for. -/
def Kept (any : Bool) (u : (probed W any).State) : Prop := u.2.1.2 = System.acts u.2.2 ∧ ∀ e r, ⟨.output e, r⟩ ∉ u.2.2
theorem kept_first (any) : Leaves (fun y => Kept W any y.2) (opening W any) :=
  Hop.leaves_bind (P := fun y => y.2.2 = []) (Hop.leaves_map _ fun _ => rfl) fun _ h => ⟨h, fun _ _ => List.not_mem_nil⟩
theorem kept_step (any wide x s u) (i : Kept W any u) : Leaves (fun r => Kept W any r.2)
    (((toChecks W cell name μ any wide).host x s).serve (Quantum.beside (probed W any).host) u) := by
  refine leaves_plain ?_ (plain_checks W cell name μ any wide x s) u i
  rintro ((x | e | a | p) | z) u h i
  · exact leaves_up (Hop.leaves_map _ fun _ => i)
  · cases h
  · refine leaves_up (Hop.leaves_bind (P := fun r => r.2.2 = (a, S.done a r.1) :: u.2.1.2) (Hop.leaves_map _ fun _ => rfl) fun r e => ?_)
    exact ⟨e.trans (congrArg _ i.1), fun e r m => (List.mem_cons.1 m).elim (fun e => by cases e) (i.2 e r)⟩
  · exact leaves_up (Hop.leaves_map _ fun _ => i)
  · exact fun _ => i
theorem secret_wins (any wide x s u) (i : Kept W any u) :
    up (guesses W any (guess cell name s x) u) = (· = true) <$> secret W cell name μ any wide x (s, u) := by
  unfold secret guesses; cases guess cell name s x with
  | none => exact congrArg Prog.ret (by simp)
  | some g =>
    simp only [Option.elim, up_map, Functor.map_map, decide_eq_true_eq, System.Fresh, ← i.1, i.2, not_false_iff, implies_true, and_true]
    rfl
end Vrf.Qrom.Normal
