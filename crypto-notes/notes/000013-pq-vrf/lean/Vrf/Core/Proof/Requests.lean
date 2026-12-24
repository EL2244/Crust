import Vrf.Core.Proof.Lifts
/-! # Laws on the log: the real game, refused requests, guesses in time -/
noncomputable section
namespace Vrf.Core.Proof
open Classical Common
open Quantum (Code)
variable {Q α β : Type} {R : Q → Type}

section
variable (S : System Q R) (E : Env Q R)
/-- The runs of the games up to the last step. -/
def ran (A : S.Player α) : Prog Q R (α × S.State) := S.start >>= fun y => (A y.1).serve S.host (y.1, y.2, [])
def ranTest (μ : S.Entry → PMF S.Out) (b : Bool) (A : S.Tester) : Prog Q R (Prop × S.State × S.Drawn) :=
  S.start >>= fun y => (A y.1).serve (S.tested μ b) ((y.1, y.2, []), ∅, fun _ => none)
theorem chance_ran (win : S.Goal α) (A) : S.chance E win A = E.Pr (ran S A >>= fun r => win r.1 r.2) :=
  congrArg E.Pr ((Law.map_bind _ _ _).trans (Law.bind_assoc _ _ _).symm)
theorem test_ran (μ b A) : (S.test μ b).run A () = ranTest S μ b A >>= fun r => pure (r.1 ∧ ∀ e ∈ r.2.2.1, System.Fresh r.2.1.2.2 e) :=
  (Law.map_bind _ _ _).trans (Law.bind_assoc _ _ _).symm
end
theorem realIsChance : Laws.RealIsChance := fun Q R S E A => by
  refine congrArg E.Pr ((Law.map_bind _ _ _).trans (.trans ?_ (Law.map_bind _ _ _).symm))
  refine congrArg S.start.bind (funext fun y => ?_)
  have := serve_abs (fun s : S.State => (s.1, s.2.1)) (h := S.host) (h' := S.bare.host) (by
    rintro (x | e | a | p) s <;> exact Functor.map_map _ _ _) (A y.1) (y.1, y.2, [])
  exact (congrArg (· >>= _) this.symm).trans (Law.map_bind _ _ _)
/-- Two last steps that are equal off a bad event. -/
theorem pr_sub_le (E : Env Q R) (p : Prog Q R α) {f f' : α → Prog Q R Prop} {B : α → Prop} (e : ∀ a, ¬ B a → f a = f' a) :
    |E.Pr (p >>= f) - E.Pr (p >>= f')| ≤ E.Pr (p >>= fun a => pure (B a)) := by
  have one {f f' : α → Prog Q R Prop} (e : ∀ a, ¬ B a → f a = f' a) :
      E.Pr (p >>= f) ≤ E.Pr (p >>= f') + E.Pr (p >>= fun a => pure (B a)) := by
    refine toReal_le_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _) ?_
    simp only [Env.law_true, mean_lawWith_seq, mean_lawWith_pure, ← Common.mean_add]
    refine Common.mean_mono _ fun s _ => Common.mean_mono _ fun r _ => ?_
    by_cases b : B r.1
    · exact (mean_ind_le_one _ _).trans (ind_pos b ▸ le_add_self)
    · rw [e _ b]; exact le_self_add
  exact abs_sub_le_iff.2 ⟨by linarith [one e], by linarith [one fun a h => (e a h).symm]⟩

section
variable {S : Scheme Q R} (U : S.Users)
theorem host_asked : (S.system { U with asked := false }).host = (S.system { U with asked := true }).host := by
  funext c s; rcases c with x | e | (_ | _) | p
  exacts [rfl, rfl, rfl, rfl, p.elim]
theorem fresh_asked {l : (S.system { U with asked := false }).Log} (h : ¬ ∃ i x a z, ⟨.act (.prove i x a), (none, z)⟩ ∈ l) :
    System.Fresh (S := S.system { U with asked := false }) l = System.Fresh (S := S.system { U with asked := true }) l := by
  have e : System.acts (S := S.system { U with asked := false }) l = System.acts (S := S.system { U with asked := true }) l := by
    refine List.filterMap_congr ?_
    rintro ⟨e | (⟨i, x, a⟩ | i) | p, r⟩ m
    · rfl
    · rcases r with ⟨_ | π, z⟩
      exacts [absurd ⟨i, x, a, z, m⟩ h, rfl]
    · rfl
    · rfl
  exact funext fun x => congrArg (fun m => ¬ System.Opened (S := S.system { U with asked := false }) m x ∧
    ∀ r, (⟨.output x, r⟩ : (c : (S.system { U with asked := false }).Ask) × _) ∉ l) e
end
/-- A tester as a player, in the game with a log: the player's own log is the game's, less the outputs asked for challenges. -/
theorem tested_le {S : System Q R} (E : Env Q R) (μ b) (A : S.Tester) {P : S.Log → Prop}
    (up : ∀ c l l', (P l → P l') → (P (c :: l) → P (c :: l'))) (up' : ∀ c l, P l → P (c :: l)) :
    E.Pr (ranTest S μ b A >>= fun r => pure (P r.2.1.2.2)) ≤ S.chance E (fun _ s => pure (P s.2.2)) ((S.answers μ b).run A) := by
  rw [chance_ran, ran, ranTest, LawfulMonad.bind_assoc, LawfulMonad.bind_assoc]
  refine Prog.Below.pr (Prog.Below.right _ fun y => ?_) E
  suffices h : ∀ (p : Prog _ S.Tests Prop) (k : S.Pub) (s : S.σ) (l l' : S.Log) (d : S.Drawn), (P l → P l') → Prog.Below
      (p.serve (S.tested μ b) ((k, s, l), d) >>= fun r => pure (P r.2.1.2.2))
      ((p.serve (S.answers μ b).host (l, d) >>= fun r => (S.answers μ b).last r.1 r.2).serve S.host (k, s, l') >>=
        fun r => pure (P r.2.2.2)) from h _ _ _ _ _ _ id
  intro p
  induction p using Prog.induction_do with
  | hp a => exact fun k s l l' d h => Prog.Below.pure h
  | hs β m f ih =>
    intro k s l l' d h
    simp only [serve_seq, serve_sample, bind_map_left, LawfulMonad.bind_assoc] at ih ⊢
    exact Prog.Below.right _ fun x => ih x k s l l' d h
  | hc x f ih =>
    intro k s l l' d h
    simp only [serve_seq, serve_call, LawfulMonad.bind_assoc] at ih ⊢
    rcases x with x | (e | a | p) | e
    all_goals simp only [System.tested, System.answers, System.host, System.note, serve_call, serve_seq, bind_map_left,
      Functor.map_map, LawfulMonad.bind_assoc] at ih ⊢
    · exact Prog.Below.right _ fun r => ih r k s l l' d h
    · exact Prog.Below.right _ fun r => ih r k s _ _ d (up _ _ _ h)
    · exact Prog.Below.right _ fun r => ih r.1 k r.2 _ _ d (up _ _ _ h)
    · exact Prog.Below.right _ fun r => ih r k s l l' d h
    · refine Prog.Below.right _ fun y => ?_
      split
      · exact ih y k s l _ _ fun z => up' _ _ (h z)
      · rcases d.2 e with _ | u
        · exact Prog.Below.right (sample (μ e)) fun u => ih (some u) k s l _ _ fun z => up' _ _ (h z)
        · exact ih (some u) k s l _ _ fun z => up' _ _ (h z)
theorem asked : Laws.Asked := fun Q R S U E => by
  intro S₀ S₁
  refine ⟨fun n A => ?_, fun μ b A => ?_⟩
  · have e : ran S₁ A = ran S₀ A := congrArg (fun h => S₀.start >>= fun y => (A y.1).serve h (y.1, y.2, [])) (host_asked U).symm
    rw [chance_ran, chance_ran, chance_ran, e]
    exact pr_sub_le E _ fun r h => congrArg (fun F : Fin U.n × S.In → Prop => anyOf (r.1.take n) fun g =>
      (fun y => F g.1 ∧ y = some g.2) <$> S₀.output r.2.1 g.1 r.2.2.1) (fresh_asked U h)
  · have t : S₀.tested μ b = S₁.tested μ b := by
      funext c s; rcases c with x | c | e
      exacts [rfl, congrArg (fun h => (fun r => (r.1, r.2, s.2)) <$> h (.inr c) s.1) (host_asked U), rfl]
    have e : ranTest S₁ μ b A = ranTest S₀ μ b A :=
      congrArg (fun h => S₀.start >>= fun y => (A y.1).serve h ((y.1, y.2, []), ∅, fun _ => none)) t.symm
    rw [test_ran, test_ran, e]
    let P : S₀.Log → Prop := fun l => ∃ i x a z, ⟨.act (.prove i x a), (none, z)⟩ ∈ l
    refine le_trans (pr_sub_le E (ranTest S₀ μ b A) (B := fun r => P r.2.1.2.2) fun r h => ?_) (tested_le (S := S₀) E μ b A (P := P) ?_ ?_)
    · exact congrArg (fun F : Fin U.n × S.In → Prop => pure (r.1 ∧ ∀ e ∈ r.2.2.1, F e)) (fresh_asked U h)
    · rintro c l l' h ⟨i, x, a, z, m⟩
      rcases List.mem_cons.1 m with m | m
      · exact ⟨i, x, a, z, List.mem_cons.2 (.inl m)⟩
      · obtain ⟨i, x, a, z, m⟩ := h ⟨i, x, a, z, m⟩
        exact ⟨i, x, a, z, List.mem_cons_of_mem _ m⟩
    · rintro c l ⟨i, x, a, z, m⟩; exact ⟨i, x, a, z, List.mem_cons_of_mem _ m⟩

/-! ## Guesses in time -/
theorem below_true {p : Prog Q R Prop} (q : Prog Q R Prop) (h : Leaves id p) : q.Below p := fun _ g s =>
  (mean_ind_le_one _ _).trans (le_mean _ fun r m => (ind_pos (lawWith_leaves h s r m)).ge)
theorem below_false (p : Prog Q R Prop) : (pure False : Prog Q R Prop).Below p := fun _ _ _ => by simp
theorem below_or {p p' : Prog Q R Prop} (h : p.Below p') {P P' : Prop} (i : P → P') :
    (p >>= fun w => pure (P ∨ w)).Below (p' >>= fun w => pure (P' ∨ w)) := by
  by_cases b : P'
  · exact below_true _ (Hop.leaves_map p' fun _ => .inl b)
  · simp only [b, mt i b, false_or, bind_pure]; exact h
section
variable (S : System Q R)
def lift : (c : S.Ask) × S.Reply c → (c : S.guessing.Ask) × S.guessing.Reply c
  | ⟨.output e, r⟩ => ⟨.output e, r⟩ | ⟨.act a, r⟩ => ⟨.act (.inl a), r⟩ | ⟨.peek p, r⟩ => ⟨.peek p, r⟩
def guess (g : S.Entry × S.Out) : (c : S.guessing.Ask) × S.guessing.Reply c := ⟨.act (.inr g), ()⟩
theorem serve_hands (n) (p : Prog _ (Two R S.Reply) α) (k s) (l : S.Log) :
    (p.serve (S.hands n).host ()).serve S.guessing.host (k, s, l.map (lift S)) =
      (fun r => ((r.1, ()), r.2.1, r.2.2.1, r.2.2.2.map (lift S))) <$> p.serve S.host (k, s, l) := by
  induction p generalizing k s l with
  | ret a => rfl
  | draw m f ih => exact congrArg (Prog.draw m) (funext fun b => ih b k s l)
  | ask x f ih =>
    refine .trans ?_ (Law.bind_assoc _ _ _).symm
    rcases x with x | e | a | p <;> refine (Law.map_bind _ _ _).trans (.trans ?_ (Law.map_bind _ _ _).symm)
    · exact congrArg (call x).bind (funext fun r => ih r k s l)
    · exact congrArg (S.output k e s).bind (funext fun r => ih r k s (⟨.output e, r⟩ :: l))
    · exact congrArg (S.act k a s).bind (funext fun r => ih r.1 k r.2 (⟨.act a, r.1⟩ :: l))
    · exact congrArg (S.peek k p s).bind (funext fun r => ih r k s l)
theorem serve_guesses (gs : List (S.Entry × S.Out)) (z : Prog _ (Two R S.guessing.Reply) Unit) (k s) (L : S.guessing.Log) :
    (gs.foldl (fun w g => do call (R := Two R S.guessing.Reply) (.inr (.act (.inr g))); w) z).serve S.guessing.host (k, s, L) =
      z.serve S.guessing.host (k, s, gs.map (guess S) ++ L) := by
  induction gs generalizing z with
  | nil => rfl
  | cons g gs ih => exact ih _
theorem guesses_free {m : Q ⊕ S.guessing.Ask → Bool} (hm : ∀ g, m (.inr (.act (.inr g))) = false) (gs : List (S.Entry × S.Out))
    (z : Prog _ (Two R S.guessing.Reply) Unit) (h : Law.Calls m z 0) :
    Law.Calls m (gs.foldl (fun w g => do call (R := Two R S.guessing.Reply) (.inr (.act (.inr g))); w) z) 0 := by
  induction gs generalizing z with
  | nil => exact h
  | cons g gs ih => exact ih _ (Hop.calls_add (n := 0) (Hop.calls_call _ (by simp [hm])) fun _ => h)
theorem fresh_lift (gs : List (S.Entry × S.Out)) {l : S.Log} {e} (h : System.Fresh l e) :
    System.Fresh (S := S.guessing) (gs.map (guess S) ++ l.map (lift S)) e := by
  refine ⟨?_, fun r m => ?_⟩
  · rintro ⟨l', s, o⟩
    refine h.1 ⟨_, ?_, o⟩
    refine (s.filterMap _).trans (List.suffix_rfl.trans (Eq.subst (motive := (· <:+ _)) ?_ List.suffix_rfl))
    clear h s
    induction gs with
    | cons g gs ih => exact ih
    | nil =>
      induction l with
      | nil => rfl
      | cons c l ih => rcases c with ⟨e | a | p, r⟩; exacts [ih, congrArg (_ :: ·) ih, ih]
  · rcases List.mem_append.1 m with m | m
    · obtain ⟨g, -, e⟩ := List.mem_map.1 m; cases e
    · obtain ⟨⟨e | a | p, r⟩, m, e⟩ := List.mem_map.1 m <;> cases e
      exact h.2 _ m
end
theorem predictsForetells : Laws.PredictsForetells := fun Q R S n => by
  refine ⟨fun E A => ?_, relays_of fun m _ => ⟨fun _ => trivial, ?_, fun g _ => ?_⟩, fun A => ⟨lifted_free (c := S.hands n) ?_ (fun _ => trivial) ?_ ?_ A,
    lifted_free (c := S.hands n) ?_ (fun _ => trivial) ?_ ?_ A⟩⟩
  · rw [chance_ran, chance_ran, ran, ran, LawfulMonad.bind_assoc, LawfulMonad.bind_assoc]
    refine Prog.Below.pr (Prog.Below.right _ fun y => ?_) E
    show Prog.Below _ ((((A y.1).serve (S.hands n).host () >>= _).serve S.guessing.host (y.1, y.2, ([] : S.Log).map (lift S))) >>= _)
    rw [serve_seq, serve_hands]
    refine (congrArg (Prog.Below _) ((Law.bind_assoc _ _ _).trans (Law.map_bind _ _ _))).mpr (Prog.Below.right _ fun r => ?_)
    refine (congrArg (fun p => Prog.Below _ (p >>= _)) (serve_guesses S (r.1.take n) _ _ _ _)).mpr ?_
    show Prog.Below (anyOf _ _) (anyOf (List.tails (_ ++ _)) _)
    generalize r.1.take n = gs
    induction gs with
    | nil => exact below_false _
    | cons g gs ih =>
      show Prog.Below ((_ <$> _) >>= _) ((_ <$> _) >>= _)
      rw [bind_map_left, bind_map_left]
      exact Prog.Below.right _ fun y => below_or ih fun h => ⟨fresh_lift S gs h.1, h.2⟩
  · rintro (x | e | a | p) s <;> exact calls_map_call _ _ le_rfl
  · refine Law.calls_mono ?_ (List.length_take_le n g)
    show Law.Calls m (List.foldl _ _ _) _
    generalize g.take n = gs
    suffices h : ∀ z k, Law.Calls m z k → Law.Calls m (gs.foldl (fun w g => do
      call (R := Two R S.guessing.Reply) (.inr (.act (.inr g))); w) z : Prog _ _ Unit) (k + gs.length) by simpa using h (pure ()) 0 trivial
    induction gs with
    | nil => exact fun _ _ => id
    | cons g gs ih =>
      exact fun z k h => Law.calls_mono (ih _ (1 + k) (Hop.calls_add (Hop.calls_one _) fun _ => h)) (by simp; omega)
  · rintro (x | e | a | p) s h
    exacts [⟨_, plain_call rfl le_rfl, rfl⟩, (nomatch h), (nomatch h), ⟨_, plain_call rfl le_rfl, rfl⟩]
  · rintro (x | e | a | p) s h
    exacts [absurd rfl h, calls_map_call _ _ le_rfl, calls_map_call _ _ le_rfl, absurd rfl h]
  · exact fun g _ => guesses_free S (fun _ => rfl) _ _ trivial
  · rintro (x | c) s h
    exacts [⟨_, plain_call rfl le_rfl, rfl⟩, (nomatch h)]
  · rintro (x | e | a | p) s h
    exacts [absurd rfl h, calls_map_call _ _ le_rfl, calls_map_call _ _ le_rfl, calls_map_call _ _ le_rfl]
  · exact fun g _ => guesses_free S (fun _ => rfl) _ _ trivial
end Vrf.Core.Proof
