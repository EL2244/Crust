import Vrf.Qrom.Proof.Normal.Runs
/-! # The games on outputs at a fixed table of values, as one program on the tables of H′ and outputs -/
noncomputable section
namespace Vrf.Qrom.Normal
open Classical Vrf.Core Function Vrf.Math
open Quantum (Still Mixture Tabled Code)
open Common hiding right
open scoped ENNReal
variable {Q J Y En α : Type} {R : Q → Type} {S : System Q R} (W : Valued S) (cell : En → S.Entry) (name : S.Pub → En → J)
  (g : (x : Q) → R x)

/-- The parties' state, the acts, and whether a call of H′ has named a value that was not open. -/
abbrev St (S : System Q R) := S.σ × List (S.Act × Bool) × Prop
/-- The value and the output of an entry. -/
def worth (k : S.Pub) (c : S.Entry) (s : S.σ) : Option S.Out := Hop.eval g (W.val k c s)
def given (k : S.Pub) (c : S.Entry) (s : S.σ) : Option S.Out := Hop.eval g (S.output k c s)
theorem fixed_worth (k c s) : fixed g (W.val k c s) = .pure (worth W g k c s) := Hop.fixed_eval g (W.plain k c s)
include W in
theorem fixed_given (k c s) : fixed g (S.output k c s) = .pure (given g k c s) :=
  Hop.fixed_eval g (by rcases W.shows k c s with e | e <;> rw [e]; exacts [W.plain k c s, trivial])
theorem worth_of_given {k c s v} (h : given g k c s = some v) : worth W g k c s = some v := by
  unfold given at h; rcases W.shows k c s with e | e <;> rw [e] at h; exacts [h, nomatch h]
theorem worth_act {k a s r} (h : r ∈ (fixed g (S.act k a s)).support) (c) : worth W g k c r.2 = worth W g k c s :=
  congrArg (Hop.eval g) (fixed_leaves g (W.keeps k a s) r h c)
/-- The point of the tables that answers H′ at z. -/
def point (k : S.Pub) (w : Prop) (s : St S) : J × S.Out → (J × S.Out) ⊕ En :=
  spot (owner name k) fun e => if w ∨ System.Opened s.2.1 (cell e) then worth W g k (cell e) s.1 else none
/-- The call names a value that is not open. -/
def New (k : S.Pub) (s : St S) (z : J × S.Out) : Prop :=
  ∃ e, owner name k z.1 = some e ∧ worth W g k (cell e) s.1 = some z.2 ∧ ¬ System.Opened s.2.1 (cell e)
variable (Y) in
/-- The real game if w holds, and else the ideal one. -/
def canon (k : S.Pub) (w : Prop) : (c : _) → St S → Prog _ (Tables (J × S.Out) En Y) (Above cell name (Y := Y) c × St S)
  | .inl (.inl x), s => pure (g x, s)
  | .inl (.inr z), s => (·, s.1, s.2.1, s.2.2 ∨ New W cell name g k s z) <$> call (point W cell name g k w s z)
  | .inr (.output e), s => (·, s) <$> if (given g k (cell e) s.1).isSome then some <$> call (.inr e) else pure none
  | .inr (.act a), s => (fun r => (r.1, r.2, (a, S.done a r.1) :: s.2.1, s.2.2)) <$> sample (fixed g (S.act k a s.1))
  | .inr (.peek p), s => (·, s) <$> sample (fixed g (S.peek k p s.1))
/-- The run from a start. -/
def play (w : Prop) (A : (hashed S Y cell name).Player α) (y : S.Pub × S.σ) : Prog _ (Tables (J × S.Out) En Y) (α × St S) :=
  (A y.1).serve (canon Y W cell name g y.1 w) (y.2, [], False)
variable (μ : PMF Y)
theorem fixed_up {Z : Type} {V : Z → Type} (t : (z : Z) → V z) (p : Prog Q R α) :
    fixed (Math.join g t) (Quantum.Borrow.up p) = fixed g p := fixed_left _ p
theorem fixed_up₂ {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} (t : (z : Z) → V z) (t' : (z : Z') → V' z) (p : Prog Q R α) :
    fixed (Math.join (Math.join g t) t') (p.via fun x => call (.inl (.inl x))) = fixed g p := fixed_via _ _ _ (fun _ => rfl) p
theorem checks_eq (any wide : Bool) (A : (hashed S Y cell name).Player Prop) :
    fixed g ((probed W any).bare.run ((toChecks W cell name μ any wide).run A) ()) =
      (fixed g S.start).bind fun y => drawn μ (Prod.fst <$> play W cell name g (any ∧ wide) A y) := by
  rw [← Env.law_sample_seq]
  refine (congrArg (fixed g) (run_aside (V := Tables (J × S.Out) En Y) _ _ _ _)).trans
    (aside_drawn (V := Tables (J × S.Out) En Y) (T := J × S.Out ⊕ En) (fun _ => id) injective_id (fun _ => PMF.map_id _) fun t => ?_)
  refine start_eq (g := Math.join g t) (fun y => (y.1, y.1, y.2, [])) ?_ fun y => ?_
  · simp only [System.bare, left, fixed_up, fixed_map, PMF.map_comp]; rfl
  refine (congrArg _ (serve_nest ..)).trans ((fixed_seq ..).trans (.trans ?_ (fixed_seq ..).symm))
  refine run_eq (fun s s' => s = (y.1, y.1, s'.1, s'.2.1)) ?_ (fun _ _ _ _ => rfl) _ rfl
  rintro c _ s rfl F F' H
  rcases c with (x | z) | e | a | p
  all_goals dsimp only [Law.nest, toChecks, canon, System.bare]
  all_goals simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, decide_eq_true_eq, PMF.bind_bind, PMF.map_bind, PMF.map_comp, point, spot, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join]
  · exact H _ _ _ rfl
  · cases owner name y.1 z.1 with
    | none => exact (PMF.pure_bind ..).trans (H _ _ _ rfl)
    | some e =>
      simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, decide_eq_true_eq, PMF.bind_bind, PMF.map_bind, PMF.map_comp, point, spot, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join]
      split_ifs <;> first | exact (PMF.pure_bind ..).trans (H _ _ _ rfl) | simp_all
  · split_ifs <;> simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, decide_eq_true_eq, PMF.bind_bind, PMF.map_bind, PMF.map_comp, point, spot, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join] <;> exact H _ _ _ rfl
  · exact congrArg _ (funext fun r => H _ _ _ rfl)
  · exact congrArg _ (funext fun r => H _ _ _ rfl)

theorem ideal_eq (A : (hashed S Y cell name).Player Prop) :
    fixed g (aside (fun _ => μ) (((honest W Y cell name).game fun _ => μ).run A ())) =
      (fixed g S.start).bind fun y => drawn μ (Prod.fst <$> play W cell name g False A y) := by
  rw [← Env.law_sample_seq]
  refine aside_aside_drawn (fun _ => rfl) fun t => ?_
  refine start_eq (fun y => (y.1, (y.1, y.2, fun _ => none), [])) ?_ fun y => ?_
  · dsimp only [System.Sim.game, honest, System.Sim.under]
    simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, decide_eq_true_eq, PMF.bind_bind, PMF.map_bind, PMF.map_comp, point, spot, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join]
  refine (fixed_seq ..).trans (.trans ?_ (fixed_seq ..).symm)
  refine run_eq (σ := (S.Pub × S.σ × ((a : S.Act) → Option (S.Ans a))) × List (S.Act × Bool))
    (fun s s' => ∃ u, s = ((y.1, s'.1, u), s'.2.1)) ?_ (fun _ _ _ _ => rfl) _ ⟨_, rfl⟩
  rintro c _ ⟨s, l, b⟩ ⟨u, rfl⟩ F F' H
  rcases c with (x | z) | e | a | p
  all_goals dsimp only [System.Sim.game, honest, System.Sim.under, canon, matched]
  all_goals simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, decide_eq_true_eq, PMF.bind_bind, PMF.map_bind, PMF.map_comp, point, spot, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join]
  · exact H _ _ _ ⟨_, rfl⟩
  · cases owner name y.1 z.1 with
    | none => exact (PMF.pure_bind ..).trans (H _ _ _ ⟨_, rfl⟩)
    | some e =>
      have o : System.Opened (S := hashed S Y cell name) l e = System.Opened (S := S) l (cell e) := rfl
      by_cases System.Opened l (cell e) <;> by_cases worth W g y.1 (cell e) s = some z.2 <;> simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, decide_eq_true_eq, PMF.bind_bind, PMF.map_bind, PMF.map_comp, point, spot, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join] <;>
        simp only [*, if_true, if_false, or_true, or_false, reduceCtorEq] <;> simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, decide_eq_true_eq, PMF.bind_bind, PMF.map_bind, PMF.map_comp, point, spot, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join] <;> (try simp only [*, if_true, if_false]) <;>
        (try simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, decide_eq_true_eq, PMF.bind_bind, PMF.map_bind, PMF.map_comp, point, spot, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join]) <;> exact H _ _ _ ⟨_, rfl⟩
  · split_ifs <;> simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, decide_eq_true_eq, PMF.bind_bind, PMF.map_bind, PMF.map_comp, point, spot, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join] <;> exact H _ _ _ ⟨_, rfl⟩
  · simp only [update_self]; simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, decide_eq_true_eq, PMF.bind_bind, PMF.map_bind, PMF.map_comp, point, spot, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join]; exact congrArg _ (funext fun r => H _ _ _ ⟨_, rfl⟩)
  · exact congrArg _ (funext fun r => H _ _ _ ⟨_, rfl⟩)
theorem owner_name {k : S.Pub} (h : Injective (name k)) (e : En) : owner name k (name k e) = some e := by
  have x : ∃ e', name k e' = name k e := ⟨e, rfl⟩
  rw [owner, dif_pos x, h x.choose_spec]
theorem name_owner {k : S.Pub} {j e} (h : owner name k j = some e) : name k e = j := by
  unfold owner at h; split_ifs at h with x; cases h; exact x.choose_spec
theorem point_true {k : S.Pub} {s₀ : S.σ} {s : St S} (h : ∀ c, worth W g k c s.1 = worth W g k c s₀) :
    point W cell name g k True s = spot (owner name k) fun e => worth W g k (cell e) s₀ := by simp only [point, true_or, if_true, h]
/-- A program on H′, from a start with distinct names, reads H′ through the overlay. -/
theorem real_drawn (y : S.Pub × S.σ) {p : Prog _ (Hash R (J × S.Out) Y) α} {p' : Prog _ (Tables (J × S.Out) En Y) α}
    (h : ∀ t, fixed (Math.join g fun z => t (spot (owner name y.1) (fun e => worth W g y.1 (cell e) y.2) z)) p = fixed t p') :
    fixed g (aside (fun _ => μ) p) = drawn μ p' :=
  aside_drawn (fun _ => id) (spot_injective _ fun _ _ _ a b => (name_owner name a).symm.trans (name_owner name b)) (fun _ => PMF.map_id _) h
theorem real_eq (A : (hashed S Y cell name).Player Prop) (y : S.Pub × S.σ) (inj : Injective (name y.1)) :
    fixed g (aside (fun _ => μ) ((A y.1).serve (hashed S Y cell name).bare.host y >>= fun r => pure r.1)) =
      drawn μ (Prod.fst <$> play W cell name g True A y) := by
  refine real_drawn W cell name g μ y fun t => (fixed_seq ..).trans (.trans ?_ (fixed_seq ..).symm)
  refine run_eq (fun s s' => s = (y.1, s'.1) ∧ ∀ c, worth W g y.1 c s'.1 = worth W g y.1 c y.2) ?_ (fun _ _ _ _ => rfl) _ ⟨rfl, fun _ => rfl⟩
  rintro c _ s ⟨rfl, i⟩ F F' H
  rcases c with (x | z) | e | a | p
  all_goals dsimp only [System.bare, canon, outer]
  · simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, decide_eq_true_eq, PMF.bind_bind, PMF.map_bind, PMF.map_comp, point, spot, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join]; exact H _ _ _ ⟨rfl, i⟩
  · rw [point_true W cell name g i]; simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, decide_eq_true_eq, PMF.bind_bind, PMF.map_bind, PMF.map_comp, point, spot, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join]; exact H _ _ _ ⟨rfl, i⟩
  · simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, decide_eq_true_eq, PMF.bind_bind, PMF.map_bind, PMF.map_comp, point, spot, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join]
    cases v : given g y.1 (cell e) s.1 with
    | none => simp only [Option.isSome, Bool.false_eq_true, if_false]; simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, decide_eq_true_eq, PMF.bind_bind, PMF.map_bind, PMF.map_comp, point, spot, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join]; exact H _ _ _ ⟨rfl, i⟩
    | some u =>
      simp only [Option.isSome, if_true]; simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, decide_eq_true_eq, PMF.bind_bind, PMF.map_bind, PMF.map_comp, point, spot, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join]
      rw [owner_name (En := En) name inj e, Option.elim_some, if_pos ((i _).symm.trans (worth_of_given W g v))]; exact H _ _ _ ⟨rfl, i⟩
  · simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, decide_eq_true_eq, PMF.bind_bind, PMF.map_bind, PMF.map_comp, point, spot, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join]; exact bind_congr_support _ fun r hr => H _ _ _ ⟨rfl, fun c => (worth_act W g hr c).trans (i c)⟩
  · simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, decide_eq_true_eq, PMF.bind_bind, PMF.map_bind, PMF.map_comp, point, spot, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join]; exact congrArg _ (funext fun r => H _ _ _ ⟨rfl, i⟩)
end Vrf.Qrom.Normal
