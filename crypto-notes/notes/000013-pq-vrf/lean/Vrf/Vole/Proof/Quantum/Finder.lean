import Vrf.Vole.Proof.Quantum.Anew
import Quantum.Puncture.Main
import Vrf.Qrom.Played
import Quantum.Lift.Proof.Mixture
/-! # The finder bounds the gap between two hosts that differ at the points of true statements that were not requested -/
noncomputable section
namespace Vrf.Vole
open Classical Common Gadget Shape Qrom Function Nizk Quantum Quantum.Puncture
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {G Z P Y α : Type} {RG : G → Type} {V : Z → Type} {VY : Y → Type}
def oraC {St : Type} : Ask G Z St Unit → Bool | .prove .. => false | _ => true
def hashC {St : Type} : Ask G Z St Unit → Bool | .hash _ => true | _ => false
def proveC {St : Type} : Ask G Z St Unit → Bool | .prove .. => true | _ => false
theorem plays_of {St : Type} {p : Asker RG V St Unit P α} {j q d h n} (a : Counted oraC hashC j q d h p) (b : Law.Calls proveC p n) :
    Plays j q d h n p := by
  constructor
  · convert a using 2 with c c <;> cases c <;> rfl
  · convert b using 2 with c <;> cases c <;> rfl
def notedAfter (c : Ask G Z R.St Unit) (l : List R.St) : List R.St := match c with | .prove s _ => s :: l | _ => l
variable (ans : (c : Ask G Z R.St Unit) → List R.St → Prog (Z ⊕ Y) (Two V VY) (c.Reply RG V P))
def lower (c : Ask G Z R.St Unit) (l : List R.St) : Prog (Z ⊕ Y) (Two V VY) (c.Reply RG V P × List R.St) := (·, notedAfter c l) <$> ans c l
def lower' : (c : Ask G Z R.St Unit ⊕ Empty) → List R.St →
    Prog (Z ⊕ Y) (Two V VY) (Two (Ask.Reply RG V P) (fun _ => Unit) c × List R.St) | .inl c, l => lower ans c l
/-- The chance of a true result under the host. -/
def hostedPr (ν : (z : Z) → PMF (V z)) (μ : (y : Y) → PMF (VY y)) (p : Asker RG V R.St Unit P Prop) : ℝ :=
  (Env.random ν).Pr (aside μ (Prod.fst <$> p.serve (lower ans) []))
theorem serve_aside (μ) (p : Prog (Ask G Z R.St Unit ⊕ Empty) (Two (Ask.Reply RG V P) fun _ => Unit) α) (l) :
    (aside μ p).serve (lower ans) l = p.serve (lower' ans) l := by
  unfold aside
  generalize (fun _ => none) = T
  induction p generalizing l with
  | ret a => rfl
  | draw d k ih => exact congrArg (Prog.draw d) (funext fun b => ih b l)
  | ask x k ih => rcases x with x | x; exacts [congrArg (Prog.bind _) (funext fun r => ih _ _), x.elim]
variable {ans} {side : Table RG} (hs : ∀ g l, ans (.other g) l = pure (side g))
include hs in
theorem serve_side {p : Prog G RG α} (h : NoDraw p) (l) : (p.via fun g => call (R := Two (Ask.Reply (S := R.St) (W := Unit) RG V P) fun _ : Empty => Unit)
    (.inl (.other g))).serve (lower' ans) l = pure (val side p, l) := by
  induction p with
  | ret a => rfl
  | draw d k ih => exact h.elim
  | ask x k ih =>
    show (lower ans (.other x) l).bind _ = _
    rw [lower, hs]; exact ih _ (h _)
theorem serve_each {Q Q' σ β : Type} {A : Q → Type} {A' : Q' → Type} {h : (x : Q) → σ → Prog Q' A' (A x × σ)} {s : σ} {n} {f : Fin n → Prog Q A β}
    {v : Fin n → β} (e : ∀ i, (f i).serve h s = pure (v i, s)) : (each n f).serve h s = pure (v, s) := by
  induction n with
  | zero => exact congrArg (fun v => Prog.ret (v, s)) (Subsingleton.elim ..)
  | succ n ih =>
    refine (Law.serve_bind ..).trans ?_
    rw [e]
    refine (Law.serve_bind ..).trans ?_
    rw [ih fun i => e i.succ]
    exact congrArg (fun v => Prog.ret (v, s)) (Fin.cons_self_tail v)
variable [Fintype R.St] {wit : Wits R RG} (hw : ∀ s, NoDraw (wit s)) {point : R.St → Z}
  {A : Attacker Unit (Ask G Z R.St Unit) (Ask.Reply RG V P) Prop} {q d h n : ℕ}
  (hA : A.Meets hashC (Law.Plain oraC · 1) q d h)
theorem track_pointwise : Law.Pointwise oraC (Sum.elim oraC fun _ => true) 1
    (track (α := α) (Z := Z) (P := P) (V := V) wit).host := fun c u hc =>
  ⟨call (R := Two (Ask.Reply RG V P) fun _ : Empty => Unit) (.inl c), ⟨hc, one_pos, fun _ => trivial⟩, by
    cases c <;> first | rfl | cases hc⟩
include hA in
theorem finder_counts (t : Table (Ask.Reply (S := R.St) (W := Unit) RG V P)) (mine) : let B := watched (track wit) A mine none'
    B.Meets (fun _ => false) (Law.Plain (Sum.elim oraC fun _ => true) · 1) q d 0 ∧
    ∀ (m : Ask G Z R.St Unit → Bool) N, (∀ g, m (.other g) = false) → Law.Calls m (A.tree ()).skel N →
      Law.Calls (Sum.elim m fun _ => false) (B.tree ()).skel N := by
  have c := (Puncture.main.1 _ _ _ _ _ _ _ _ (track wit) (.fixed t) () A _ _ _ 1 q d h
    ⟨hA, track_pointwise, (Quantum.Lifting.mixtures.1 _ _ _).1 t⟩ mine none' true 0).1
  refine ⟨c.1, fun m N hm hN => c.2 _ N ?_⟩
  refine lawCalls_mono (lawCalls_bind (a := 0) (b := N) (lawCalls_map _ (Prog.Calls.law (calls_all (a := 0) fun s => ?_))) fun y => ?_) (by simp)
  · refine Prog.Calls.map ?_
    generalize wit s = p
    induction p with
    | ret a => trivial
    | draw d k ih => exact ih
    | ask x k ih => exact ⟨(congrArg Bool.toNat (hm x)).le, fun r => by rw [Nat.zero_sub]; exact ih r⟩
  · refine lawCalls_mono (lawCalls_bind (a := 1 * N) (b := 0) (calls_serve_one (k := 1) (fun x s => ?_) hN _) fun _ => trivial) (by simp)
    exact lawCalls_map _ ⟨(one_mul _).ge, fun _ => trivial⟩
include hA in
theorem finder_plays (t : Table (Ask.Reply (S := R.St) (W := Unit) RG V P)) (hn : Law.Calls proveC (A.tree ()).skel n) :
    Plays 1 q d h n (finder wit point A) := by
  obtain ⟨a, b⟩ := finder_counts (wit := wit) hA t fun u c => ∃ s, c = .hash (point s) ∧ u.1 s ∧ s ∉ u.2
  refine plays_of (Counted.map ?_ _) (lawCalls_map _ (lawCalls_map _ ?_))
  · refine (playing.2.2.1 Unit _ _ _ _ _ _ _ _ 1 q d h (.inl (inferInstanceAs (Finite Empty)))).2 _ (counted_tree a.1 ?_ (.refl _))
    exact (caps_of_skel (a.2 ()) (b _ h (fun _ => rfl) (hA.2 ()).skel)).mono (fun _ u => Reads.of_plain u fun x hx => by
      rcases x with x | x; exacts [hx, rfl]) le_rfl le_rfl le_rfl
  · have := calls_shadow_skel (a.2 ()) (fun f u => ?_) (b proveC n (fun _ => rfl) hn) A.start
    · refine lawCalls_mono (calls_serve_one (k := 1) (fun x T => ?_) this _) (one_mul n).le
      rcases x with x | x
      exacts [lawCalls_map _ ⟨by cases x <;> exact le_rfl, fun _ => trivial⟩, x.elim]
    · cases f with
      | ret => trivial
      | draw => exact u.elim
      | ask x k =>
        refine ⟨?_, fun r => ?_⟩
        · rcases x with x | x
          · cases x <;> first | exact le_rfl | cases u.1
          · exact x.elim
        · have := u.2.2 r
          cases e : k r <;> rw [e] at this <;> first | trivial | exact this.elim | exact absurd this.2.1 (lt_irrefl _)
/-- The layer of the host. -/
@[reducible] def layerOf (μ : (y : Y) → PMF (VY y)) (ans : (c : Ask G Z R.St Unit) → List R.St → Prog (Z ⊕ Y) (Two V VY) (c.Reply RG V P)) :
    Layer Unit (Ask.Reply (S := R.St) (W := Unit) RG V P) Prop Unit V Prop :=
  ⟨List R.St, Y, VY, μ, fun _ => pure ((), []), lower ans, fun a _ => pure a⟩
theorem pr_id (p : PMF Prop) : Textbook.pr p id = (p True).toReal := by
  rw [Textbook.pr, ← mean_ind, ← mean_ind_true]; rfl
theorem law_aside_same (ν : (z : Z) → PMF (V z)) (μ : (y : Y) → PMF (VY y)) {p p' : Prog (Z ⊕ Y) (Two V VY) α} (e : Same p p') :
    (Env.random ν).law (aside μ p) = (Env.random ν).law (aside μ p') := by
  rw [aside, aside, Env.law_serve, Env.law_serve, Env.law, Env.law]; simp only [e _ _]
include hs hw hA in
theorem finder_under (ν μ) (t : Table (Ask.Reply (S := R.St) (W := Unit) RG V P))
    (pw : Law.Pointwise oraC (fun _ => true) 1 (lower ans)) :
    hostedPr ans ν μ (finder wit point A) = chance (layerOf μ ans) (.random ν) ()
      (watched (layerOf μ ans) A (fun l c => ∃ s, c = .hash (point s) ∧ (val side (wit s)).isSome ∧ s ∉ l) none') (∃ b, · = .found b) := by
  let tr := fun s => (val side (wit s)).isSome
  let mine : (R.St → Bool) × List R.St → Ask G Z R.St Unit → Prop := fun u c => ∃ s, c = .hash (point s) ∧ u.1 s ∧ s ∉ u.2
  let W := watch (track (α := Prop) (V := V) (P := P) wit).host (fun a _ => pure a) mine none' (A.tree ()) (tr, [])
  have first : ((track (α := Prop) (Z := Z) (V := V) (P := P) wit).first ()).serve (lower' ans) [] = pure (((), tr, []), []) := by
    refine (Quantum.serve_map ..).trans ?_
    erw [Quantum.serve_map, serve_each (v := fun i => tr ((Fintype.equivFin R.St).symm i)) fun i =>
      (Quantum.serve_map ..).trans (by erw [serve_side hs (hw _)]; rfl)]
    refine congrArg (fun v => Prog.ret (((), v, []), [])) (funext fun s => ?_)
    simp
  have caps : W.Caps (fun _ => false) (Law.Plain (Sum.elim oraC fun _ => true) · 1) q d 0 := by
    exact (Puncture.main.1 _ _ _ _ _ _ _ _ { track wit with first := fun _ => pure ((), tr, []) } (.fixed t) () A _ _ _ 1 q d h
      ⟨hA, track_pointwise (α := Prop) (wit := wit), (Quantum.Lifting.mixtures.1 _ _ _).1 t⟩ mine none' true 0).1.1.2 ()
  have pw' : Law.Pointwise (Sum.elim oraC fun _ => true) (fun _ => true) 1 (lower' ans) := fun c l hc => by
    rcases c with c | c; exacts [pw c l hc, c.elim]
  have mv := Puncture.main.2.2.2.2.2.2.2.2.2.2.2.1
  have e1 := ((mv _ _ _ _ _ _ _ _ (track (α := Prop) (V := V) (P := P) wit).host (fun a _ => pure a) mine none' (A.tree ()) (tr, [])).2
    _ _ _ (lower' ans) []).1
  have e2 := (mv _ _ _ _ _ _ _ _ (Law.nest (track (α := Prop) (V := V) (P := P) wit).host (lower' ans)) (fun a _ => pure a)
    (fun z => mine z.1) none' (A.tree ()) ((tr, []), [])).1 _ (fun l => ((tr, l), l)) (lower ans) [] (fun c l => by
      show (fun r => _) <$> (lower ans c l >>= fun r => pure _) = _
      simp only [lower, Functor.map_map, bind_pure_comp]
      cases c <;> rfl) rfl
  have al := same_of_alike (shadow_serve (h := lower' ans) (fun v _ => .ret v) caps (fun _ u => stays_plain pw' u) A.start [])
  erw [e1, ← e2] at al
  rw [hostedPr, finder, Quantum.serve_map, Functor.map_map]
  erw [serve_aside]
  rw [chance, Textbook.pr, ← mean_ind, Env.Pr, ← mean_ind_true]
  refine congrArg ENNReal.toReal ?_
  have sh : (watched (track wit) A mine none').shadow () = ((track wit).first ()).bind fun y =>
    (watch (track (α := Prop) (V := V) (P := P) wit).host (fun a _ => pure a) mine none' (A.tree ()) y.2).shadow A.start := shadow_after ..
  erw [sh, Law.serve_bind, first, ← law_aside_same ν μ al, ← mean_map _ (fun v : Verdict Prop => ∃ b, v = .found b) ind, ← Env.law_map]
  refine congrArg (fun p => mean ((Env.random ν).law p) ind) ?_
  simp only [aside, Quantum.serve_map, Functor.map_map]
  erw [Quantum.serve_map, Functor.map_map]
  rfl
include hw hA in
/-- The semi-classical lemma, with the finder under the late host. -/
theorem finder_gap {ans' : (c : Ask G Z R.St Unit) → List R.St → Prog (Z ⊕ Y) (Two V VY) (c.Reply RG V P)} (ν μ)
    (t : Table (Ask.Reply (S := R.St) (W := Unit) RG V P)) (hs : ∀ g l, ans (.other g) l = pure (side g))
    (pw : Law.Pointwise oraC (fun _ => true) 1 (lower ans))
    (pw' : Law.Pointwise oraC (fun _ => true) 1 (lower ans'))
    (same : ∀ l c, (¬ ∃ s, c = .hash (point s) ∧ (val side (wit s)).isSome ∧ s ∉ l) → ans' c l = ans c l) :
    |hostedPr ans ν μ (A.shadow ()) - hostedPr ans' ν μ (A.shadow ())| ≤ √((4 * d + 1) * hostedPr ans ν μ (finder wit point A)) := by
  have e : (Sum.elim (fun _ : Z => true) fun _ : Y => true) = fun _ => true := funext fun x => by cases x <;> rfl
  have := (Puncture.main.2.2.1 _ _ _ _ _ _ _ _ (layerOf μ ans) (.random ν) () A _ _ (fun _ => true) 1 q d h
    ⟨hA, e ▸ pw, (Quantum.Lifting.mixtures.1 _ _ _).2 ν⟩ (lower ans') _ id (e ▸ pw') fun l c n => by rw [lower, same l c n]; rfl).2.2.1
  have run (ans : (c : Ask G Z R.St Unit) → List R.St → Prog (Z ⊕ Y) (Two V VY) (c.Reply RG V P)) :
      Textbook.pr ((Env.random ν).law ((layerOf μ ans).run A.shadow ())) id = hostedPr ans ν μ (A.shadow ()) := pr_id _
  rw [run] at this
  erw [run] at this
  refine this.trans_eq (congrArg (fun x => √((4 * d + 1 : ℝ) * x)) ?_)
  rw [finder_under hs hw hA ν μ t pw, finds, finds, chance, chance, chance, Textbook.pr, Textbook.pr, Textbook.pr, ← mean_ind, ← mean_ind,
    ← mean_ind, ← ENNReal.toReal_add (mean_ind_ne_top _ _) (mean_ind_ne_top _ _), ← Common.mean_add]
  refine congrArg _ (congrArg _ (funext fun v => ?_))
  rcases v with (_ | _) | _ | _ <;> simp
end Vrf.Vole
