import Vrf.Vole.Proof.Quantum.Finder
/-! # The real prover with salts from a table of their own, shown early or late -/
noncomputable section
namespace Vrf.Vole
open Classical Common Common.Subgaussian Gadget Shape Qrom Late Function Nizk
open scoped ENNReal
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} {ζ : Ending X} {G α : Type} {RG : G → Type}
attribute [local implicit_reducible] hashed hashedFaker
theorem via_serve {Q Q' Q'' σ : Type} {A : Q → Type} {A' : Q' → Type} {A'' : Q'' → Type} (h : (x : Q) → σ → Prog Q' A' (A x × σ))
    (f : (x : Q') → Prog Q'' A'' (A' x)) (p : Prog Q A α) (s) : (p.serve h s).via f = p.serve (fun x s => (h x s).via f) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw d k ih => exact congrArg (Prog.draw d) (funext fun b => ih b s)
  | ask x k ih => exact (via_bind ..).trans (congrArg _ (funext fun r => ih _ _))
namespace Kit
variable (κ : Kit R X ζ) (side : Table RG) (wit : Wit0 R) (r : X.Sent)
abbrev Both (R : Rel S.K S.Wit S.Pad) (X : Space (S := S)) := Two (Pt.Ans (R := R) (X := X)) fun _ : R.St => X.Salt
def saltAns (b : Prop) (l : List R.St) : (z : Pt R X) → Prog (Pt R X ⊕ R.St) (Both R X) z.Ans
  | .salt s r' => if r' = r ∧ (wit s).isSome ∧ (b ∨ s ∈ l) then call (R := Both R X) (.inr s) else call (R := Both R X) (.inl (.salt s r'))
  | z => call (R := Both R X) (.inl z)
def late (b : Prop) : (c : Ask G (Pt R X) R.St Unit) → List R.St → Prog (Pt R X ⊕ R.St) (Both R X) (c.Reply RG Pt.Ans (Proof κ.O))
  | .other x, _ => pure (side x)
  | .hash z, l => saltAns wit r b l z
  | .prove s _, _ => (wit s).elim (pure none) fun y => call (R := Both R X) (.inr s) >>= fun σ =>
      Core.left (κ.O.coins s σ y.1 >>= κ.rest (s, y.2) y.1 r σ)
theorem late_pointwise (b) : Law.Pointwise oraC (fun _ => true) 1 (lower (κ.late side wit r b)) := fun c l hc => by
  refine ⟨κ.late side wit r b c l, ?_, by cases c <;> first | rfl | cases hc⟩
  cases c with
  | other => trivial
  | prove => cases hc
  | hash z =>
    cases z with
    | salt => simp only [late, saltAns]; split <;> exact ⟨rfl, one_pos, fun _ => trivial⟩
    | _ => exact ⟨rfl, one_pos, fun _ => trivial⟩
theorem late_same (l c) (h : ¬ ∃ s, c = .hash (.salt s r) ∧ (wit s).isSome ∧ s ∉ l) : κ.late side wit r True c l = κ.late side wit r False c l := by
  rcases c with _ | z | _ <;> try rfl
  cases z with
  | salt s r' =>
    simp only [late, saltAns]
    by_cases e : r' = r ∧ (wit s).isSome
    · have : s ∈ l := by_contra fun n => h ⟨s, by rw [e.1], e.2, n⟩
      simp [this]
    · rw [if_neg fun c => e ⟨c.1, c.2.1⟩, if_neg fun c => e ⟨c.1, c.2.1⟩]
  | _ => rfl
variable {κ r} [Fintype (Pt R X)] [Fintype R.St] {ε : ℝ} (ok : κ.H.Ok ε) (hc : κ.co = .derived r)
include ok hc
theorem fixed_from (g : Tab X R) (s σ y) : fixed g (κ.O.coins s σ y.1 >>= κ.rest (s, y.2) y.1 r σ) =
    .pure (κ.given g s σ (r, y) (Prod.map κ.e id (g (.coins (if X.binds then some s else none) σ (S.cut y.1))))).reply := by
  have : κ.O.coins s σ y.1 = Prod.map κ.e id <$> at' (.coins (if X.binds then some s else none) σ (S.cut y.1)) := by
    unfold O hashed; rw [hc]
  rw [this]
  exact fixed_eq_val (p := κ.rest (s, y.2) y.1 r σ _) _ (noDraw_rest ok _ _ _ _)
/-- Shown early, the salts are those of a random oracle. -/
theorem late_true (hs : κ.sa = .hashed) (W : Wits R RG) (hw : W.Valid) (p : Asker RG Pt.Ans R.St Unit (Proof κ.O) Prop) :
    hostedPr (κ.late side (fun s => val side (W s)) r True) Pt.law (fun _ => unif X.Salt) p =
      (mean (pi Pt.law) fun g => mean (fixed (Math.join side g) (p.via (proving W (ζ.prove κ.O)))) ind).toReal := by
  let A (z : Pt R X) := ∃ s, z = .salt s r ∧ (val side (W s)).isSome
  let new (g : Tab X R) (Y : R.St → X.Salt) : Tab X R := Late.fill (fun | .salt s r' => if r' = r then some (Y s) else none | _ => none) g
  let F (g : Tab X R) := mean (fixed (Math.join side g) (p.via (proving W (ζ.prove κ.O)))) ind
  rw [hostedPr, Env.Pr, Env.law_random, Tape.lazy_eq_pi, ← mean_ind_true, mean_bind, ← mean_patch Pt.law A F]
  refine congrArg _ (congrArg _ (funext fun g => ?_))
  rw [mean_write Pt.law (fun _ => True) (fun _ s => Pt.salt s r) (fun _ _ => rfl) (fun _ _ _ e => by injection e) (fun _ _ => trivial)
    (fun _ _ _ => rfl) (fun _ => .refl _) new (fun g y i => by simp [new, Late.fill]) (fun g y z h => by
      cases z with
      | salt s r' => simp only [new, Late.fill]; rw [if_neg fun e => h s (by rw [e])]; rfl
      | _ => rfl), Math.fixed_aside, Env.law_random, Tape.lazy_eq_pi, mean_bind, pi_unif_family]
  refine Eq.trans ?_ (mean_congr _ fun B _ => congrArg _ (funext fun Y => congrArg F
    (show patch A (new g Y) g = patch A (new B Y) g from funext fun z => ?_)))
  swap
  · by_cases a : A z
    · obtain ⟨s, rfl, t⟩ := a; simp [patch, new, Late.fill]
    · simp [patch, a]
  rw [mean_const]
  refine congrArg _ (funext fun Y => ?_)
  set g' := patch A (new g Y) g
  have off (z) (n : ¬ Pt.isSalt z) : g' z = g z := if_neg fun ⟨s, e, _⟩ => n (e ▸ trivial)
  rw [Math.fixed_fill, fixed_map, Late.fixed_serve, mean_map]
  simp only [F]
  rw [fixed_via_law, mean_map]
  refine through (fun _ => ()) (Inv := fun _ => True) (fun _ _ _ _ _ => trivial) (fun c l _ ψ => ?_) p (fun r => ind r.1) [] trivial
  rw [lower, fixed_map, mean_map, mean_map]
  refine congrArg (mean · _) ?_
  cases c with
  | other => rfl
  | hash z =>
    cases z with
    | salt s r' =>
      simp only [late, saltAns, proving]
      split
      · next e =>
        refine congrArg PMF.pure (Eq.symm ((if_pos ⟨s, by rw [e.1], e.2.1⟩).trans ?_))
        simp [new, Late.fill, e.1, Math.join]
      · next e => exact congrArg PMF.pure (Eq.symm (if_neg fun ⟨s', a, t⟩ => e (by cases a; exact ⟨rfl, t, .inl trivial⟩)))
    | _ => exact congrArg PMF.pure (off _ id).symm
  | prove s u =>
    simp only [late, proving]
    rw [fixed_bind (g := Math.join side g'), fixed_wit side g' (hw s).1, PMF.pure_bind]
    cases e : val side (W s) with
    | none => rfl
    | some y =>
      have n : κ.O.nonce = pure r := by unfold O hashed; rw [hc]
      have sl : κ.O.salt s r = at' (.salt s r) := by unfold O hashed; rw [hs]
      have sv : g' (.salt s r) = Y s := (if_pos ⟨s, rfl, by rw [e]; rfl⟩).trans (by simp [new, Late.fill])
      simp only [Option.elim_some, fixed_own, prove_eq, n, pure_bind, sl]
      rw [fixed_bind_val _ (noDraw_call _), fixed_bind_val (p := at' _) _ (noDraw_call _), Math.fixed_left]
      erw [fixed_from ok hc, fixed_from ok hc]
      simp only [at', val_call, sv, Math.join, off (.coins ..) id]
      rw [given_congr ok fun z n => (off z (n.elim mine_salt (by cases z <;> first | exact fun _ => id | exact False.elim))).symm]
      erw [sv]
def same {β : Type} (once : Prop) (s : R.St) (y : R.St × β) : Bool := decide (once ∧ y.1 = s)
omit ok hc [Fintype (Pt R X)] [Fintype R.St] in
theorem same_eq {β : Type} {once s} {y : R.St × β} (h : same once s y = true) : y.1 = s := (of_decide_eq_true h).2
def keys (b : Book (Pt.Ans (R := R) (X := X)) R.St (Proof κ.O) X.Salt) (s : R.St) : Option X.Salt :=
  (b.find? (same True s)).bind (·.2.key)
/-- Shown late, they are drawn at the request. -/
theorem late_false (p : Asker RG Pt.Ans R.St Unit (Proof κ.O) Prop) : hostedPr (κ.late side wit r False) Pt.law (fun _ => unif X.Salt) p =
    won (play side True (pi Pt.law) (κ.anewing wit r κ.realAt) p) := by
  rw [hostedPr, Env.Pr, Env.law_random, Tape.lazy_eq_pi, ← mean_ind_true, mean_bind, won, play, mean_bind]
  refine congrArg _ (congrArg _ (funext fun g => ?_))
  rw [Math.fixed_aside, Env.law_random, lazy_eq_lawWith, via_map, via_serve, mean_map]
  erw [mean_lawWith_map, mean_lawWith_serve]
  let f := κ.anewing wit r κ.realAt g
  let rec' (s σ y) : κ.Out' := { κ.given g s σ (r, y) (Prod.map κ.e id (g (.coins (if X.binds then some s else none) σ (S.cut y.1)))) with
    writes := (saltOv s r σ).or fun _ => none }
  let Inv (u : List R.St × Book Pt.Ans R.St (Proof κ.O) X.Salt) := (∀ s, s ∈ u.1 ↔ ∃ y ∈ u.2, y.1 = s) ∧ ∀ y ∈ u.2,
    (wit y.1 = none ∧ y.2 = ⟨none, none, fun _ => none, False⟩) ∨ ∃ w σ, wit y.1 = some w ∧ y.2 = rec' y.1 σ w
  let h' (c) (u : List R.St × Book Pt.Ans R.St (Proof κ.O) X.Salt) := (desk side True g f c u.2).map fun a => (a.1, notedAfter c u.1, a.2)
  refine ((through (h' := h') (fun u => (u.1, keys u.2)) (Inv := Inv) (fun c u i a ha => ?_) (fun c u i ψ => ?_) p (fun r => ind r.1)
    ([], []) ⟨by simp, by simp⟩).symm.trans (through (h' := h') Prod.snd (Inv := fun _ => True) (fun _ _ _ _ _ => trivial)
    (fun c u _ ψ => mean_map ..) p (fun r => ind r.1) ([], []) trivial))
  · replace ha := (PMF.mem_support_map_iff ..).1 ha
    obtain ⟨a, ha, rfl⟩ := ha
    cases c with
    | prove s u' =>
      simp only [desk] at ha
      split at ha
      · next y e =>
        rw [(PMF.mem_support_pure_iff ..).1 ha]
        have := List.find?_some (p := same True s) e
        refine ⟨fun s' => List.mem_cons.trans ⟨fun h => h.elim (fun h => ⟨y, List.mem_of_find?_eq_some e,
          (same_eq this).trans h.symm⟩) (i.1 s').1, fun h => .inr ((i.1 s').2 h)⟩, i.2⟩
      · obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff ..).1 ha
        refine ⟨fun s' => by simp [notedAfter, i.1 s', eq_comm], List.forall_mem_cons.2 ⟨?_, i.2⟩⟩
        simp only [f, anewing] at ho
        cases e : wit s <;> rw [e] at ho
        · exact .inl ⟨rfl, (PMF.mem_support_pure_iff ..).1 ho⟩
        · obtain ⟨σ, -, ho⟩ := (PMF.mem_support_bind_iff ..).1 ho
          rw [realAt, PMF.pure_map, PMF.mem_support_pure_iff] at ho
          exact .inr ⟨_, σ, rfl, ho⟩
    | _ => rw [(PMF.mem_support_pure_iff ..).1 ha]; exact i
  obtain ⟨l, b⟩ := u
  have wr (z) : b.findSome? (·.2.writes z) = match z with
      | .salt s r' => if r' = r then keys b s else none | _ => none := by
    have i2 := i.2
    clear i
    induction b with
    | nil => cases z <;> simp [keys]
    | cons y b ih =>
      replace ih := ih fun y h => i2 y (List.mem_cons_of_mem _ h)
      have k0 (s) (h : wit s = none) : keys b s = none := by
        rcases e : b.find? (same True s) with _ | y'
        · rw [keys, e]; rfl
        · have := List.find?_some e
          rcases i2 y' (List.mem_cons_of_mem _ (List.mem_of_find?_eq_some e)) with ⟨_, c⟩ | ⟨_, _, c, _⟩
          · rw [keys, e, Option.bind_some, c]
          · rw [(same_eq this), h] at c; cases c
      rw [List.findSome?_cons, ih]
      rcases i2 y List.mem_cons_self with ⟨a, c⟩ | ⟨w, σ, a, c⟩ <;> rw [c] <;> cases z <;> try rfl
      all_goals
        rename_i s r'
        by_cases e : y.1 = s <;> by_cases e' : r' = r <;> simp [keys, same, rec', Ov.or, saltOv, given, e, e', c]
        try (subst e; simpa [keys, same] using k0 _ a)
  have ks (s) : (keys b s).isSome ↔ (wit s).isSome ∧ s ∈ l := by
    rcases e : b.find? (same True s) with _ | y
    · rw [keys, e]
      exact iff_of_false nofun fun h => let ⟨y, m, c⟩ := (i.1 s).1 h.2; List.find?_eq_none.1 e y m (by simpa [same] using c)
    · have := List.find?_some e
      have c := (same_eq this)
      have m := List.mem_of_find?_eq_some e
      rw [keys, e, Option.bind_some, ← c]
      rcases i.2 y m with ⟨a, c⟩ | ⟨_, _, a, c⟩ <;> rw [a, c]
      exacts [iff_of_false nofun nofun, iff_of_true rfl ⟨rfl, (i.1 _).2 ⟨y, m, rfl⟩⟩]
  let H : (x : R.St) → (R.St → Option X.Salt) → PMF (X.Salt × (R.St → Option X.Salt)) := (Env.random fun _ => unif X.Salt).answer
  refine Eq.trans ?_ (show mean (lawWith H ((κ.late side wit r False c l).via (Math.fill g)) (keys b)) (fun a => ψ (a.1, notedAfter c l, a.2)) = _ from by
    erw [Common.under, mean_map, lower, via_map, mean_lawWith_map]; rfl)
  simp only [h', mean_map]
  have hit {s σ} (k : keys b s = some σ) : H s (keys b) = .pure (σ, keys b) := by simp only [H, Env.random, k]
  have miss {s} (k : keys b s = none) : H s (keys b) = (unif X.Salt).map fun σ => (σ, update (keys b) s (some σ)) := by
    simp only [H, Env.random, k]
  cases c with
  | other x => refine (mean_pure ..).trans ?_; symm; exact mean_pure _ _
  | hash z =>
    simp only [desk, view, wr, late, mean_pure]
    cases z with
    | salt s r' =>
      simp only [saltAns]
      by_cases e : r' = r
      · rw [if_pos e]
        cases k : keys b s with
        | none =>
          rw [if_neg fun c => by simpa [k] using (ks s).2 ⟨c.2.1, c.2.2.resolve_left id⟩]
          symm; exact mean_pure _ _
        | some σ =>
          have := (ks s).1 (by rw [k]; rfl)
          rw [if_pos ⟨e, this.1, .inr this.2⟩]
          erw [via_call, lawWith_call, hit k, mean_pure]; rfl
      · rw [if_neg e, if_neg fun c => e c.1]; symm; exact mean_pure _ _
    | _ => symm; exact mean_pure _ _
  | prove s u =>
    have run (σ y T) : lawWith H ((Core.left (κ.O.coins s σ y.1 >>= κ.rest (s, y.2) y.1 r σ) :
        Prog _ (Both R X) _).via (Math.fill g)) T = .pure ((rec' s σ y).reply, T) := by
      have := fixed_from ok hc g s σ y
      generalize (κ.O.coins s σ y.1 >>= κ.rest (s, y.2) y.1 r σ) = q at this ⊢
      have e : lawWith H ((Core.left q : Prog _ (Both R X) _).via (Math.fill g)) T = (fixed g q).map (·, T) := by
        clear this
        induction q with
        | ret => symm; exact PMF.pure_map ..
        | draw d k ih => exact (congrArg d.bind (funext ih)).trans (PMF.map_bind ..).symm
        | ask z k ih => exact ih _
      rw [e, this, PMF.pure_map]
    simp only [desk, late]
    rcases e : b.find? (same True s) with _ | y <;> erw [e]
    · have k : keys b s = none := by rw [keys, e]; rfl
      have up (o : κ.Out') : keys ((s, o) :: b) = update (keys b) s o.key := funext fun s' => by
        by_cases c : s' = s
        · subst c; simp [keys, same]
        · simp [keys, same, c, Ne.symm c]
      simp only [f, anewing, mean_map, up]
      cases wit s with
      | none => simp only [Option.elim_none, mean_pure, ← k, update_eq_self]; symm; exact mean_pure _ _
      | some y =>
        simp only [Option.elim_some, mean_bind, realAt, PMF.pure_map, mean_pure]
        erw [via_bind, via_call, mean_lawWith_call_seq, miss k, mean_map]
        exact congrArg _ (funext fun σ => by erw [run, mean_pure]; rfl)
    · have := List.find?_some e
      obtain rfl := (same_eq this)
      rcases i.2 y (List.mem_of_find?_eq_some e) with ⟨a, c⟩ | ⟨w, σ, a, c⟩
      · simp only [a, c, mean_pure]; symm; exact mean_pure _ _
      · have k : keys b y.1 = some σ := by rw [keys, e, Option.bind_some, c]; rfl
        simp only [a, Option.elim_some, mean_pure]
        erw [via_bind, via_call, mean_lawWith_call_seq, hit k, mean_pure, run, mean_pure, c]
end Kit
end Vrf.Vole
