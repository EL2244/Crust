import Vrf.Vole.Sound.Proof.Ok
import Vrf.Vole.Sound.Proof.Trace
import Vrf.Vole.Proof.Val
import Vrf.Vole.Rounds.Main
/-! # Runs of the verifier and the simulator, read in a table -/
noncomputable section
namespace Vrf.Vole.Sound
open Classical Common Gadget Shape Rounds Function
section General
variable {Z α : Type} {V : Z → Type} {T : Table V} {g g' : (z : Z) → V z}
theorem Can.val {p : Prog Z V α} {a} (n : NoDraw p) (x : Extends g T) (h : Can T p a) : val g p = a := by
  induction p with
  | ret b => exact h
  | draw => exact n.elim
  | ask z k ih => obtain ⟨v, a, b⟩ := h; cases x z v a; exact ih _ (n _) b
theorem via_same {o : Z → Bool} {f : (z : Z) → Prog Z V (V z)} (hf : ∀ z, o z = false → f z = call z) {p : Prog Z V α}
    (h : p.Calls o 0) : p.via f = p := by
  induction p with
  | ret b => rfl
  | draw l k ih => exact congrArg _ (funext fun b => ih b (h b))
  | ask z k ih =>
    have c : o z = false := by simpa using h.1
    show (f z >>= fun v => (k v).via f) = _
    rw [hf z c]; exact congrArg _ (funext fun v => ih v (by simpa using h.2 v))
theorem val_same {o : Z → Bool} (e : ∀ z, o z = false → g z = g' z) {p : Prog Z V α} (h : p.Calls o 0) : val g p = val g' p := by
  induction p with
  | ret b => rfl
  | draw l k ih => exact ih _ (h _)
  | ask z k ih =>
    have c : o z = false := by simpa using h.1
    show val g (k (g z)) = val g' (k (g' z))
    rw [← e z c]; exact ih _ (by simpa using h.2 _)
theorem zero_bind {β : Type} {o : Z → Bool} {p : Prog Z V α} {f : α → Prog Z V β} (h : p.Calls o 0) (h' : ∀ a, (f a).Calls o 0) :
    (p >>= f).Calls o 0 := h.bind h'
end General

variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} {μ : Ending X} {κ : Kit R X μ} {T : Tb R X}
  {Tr : Trees S (Pt.Ans (R := R) (X := X)) X.Salt} {e : X.Tops ≃ Tr.Tops} {co : Coins X.Key X.Sent}
  {y : Hd2 R X} {ε : ℝ} {D : R.Doom ε} {g : (z : Pt R X) → z.Ans}
local notation "C₀" => digests R X
local notation "C" => Ending.chain R μ
local notation "O" => hashed Tr e (Ending.chain R μ) κ.sa co
def isLast : Pt R X → Bool | .grind .. | .delta .. => true | _ => false
/-- The trees draw nothing, and read their nodes alone. -/
def Plain (Tr : Trees S (Pt.Ans (R := R) (X := X)) X.Salt) : Prop := ∀ σ c op, NoDraw (Tr.regrow σ c op) ∧
  ∀ o : Pt R X → Bool, (∀ p s, o (.node σ p s) = false) → (Tr.regrow σ c op).Calls o 0
section Any
variable {C' : X.Chain R}
local notation "O'" => hashed Tr e C' κ.sa co
theorem recover_only (pl : Plain Tr) {o : Pt R X → Bool} {σ} (a : ∀ p s, o (.node σ p s) = false)
    (b : ∀ i j s, o (.leaf σ i j s) = false) (c : ∀ t k l, o (.label σ t k l) = false) (π) : ((O').recover σ π).Calls o 0 := by
  refine zero_bind ((pl _ _ _).2 o a) fun s => ?_
  rcases s with _ | s
  · trivial
  have leafy (x : Σ i, Idx (S.n i)) : (if x.2 = part π.later.c x.1 then pure (π.hidden x.1, 0, 0) else
      (O').leaf σ x.1 x.2 (s x.1 x.2)).Calls o 0 := by split; exacts [trivial, .call_zero (b ..) 0]
  refine zero_bind (by simpa using calls_allD (a := 0) fun x => leafy x) fun t => zero_bind (by simpa using calls_all (a := 0) (f := fun k => (O').hash σ _ k _) fun k : S.E => .call_zero (c ..) 0) fun _ => trivial
theorem noDraw_recover (pl : Plain Tr) (σ π) : NoDraw ((O').recover σ π) := by
  refine noDraw_bind (pl _ _ _).1 fun s => ?_
  rcases s with _ | s
  · trivial
  exact noDraw_bind (noDraw_allD fun x => noDraw_ite trivial (noDraw_call _)) fun t =>
    noDraw_bind (noDraw_all fun k => noDraw_call _) fun _ => trivial
theorem rounds_early (k a h l) : ((C₀).rounds k a h l).Calls isLast 0 := by
  induction k generalizing h l with
  | zero => trivial
  | succ k ih => exact zero_bind (.call_zero rfl 0) fun _ => zero_bind (.call_zero rfl 0) fun _ => ih ..
theorem can_salt {s r σ} (h : Can T ((O').salt s r) σ) : κ.Salted T s σ := by
  unfold Kit.Salted; simp only [hashed] at h
  split <;> simp_all only
  exacts [⟨r, can_call.1 h⟩, ⟨r, h⟩]
theorem noDraw_salt (s r) : NoDraw ((O').salt s r) := by
  simp only [hashed]; split
  exacts [noDraw_call _, trivial, trivial]
theorem salt_early (s r) : ((O').salt s r).Calls isLast 0 := by
  simp only [hashed]; split
  exacts [.call_zero rfl 0, trivial, trivial]
end Any
theorem can_rounds {k r a h l out} (n : r + k = R.more) (m : κ.Mid T r y h l) (c : Can T ((C₀).rounds k a h l) out) :
    κ.Mid T R.more y out.1 out.2 := by
  induction k generalizing r h l with
  | zero => cases c; cases n; exact m
  | succ k ih =>
    obtain ⟨v, a, h', b, c⟩ := c
    have : k = R.more - 1 - r := by omega
    subst this
    exact ih (r := r + 1) (by omega) ⟨_, _, _, _, m, a, b, rfl⟩ c
/-- The digest h ends a chain from the statement s, with the message m₁. -/
def Kit.Tip (κ : Kit R X μ) (T : Tb R X) (s : R.St) (m₁ : R.Msg) (h : X.D) : Prop :=
  ∃ (y : Hd2 R X) (h' : X.D), y.s = s ∧ y.m1 = m₁ ∧ (∃ l, κ.Mid T R.more y h' l) ∧ ∃ a a0, Kit.Third μ T h' a a0 h
theorem Kit.Tip.mono {T' s m h} (g : Grows T T') (t : κ.Tip T s m h) : κ.Tip T' s m h :=
  let ⟨y, h', a, b, ⟨l, c⟩, x, x0, d⟩ := t; ⟨y, h', a, b, ⟨l, c.mono g⟩, x, x0, d.mono g⟩
theorem Kit.Tip.unique {s s' m m' h} (n : κ.Named) (c : ¬ κ.links.Clash T) (t : κ.Tip T s m h) (t' : κ.Tip T s' m' h) :
    s = s' ∧ m = m' := by
  obtain ⟨y, h₁, rfl, rfl, ⟨l, a⟩, x, x0, d⟩ := t
  obtain ⟨y', h₁', rfl, rfl, ⟨l', a'⟩, x', x0', d'⟩ := t'
  cases (d.unique c d').1
  obtain ⟨-, rfl, -⟩ := a.unique n c a'
  exact ⟨rfl, rfl⟩
theorem can_third {h a a0 h'} (c : Can T ((C).third h a a0) h') : ∃ b b0, Kit.Third μ T h b b0 h' ∧ (a = 0 → a0 = 0 → b = a ∧ b0 = a0) ∧
    (¬ μ.brief → b = a ∧ b0 = a0) := by
  cases μ
  case two | least => exact ⟨0, 0, ⟨can_pure.1 c, rfl, rfl⟩, fun a b => ⟨a.symm, b.symm⟩, fun n => (n trivial).elim⟩
  all_goals exact ⟨_, _, can_call.1 c, fun _ _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩
theorem fake_tip {F : Faker (O)} {s say m} (h : Can T ((O).fake F (s, say)) (some m)) : ∃ u c, κ.Tip T s (say.2 u [c]) m.h := by
  obtain ⟨m0, tell⟩ := say
  simp only [Ops.fake, can_bind] at h
  obtain ⟨r, -, σ, hσ, plan, -, h⟩ := h
  split at h
  swap
  · cases h
  simp only [can_bind] at h
  obtain ⟨_, -, _, -, _, -, _, -, α, -, a, -, u, -, rec, -, h⟩ := h
  split at h
  swap
  · cases h
  simp only [can_bind, can_pure, Option.some.injEq] at h
  obtain ⟨h₁, a₁, ⟨M, c⟩, a₂, h₂, a₃, out, a₄, χ, -, h₃, a₅, _, -, rfl⟩ := h
  obtain ⟨b, b0, a₅, -⟩ := can_third a₅
  exact ⟨u, c, ⟨⟨s, σ, _, m0⟩, M, α, _, _⟩, out.1, rfl, rfl,
    ⟨_, can_rounds (r := 0) (zero_add _) ⟨h₁, c, ⟨can_call.1 a₁, .inr (can_salt hσ)⟩, can_call.1 a₂, can_call.1 a₃, rfl⟩
      ((μ.rounds_eq ..).subst (motive := (Can T · out)) a₄)⟩, _, _, a₅⟩

section Replay
variable {s : R.St} {σ : X.Salt} {f : S.First} {q : S.Tags} {π : (digests R X).Later} (x : Extends g T)
include x
theorem can_stages {k r} {a : Fin k → List R.Ch → R.Msg} {out} (n : r + k = R.more) (ha : ∀ (i : Fin k) c, a i c = π.msgs ⟨r + i, by omega⟩)
    (m : κ.Mid T r y ((C₀).stage g s σ f q π r).1 ((C₀).stage g s σ f q π r).2)
    (c : Can T ((C₀).rounds k a ((C₀).stage g s σ f q π r).1 ((C₀).stage g s σ f q π r).2) out) :
    out = (C₀).stage g s σ f q π R.more ∧ ∀ r', r ≤ r' → r' ≤ R.more →
      κ.Mid T r' y ((C₀).stage g s σ f q π r').1 ((C₀).stage g s σ f q π r').2 ∧
      (r' < R.more → T (.ask (idx R r') ((C₀).stage g s σ f q π r').1) ≠ none) := by
  induction k generalizing r with
  | zero => cases c; cases n; exact ⟨rfl, fun r' a b => by cases le_antisymm a b; exact ⟨m, fun h => (lt_irrefl _ h).elim⟩⟩
  | succ k ih =>
    obtain ⟨v, a₁, h', b, c⟩ := c
    have : k = R.more - 1 - r := by omega
    subst this
    rw [ha] at b c
    have st : (C₀).stage g s σ f q π (r + 1) = (h', (v, π.msgs ⟨r, by omega⟩) :: ((C₀).stage g s σ f q π r).2) := by
      rw [Chain.stage, dif_pos (by omega), ← x _ _ a₁, ← x _ _ b]; rfl
    obtain ⟨i, j⟩ := ih (r := r + 1) (a := fun i => a i.succ) (by omega) (fun i c => by rw [ha]; congr 2; simp; omega)
      (by rw [st]; exact ⟨_, _, _, _, m, a₁, b, rfl⟩) (by rw [st]; exact c)
    refine ⟨i, fun r' a b => ?_⟩
    rcases a.eq_or_lt with rfl | a
    exacts [⟨m, fun _ => Kit.known a₁⟩, j r' a b]
variable {π : (Ending.chain R μ).Later}
/-- The later messages, read in the chain of digests. -/
abbrev plainly (π : (Ending.chain R μ).Later) : (digests R X).Later := ⟨π.m0, π.α, π.m1, π.msgs, π.a, π.c, π.ctr⟩
omit x in
theorem stage_eq (r) : (C).stage g s σ f q π r = (C₀).stage g s σ f q (plainly π) r := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [Chain.stage, ih]; rfl
theorem can_chi {h χ} (c : Can T ((C).chi h) χ) : Kit.Chi μ T h χ ∧ val g ((C).chi h) = χ := by
  refine ⟨?_, c.val (μ.noDraw_chi h) x⟩
  cases μ
  exacts [can_call.1 c, (can_pure.1 c).symm, can_call.1 c, can_call.1 c, (can_pure.1 c).symm]
theorem can_replay {h} (sa : κ.Salted T s σ) (c : Can T ((C).replay s σ f q π) h) :
    κ.Tip T s π.m1 h ∧ T (Hd.pt ⟨s, σ, f, π.m0⟩) = some ((C).h₁ g s σ f π) ∧ T (.one ((C).h₁ g s σ f π)) = some ((C).c₁ g s σ f π) ∧
    (μ.Ok R → (μ.single → κ.Ready T) → Can T ((C).last h π.ctr) (some π.c) → (C).LuckyOn s μ.takes g σ f q π D (κ.P T σ f) → κ.Luck T D) := by
  simp only [Chain.replay, can_bind] at c
  obtain ⟨h₁, a₁, ⟨M, c₁⟩, a₂, h₂, a₃, out, a₄, χ, a₅, a₆⟩ := c
  replace a₁ := can_call.1 a₁; replace a₂ := can_call.1 a₂; replace a₃ := can_call.1 a₃
  have e₁ : (C).h₁ g s σ f π = h₁ := x _ _ a₁
  have e₂ : (C).c₁ g s σ f π = (M, c₁) := by rw [Chain.c₁, e₁]; exact x _ _ a₂
  have e₃ : (C).β g s σ f q π = R.beta s π.m0 M π.α q (S.lift π.c) := by rw [Chain.β, e₂]
  have e₄ : (C₀).stage g s σ f q (plainly π) 0 = (h₂, [(c₁, π.m1)]) := by
    rw [← stage_eq, Chain.stage, e₁, e₂, e₃, ← x _ _ a₃]; rfl
  let y : Hd2 R X := ⟨⟨s, σ, f, π.m0⟩, M, π.α, R.beta s π.m0 M π.α q (S.lift π.c), π.m1⟩
  have st : κ.Start T y.toHd h₁ := ⟨a₁, .inr sa⟩
  obtain ⟨rfl, j⟩ := can_stages (κ := κ) (y := y) (π := plainly π) (q := q) (a := fun r _ => π.msgs r) (out := out) x (r := 0)
    (zero_add _) (fun i c => by simp) (by rw [e₄]; exact ⟨h₁, c₁, st, a₂, a₃, rfl⟩) (by rw [e₄, ← μ.rounds_eq]; exact a₄)
  rw [← funext (stage_eq (μ := μ))] at j a₅ a₆
  obtain ⟨a₅, e₅⟩ : _ ∧ (C).χ g s σ f q π = χ := can_chi x a₅
  have eA : (C).passedOn s μ.takes g σ f q π (κ.P T σ f) = κ.A T y := by rw [Chain.passedOn, e₂, e₃]; rfl
  have fin := (j _ (Nat.zero_le _) le_rfl).1
  obtain ⟨b, b0, a₆, z, z'⟩ := can_third a₆
  refine ⟨⟨y, _, rfl, rfl, ⟨_, fin⟩, _, _, a₆⟩, e₁ ▸ a₁, by rw [e₁, e₂]; exact a₂, fun ok rd la lk => ?_⟩
  simp only [Chain.LuckyOn, eA, Chain.a₀, Chain.φ, e₅, e₂] at lk
  rcases lk with lk | ⟨r, hr, lk⟩ | lk | lk
  · exact .inl ⟨_, _, a₂, _, st, lk⟩
  · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 ((j r (Nat.zero_le _) hr.le).2 hr)
    exact .inl ⟨_, _, hv, r, y, _, rfl, (j r (Nat.zero_le _) hr.le).1, x _ _ hv ▸ lk⟩
  · cases μ
    case two | least => exact lk.1.elim fun k _ => (ok.1.false k).elim
    all_goals exact .inl ⟨_, _, a₅, y, _, fin, lk⟩
  · obtain ⟨rfl, rfl⟩ := (Classical.em μ.brief).elim (fun e => by
      have : IsEmpty (Fin S.dm) := by rw [(μ.brief_ok ok e).2]; infer_instance
      have := (μ.brief_ok ok e).1
      exact z (Subsingleton.elim ..) (by simp [Rel.const, show R.batch s π.m0 _ χ = 0 from funext fun _ => Fintype.sum_empty _])) z'
    obtain ⟨n, c, b₁, b₂⟩ : ∃ n c, T (.grind h π.ctr) = some n ∧ T (.delta h π.ctr) = some c := by
      cases μ
      case one | joint | least =>
        obtain ⟨n, b₁, -⟩ := can_map.1 la
        obtain ⟨c, b₂⟩ := Option.ne_none_iff_exists'.1 (rd trivial _ (Kit.known (can_call.1 b₁)) (.delta h π.ctr) (.tail _ (.head _)))
        exact ⟨n, c, can_call.1 b₁, b₂⟩
      all_goals
        obtain ⟨n, b₁, b₂⟩ := can_bind.1 la
        split at b₂
        · obtain ⟨c, b₂, -⟩ := can_map.1 b₂
          exact ⟨n, c, can_call.1 b₁, can_call.1 b₂⟩
        · cases b₂
    have := la.val (μ.noDraw_last ..) x
    rw [μ.val_last, x _ _ b₁, x _ _ b₂, Option.ite_none_right_eq_some, Option.some.injEq] at this
    exact .inr ⟨h, _, n, c, b₁, b₂, this.1, y, _, _, χ, _, _, fin, a₅, a₆, this.2 ▸ lk⟩
end Replay

/-- The verifier up to the last digest. -/
def upTo (Q : Ops R (Pt R X) Pt.Ans) (s : R.St) (π : Proof Q) : Run X R (Option (Q.Salt × S.First × S.Tags × Q.C.D)) := do
  let σ ← Q.salt s π.sent
  let some (f, q) ← Q.recover σ π | pure none
  (fun h => some (σ, f, q, h)) <$> Q.C.replay s σ f q π.later
theorem verify_eq (Q : Ops R (Pt R X) Pt.Ans) (s π) : Q.verify s π = upTo Q s π >>= fun o => o.elim (pure false) fun y =>
    (fun c => decide (π.later.c ≠ 0 ∧ c = some π.later.c)) <$> Q.C.last y.2.2.2 π.later.ctr := by
  unfold Ops.verify upTo
  rw [LawfulMonad.bind_assoc]; congr 1; funext σ; rw [LawfulMonad.bind_assoc]; congr 1; funext o
  rcases o with _ | ⟨f, q⟩ <;> simp [Chain.accepts]
  rfl
theorem verify_at (Q : Ops R (Pt R X) Pt.Ans) (s π) : μ.verify Q s π = upTo Q s π >>= fun o => o.elim (pure false) fun y =>
    (fun c => decide (μ.takes π.later.c ∧ c = some π.later.c)) <$> Q.C.last y.2.2.2 π.later.ctr := by
  rw [μ.verify_eq]; unfold upTo
  rw [LawfulMonad.bind_assoc]; congr 1; funext σ; rw [LawfulMonad.bind_assoc]; congr 1; funext o
  rcases o with _ | ⟨f, q⟩ <;> simp
theorem upTo_early (pl : Plain Tr) (s π) : (upTo (O) s π).Calls isLast 0 := by
  refine zero_bind ?_ fun σ => zero_bind (recover_only pl (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) π) fun o => ?_
  · exact salt_early ..
  rcases o with _ | ⟨f, q⟩
  · trivial
  exact Prog.Calls.map (zero_bind (.call_zero rfl 0) fun _ => zero_bind (.call_zero rfl 0) fun _ => zero_bind (.call_zero rfl 0) fun _ =>
    zero_bind (μ.rounds_eq .. ▸ rounds_early ..) fun _ => zero_bind (μ.quiet_chi rfl) fun _ => μ.quiet_third rfl)
theorem can_upTo {s π σ f q h} (c : Can T (upTo (O) s π) (some (σ, f, q, h))) :
    Can T ((O).salt s π.sent) σ ∧ Can T ((O).recover σ π) (some (f, q)) ∧ Can T ((C).replay s σ f q π.later) h := by
  obtain ⟨σ', a, c⟩ := can_bind.1 c
  obtain ⟨o, b, c⟩ := can_bind.1 c
  rcases o with _ | ⟨f', q'⟩
  · cases c
  obtain ⟨h', c, e⟩ := can_map.1 c
  cases e; exact ⟨a, b, c⟩
/-- An accepted run: its parts lie in the table, and a lucky challenge shows there. -/
theorem accepted {s π} (c : Can T (μ.verify (O) s π) true) : ∃ σ f q, Can T ((O).salt s π.sent) σ ∧
    Can T ((O).recover σ π) (some (f, q)) ∧ μ.takes π.later.c ∧ ∀ g, Extends g T →
      T (Hd.pt ⟨s, σ, f, π.later.m0⟩) = some ((C).h₁ g s σ f π.later) ∧
      T (.one ((C).h₁ g s σ f π.later)) = some ((C).c₁ g s σ f π.later) ∧
      (μ.Ok R → (μ.single → κ.Ready T) → (C).LuckyOn s μ.takes g σ f q π.later D (κ.P T σ f) → κ.Luck T D) := by
  rw [verify_at] at c
  obtain ⟨o, a, c⟩ := can_bind.1 c
  rcases o with _ | ⟨σ, f, q, h⟩
  · cases c
  obtain ⟨v, c, d⟩ := can_map.1 c
  replace d := of_decide_eq_true d
  obtain ⟨d, rfl⟩ := d
  obtain ⟨a₁, a₂, a₃⟩ := can_upTo a
  exact ⟨σ, f, q, a₁, a₂, d, fun g x => let ⟨_, i, j, k⟩ := can_replay (D := D) x (can_salt a₁) a₃; ⟨i, j, fun a b => k a b c⟩⟩
/-- A run through programmed points meets none, if these end chains of other statements. -/
theorem apart (pl : Plain Tr) (n : κ.Named) (c : ¬ κ.links.Clash T) {T₀ : Tb R X} (gr : Grows T₀ T) {set : (z : Pt R X) → Option z.Ans}
    {s π} (hs : ∀ z, set z ≠ none → ∃ h i s' m, (z = .grind h i ∨ z = .delta h i) ∧ κ.Tip T s' m h ∧ ¬ (s' = s ∧ m = π.later.m1))
    (r : look T₀ ((μ.verify (O) s π).via fun z => (set z).elim (call z) pure) = some true) : look T₀ (μ.verify (O) s π) = some true := by
  rw [verify_at] at r ⊢
  rw [via_bind, via_same (o := isLast) (fun z k => ?_) (upTo_early pl s π), look_bind] at r
  swap
  · rcases e : set z with _ | v
    · rfl
    obtain ⟨h, i, -, -, rfl | rfl, -⟩ := hs z (by simp [e]) <;> cases k
  obtain ⟨o, a, r⟩ := Option.bind_eq_some_iff.1 r
  rw [look_bind, a, Option.bind_some]
  rcases o with _ | ⟨σ, f, q, h⟩
  · exact r
  obtain ⟨a₁, -, a₃⟩ := can_upTo ((Can.of_look a).mono gr)
  obtain ⟨g, x⟩ := exists_extends Pt.law T
  have t := (can_replay (D := (⟨fun _ _ _ _ => False, nofun, nofun⟩ : R.Doom 0)) x (can_salt a₁) a₃).1
  have free : ∀ z, (z = .grind h π.later.ctr ∨ z = .delta h π.later.ctr) → set z = none := fun z hz => by_contra fun k => by
    obtain ⟨h', i, s', m, e, t', ne⟩ := hs z k
    have : h' = h := by rcases hz with rfl | rfl <;> rcases e with e | e <;> cases e <;> rfl
    subst this; exact ne (t'.unique n c t)
  rwa [Option.elim_some, via_same (o := fun z => decide ¬ (z = .grind h π.later.ctr ∨ z = .delta h π.later.ctr))
    (fun z k => by rw [free z (not_not.1 (of_decide_eq_false k))]; rfl)] at r
  exact (μ.quiet_last (by simp) (by simp)).map
end Vrf.Vole.Sound
