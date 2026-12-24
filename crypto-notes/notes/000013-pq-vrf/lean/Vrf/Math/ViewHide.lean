import Vrf.Math.View
import Vrf.Qrom.Hide
import Vrf.Qrom.Counted
import Quantum.Main
import Quantum.Lift.Main
import Common.Ladder.Proof.Law
/-! # The hiding lemma for hosts that are plain functions of a draw -/
noncomputable section
namespace Vrf.View
open Classical Common Common.Ahead Quantum Vrf.Qrom
open scoped ENNReal
variable {Ω I Q α β σ T : Type} {R : Q → Type} [Fintype Ω] [Nonempty Ω]

/-- The rule on a player: some attacker with these counts has its law between a first and a last message. -/
def Plays (o : Q → Bool) (q d c : ℕ) (A : I → Prog Q R α) : Prop := Counted (Frame.mark o) (Frame.mark o) 1 q d c (framed A)
theorem Plays.quantum {o : Q → Bool} {q d c : ℕ} (A : Attacker I Q R α) (h : A.Caps o 1 q d c) :
    Plays o q d c A.shadow := by
  obtain ⟨⟨-, -, -, -, fr, -⟩, -⟩ := Quantum.allClaims
  obtain ⟨a, b⟩ := fr _ _ _ _ A o 1 q d c
  rw [Plays, ← a]
  exact (counting.1 _ _ _ _ A.framed _ 1 q d c (b h)).1 () _ _ (fun _ h => h) fun _ h => h
theorem Plays.classical {o : Q → Bool} {c : ℕ} (A : I → Prog Q R α) (h : ∀ i, Law.Calls o (A i) c) :
    Plays o 0 0 c A :=
  have cl := counting.2.1
  ((cl _ _ _ _ _ _).2 0 0 0 c ((cl _ _ _ _ _ _).1 c (relayed.2 _ _ _ _ A o c h))).1 1 0 0 c zero_le_one le_rfl le_rfl le_rfl

theorem Plays.same {o : Q → Bool} {q d c : ℕ} {A A' : I → Prog Q R α} (h : Plays o q d c A') (e : ∀ i, Same (A i) (A' i)) :
    Plays o q d c A := by
  refine ((counting.2.1 _ _ _ _ _ _).2 _ _ _ _ h).2.1 _ fun σ g t => congrArg _ (funext fun r => ?_)
  rw [lawWith_bind, lawWith_bind, lawWith_serve, lawWith_serve, e]

/-- The chance of out, when A gets pub ω and meets the host h ω. -/
def chance (h : Ω → (x : Q) → σ → R x × σ) (pub : Ω → I) (s : σ) (A : I → Prog Q R α) (out : α → σ → Ω → Prop) : ℝ≥0∞ :=
  mean (unif Ω) fun ω => val (h ω) (fun a t => ind (out a t ω)) (A (pub ω)) s
theorem chance_le_one (h : Ω → (x : Q) → σ → R x × σ) (pub : Ω → I) (s : σ) (A : I → Prog Q R α) (out) :
    chance h pub s A out ≤ 1 := mean_le_one _ fun _ => val_le_one _ (fun _ _ => ind_le_one _) ..
theorem chance_ne_top (h : Ω → (x : Q) → σ → R x × σ) (pub : Ω → I) (s : σ) (A : I → Prog Q R α) (out) :
    chance h pub s A out ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (chance_le_one ..)

omit [Fintype Ω] [Nonempty Ω] in
/-- The host between the two messages of the frame. It keeps the last word. -/
def wrap (h : (x : Q) → σ → R x × σ) (i : I) : (x : Frame Q α) → σ × Option α → Frame.Reply R I x × σ × Option α
  | .start, u => (i, u)
  | .call x, u => ((h x u.1).1, (h x u.1).2, u.2)
  | .finish a, u => (false, u.1, some a)
omit [Fintype Ω] [Nonempty Ω] in
theorem val_wrap (h : (x : Q) → σ → R x × σ) (i : I) (y : α → σ → Prop) (A : I → Prog Q R α) (s : σ) :
    val (wrap h i) (fun _ u => ind (∃ a ∈ u.2, y a u.1)) (framed A) (s, none) = val h (fun a t => ind (y a t)) (A i) s := by
  rw [framed, val_ask]
  show val _ _ (Prog.bind ((A i).serve _ ()) _) (s, none) = _
  generalize A i = p
  induction p generalizing s with
  | ret a => show val _ _ (.ask _ _) _ = ind _; rw [val_ask]; show ind _ = _; simp [wrap]
  | draw p k ih => exact mean_congr _ fun b _ => ih b s
  | ask x k ih => rw [val_ask, ← ih]; exact val_ask ..
theorem pr_closed (p : Prog Empty (fun _ => Unit) Prop) : Env.closed.Pr p = (mean (fixed (fun _ => ()) p) ind).toReal := by
  rw [Env.Pr, Env.closed, Ladder.law_fixed, mean_ind_true]

theorem hide {o : Q → Bool} {q d c : ℕ} {A : I → Prog Q R α} (hA : Plays o q d c A)
    (h : Bool → Ω → (x : Q) → σ → R x × σ) (pub : Ω → I) (s₀ : σ) (hit : Ω → σ → Q → Prop)
    (keep : ∀ b ω x s, o x → (h b ω x s).2 = s) (same : ∀ ω x s, ¬ (o x ∧ hit ω s x) → h true ω x s = h false ω x s)
    {view : σ → Ω → T} {Inv : σ → Ω → Prop} (V : Views (h false) view Inv) (i₀ : ∀ ω, Inv s₀ ω)
    (hp : ∀ s ω ω', view s ω' = view s ω → pub ω' = pub ω) {μ : ℝ} (hμ : 0 ≤ μ)
    (rare : ∀ s ω₀ x, Inv s ω₀ → o x → Seldom (view s · = view s ω₀) (hit · s x) (.ofReal μ)) (out : α → σ → Ω → Prop) :
    Textbook.Close (chance (h true) pub s₀ A out).toReal (chance (h false) pub s₀ A out).toReal (2 * √(d * q * μ)) (c * μ) := by
  let w (b) (x : Frame Q α) (u : Ω × σ × Option α) : Frame.Reply R I x × Ω × σ × Option α :=
    ((wrap (h b u.1) (pub u.1) x u.2).1, u.1, (wrap (h b u.1) (pub u.1) x u.2).2)
  let t (u : Ω × σ × Option α) (x : Frame Q α) : Prop := ∃ y, x = .call y ∧ o y ∧ hit u.1 u.2.1 y
  let G : Games (Frame.Reply (α := α) R I) fun _ : Empty => Unit :=
    ⟨_, (·, s₀, none) <$> sample (unif Ω), fun b x u => pure (w b x u), fun u x => pure (t u x)⟩
  let w' (x : Frame Q α) (u : (Ω × σ × Option α) × Prop) : Frame.Reply R I x × (Ω × σ × Option α) × Prop :=
    ((w false x u.1).1, (w false x u.1).2, u.2 ∨ (¬ Frame.mark o x ∧ t u.1 x))
  have watch (x u) : fixed (fun _ => ()) (G.watch (Frame.mark o) x u) = .pure (w' x u) := by
    unfold Games.watch
    by_cases e : Frame.mark o x <;> simp only [e, w', if_true, Bool.false_eq_true, if_false] <;>
      simp [G, fixed, bind, pure, Prog.bind]
  have quiet (x : Frame Q α) (u) : ¬ (¬ Frame.mark o x ∧ t u x) := by rintro ⟨a, y, rfl, b, -⟩; exact a b
  have ch (b) : G.chance Env.closed b (framed A) (fun _ u => pure (∃ a ∈ u.2.2, out a u.2.1 u.1)) =
      (chance (h b) pub s₀ A out).toReal := by
    rw [Games.chance, pr_closed]
    refine congrArg _ ((Common.mean_bind ..).trans (mean_congr _ fun ω _ => ?_))
    refine (fixed_serve _ (g := w b) (fun _ _ => rfl) ..).trans (Eq.trans ?_ (val_wrap (h b ω) (pub ω) (out · · ω) A s₀))
    exact val_eq (fun u v => u = (ω, v)) (fun _ _ _ e => e ▸ mean_pure ..) (fun _ _ _ e => e ▸ ⟨rfl, rfl⟩) _ _ _ rfl
  have ev : G.event Env.closed (Frame.mark o) (framed A) = 0 := by
    rw [Games.event, pr_closed, ENNReal.toReal_eq_zero_iff]
    refine .inl (le_antisymm ((Common.mean_bind ..).trans_le (mean_le _ fun ω _ => ?_)) zero_le)
    refine (fixed_serve _ watch ..).trans_le (le_of_le_of_eq ?_ (val_const w' 0 (framed A) ((ω, s₀, none), False)))
    exact val_le (fun u v => u = v ∧ ¬ u.2) (fun _ _ _ e => (mean_pure ..).trans_le (ind_neg e.2).le)
      (fun x u _ e => e.1 ▸ ⟨rfl, rfl, fun k => k.elim e.2 (quiet x _)⟩) _ _ _ ⟨rfl, id⟩
  have V' : Views (fun ω => wrap (α := α) (h false ω) (pub ω)) (fun u => view u.1) fun u => Inv u.1 := by
    refine ⟨fun ω x u i => ?_, fun u => V.same u.1, fun ω ω' x u i e => ?_⟩
    · cases x; exacts [i, V.keeps _ _ _ i, i]
    · cases x with
      | start => exact ⟨by simp only [wrap, hp _ _ _ e], e⟩
      | call x => obtain ⟨a, b⟩ := V.step _ _ _ _ i e; exact ⟨by simp only [wrap, a], b⟩
      | finish a => exact ⟨rfl, e⟩
  have key := (hides.1 _ _ _ _ _ G Env.closed (framed A) (fun _ u => pure (∃ a ∈ u.2.2, out a u.2.1 u.1)) _ _ 1 q d c μ hμ
    ((Lift.lift.1.1 _ _ _).1 _) ⟨fun b x u m => ?_, fun _ _ => trivial, fun g x u m => ?_⟩ (fun P => ?_) hA).1
  · rw [ch, ch, ev, add_zero, Nat.cast_one, one_mul, mul_comm (q : ℝ)] at key; exact key
  · rcases x with _ | x | a
    · cases m
    · exact ⟨pure (h b u.1 x u.2.1).1, trivial, by simp only [G, w, wrap, keep b _ _ _ m]; rfl⟩
    · cases m
  · have n : ¬ t u x := fun k => m.elim (fun m => m.2 m.1) fun m => by
      have := congrArg (· False) (show PMF.pure (t u x) = PMF.pure False from m); simp [k] at this
    rcases x with _ | x | a
    · rfl
    · simp only [G, w, wrap, same _ _ _ fun k => n ⟨x, rfl, k⟩]
    · rfl
  · rw [pr_closed]
    refine ENNReal.toReal_le_of_le_ofReal hμ ((Common.mean_bind ..).trans_le (le_trans (mean_mono _ fun ω _ => ?_)
      (V'.run (E := fun x u ω => t (ω, u) x) (fun _ => ()) (s₀, none) i₀ (fun _ _ _ => rfl) (fun x u ω₀ i => ?_) fun _ => P)))
    · refine (fixed_serve _ watch ..).trans_le (val_le (fun u v => u.1 = (ω, v)) (fun _ _ _ e => ?_) ?_ _ _ _ rfl)
      · exact (mean_pure ..).trans_le (ind_mono fun k => e ▸ k.2.2.2)
      · rintro x ⟨_, f⟩ v rfl; exact ⟨rfl, rfl⟩
    · by_cases e : ∃ y, x = .call y ∧ o y
      · obtain ⟨y, rfl, e⟩ := e
        exact (rare u.1 ω₀ y i e).mono (fun ω _ ⟨_, a, _, b⟩ => by cases a; exact b) le_rfl
      · exact .never fun ω _ ⟨y, a, b, _⟩ => e ⟨y, a, b⟩
end Vrf.View
