import Vrf.Qrom.Witness.NormalFinds
/-! # Pins of the games on values -/
noncomputable section
namespace Vrf.Qrom.Normal.Witness
open Classical Vrf.Core Function Vrf.Math
open Quantum (Tabled Attacker Tree Code)
open Common hiding right map_bind
open scoped ENNReal
section Players
variable {Q α : Type} {R : Q → Type} {T : System Q R}
/-- A request. -/
abbrev req (c : T.Ask) : Prog (Q ⊕ T.Ask) (Two R T.Reply) (T.Reply c) := call (R := Two R T.Reply) (.inr c)
end Players
/-- A claim on each system of values. -/
def Every (P : ∀ {Q : Type} {R : Q → Type} {S : System Q R}, Valued S → Env Q R → Prop) : Prop :=
  ∀ (Q : Type) (R : Q → Type) (S : System Q R) (W : Valued S) E, P W E
/-- No guess, a guess at an entry whose output was asked for, and a guess at an entry that an act opened do not win. -/
def Losers : Prop := Every fun {_ _ S} W E => ∀ any e v, let T := probed W any; let p := T.chance E (guesses W any)
  p (fun _ => pure none) = 0 ∧ p (fun _ => (·.map (e, ·)) <$> req (.output e)) = 0 ∧
  ∀ a, (∀ b, S.opens [(a, b)] e) → p (fun _ => (fun _ => some (e, v)) <$> req (T := T) (.act a)) = 0
/-- The same for guesses in time. -/
def TooLate : Prop := Every fun {_ _ S} W E => ∀ e v, let T := (probed W false).guessing; let p := T.chance E (foretold W)
  p (fun _ => pure ()) = 0 ∧ p (fun _ => do let _ ← req (T := T) (.output e); req (T := T) (.act (.inr (e, v)))) = 0 ∧
  ∀ a, (∀ b, S.opens [(a, b)] e) → p (fun _ => do let _ ← req (T := T) (.act (.inl a)); req (T := T) (.act (.inr (e, v)))) = 0
/-- A check at a closed entry says no unless it is wide and wide checks work. Else it tests the value. A gap test reads the output. -/
def Checks : Prop := Every fun W _ => ∀ (any wide : Bool) k s l e v, let p := (probed W any).peek k (.inr (wide, e, v)) (s, l)
  (¬ System.Opened l e → ¬ (any ∧ wide) → Leaves (· = false) p) ∧
  (System.Opened l e ∨ any ∧ wide → p = (fun y => decide (y = some v)) <$> W.val k e s) ∧
  (probed W any).peek k (.inl (.inr e)) (s, l) = Option.isSome <$> (probed W any).output k e (s, l)
/-- On the small scheme a blind guess wins with chance 1/|V|, also after a refused corruption, in time also if a proof follows, and
never after a proof or a corruption. -/
def Blind : Prop := Sized fun X V _ _ _ c => ∀ any x v, let W := values X V 1 c; let T := probed W any; let p := T.chance .closed (guesses W any)
  let T' := (probed W false).guessing; let ε : ℝ := 1 / Fintype.card V
  p (fun _ => pure (some ((0, x), v))) = ε ∧ p (fun _ => (·.1.map ((0, x), ·)) <$> req (T := T) (.act (.prove 0 x ()))) = 0 ∧
  p (fun _ => (fun _ => some ((0, x), v)) <$> req (T := T) (.act (.corrupt 0))) = (if c then 0 else ε) ∧
  T'.chance .closed (foretold W) (fun _ => do
    let _ ← req (T := T') (.act (.inr ((0, x), v))); (fun _ => ()) <$> req (T := T') (.act (.inl (.prove 0 x ())))) = ε
/-- One wide check finds a bit if wide checks work, and is of no use else. A narrow check confirms a value that a proof showed. -/
def Wide : Prop := ∀ any, let W := values Unit Bool 1 false; let T := probed W any
  T.chance .closed (guesses W any) (fun _ => (fun b => some ((0, ()), b)) <$> req (T := T) (.peek (.inr (true, (0, ()), true)))) =
    (if any then 1 else 1 / 2) ∧
  T.chance .closed (fun a _ => pure a) (fun _ => do
    let r ← req (T := T) (.act (.prove 0 () ())); (· = true) <$> req (T := T) (.peek (.inr (false, (0, ()), r.1.getD true)))) = 1
def PinsClaim : Prop := Losers ∧ TooLate ∧ Checks ∧ Blind ∧ Wide

section
variable {Q α β γ : Type} {R : Q → Type} {P : γ → Prop}
theorem lv_assoc {p : Prog Q R α} {f : α → Prog Q R β} {g : β → Prog Q R γ} (h : Leaves P (p.bind fun a => (f a).bind g)) :
    Leaves P ((p.bind f).bind g) := by rwa [Law.bind_assoc]
theorem lv_all {p : Prog Q R α} {f : α → Prog Q R γ} (h : ∀ a, Leaves P (f a)) : Leaves P (p.bind f) :=
  Hop.leaves_bind (Hop.leaves_true _) fun a _ => h a
theorem zero_game {T : System Q R} {E win} {A : T.Player α}
    (h : ∀ y : T.Pub × T.σ, Leaves Not ((A y.1).serve T.host (y.1, y.2, []) >>= fun r => win r.1 r.2)) : T.chance E win A = 0 :=
  zero_of _ (lv_assoc (lv_all h))
variable {T : System Q R} {s : T.State} {g : α × T.State → Prog Q R γ}
theorem lv_out {e k} (h : ∀ r, Leaves P ((k r).serve T.host (s.1, s.2.1, ⟨.output e, r⟩ :: s.2.2) >>= g)) :
    Leaves P ((Prog.ask (.inr (.output e)) k).serve T.host s >>= g) := lv_assoc (lv_assoc (lv_all h))
theorem lv_act {a k} (h : ∀ r t, Leaves P ((k r).serve T.host (s.1, t, ⟨.act a, r⟩ :: s.2.2) >>= g)) :
    Leaves P ((Prog.ask (.inr (.act a)) k).serve T.host s >>= g) := lv_assoc (lv_assoc (lv_all fun r => h r.1 r.2))
end
theorem losers : Losers := fun Q R S W E any e v => by
  refine ⟨zero_game fun _ => id, zero_game fun y => lv_out ?_,
    fun a h => zero_game fun y => lv_act fun r t => Hop.leaves_map (W.val _ e _) fun _ f => f.1.1 ⟨_, List.suffix_rfl, h _⟩⟩
  rintro (_ | u)
  exacts [id, Hop.leaves_map (W.val _ e _) fun _ f => f.1.2 _ List.mem_cons_self]
theorem tooLate : TooLate := fun Q R S W E e v => by
  refine ⟨zero_game fun _ => by rintro (⟨⟨⟩⟩ | ⟨⟨⟩⟩), zero_game fun y => lv_out fun r => lv_act fun _ t => lv_assoc (p := W.val _ e _) (lv_all fun _ f => ?_),
    fun a h => zero_game fun y => lv_act fun r _ => lv_act fun _ t => lv_assoc (p := W.val _ e _) (lv_all fun _ f => ?_)⟩
  · exact (f.resolve_right (by simp)).1.2 _ List.mem_cons_self
  · exact (f.resolve_right (by simp)).1.1 ⟨_, List.suffix_rfl, h _⟩
theorem checks : Checks := fun Q R S W E any wide k s l e v =>
  ⟨fun a b => Hop.leaves_map _ fun _ => decide_eq_false fun h => h.2.elim b a,
    fun h => congrArg (· <$> _) (funext fun y => by simpa using fun _ => h.symm.imp_left fun u => by simpa using u), rfl⟩
theorem chance_pure {S : System Empty Nothing} {α : Type} {win : S.Goal α} {A : S.Player α} {P : S.Pub × S.σ → Prop}
    (h : ∀ y, ((A y.1).serve S.host (y.1, y.2, []) >>= fun r => win r.1 r.2) = pure (P y)) :
    S.chance .closed win A = (mean (fixed (fun _ => ()) S.start) fun y => ind (P y)).toReal := by
  rw [System.chance, Env.Pr, Env.closed, Env.law_fixed, ← mean_ind_true]
  refine congrArg _ ((congrArg (fun p => mean (fixed _ p) ind) (Law.map_bind ..)).trans ?_)
  refine (congrArg (mean · ind) (fixed_seq ..)).trans ((mean_bind ..).trans (congrArg _ (funext fun y => ?_)))
  exact (congrArg (fun p => mean (fixed _ p) ind) (h y)).trans (mean_pure ..)
theorem blind : Blind := fun X V _ _ _ c any x v => by
  have one {any} {P : _ → Prop} (h : ∀ y : _ × (users X V 1 c).σ, P (y.1, y.2, []) ↔ (y.2 0).1 x = v) :
      (mean (fixed (fun _ => ()) (probed (values X V 1 c) any).start) fun y => ind (P y)).toReal = 1 / Fintype.card V :=
    (congrArg _ (mean_probed x any 0 _ fun y => ind_congr (h y))).trans (real_one v)
  refine ⟨(chance_pure fun _ => rfl).trans (one fun y => ⟨fun h => Option.some.inj h.2, fun h => ⟨fresh_nil _, congrArg _ h⟩⟩),
    zero_game fun y f => f.1.1 ⟨_, List.suffix_rfl, .inr ⟨x, (), List.mem_cons_self, .inl rfl⟩⟩, ?_,
    (chance_pure fun _ => rfl).trans (one (any := false) fun y => ?_)⟩
  · cases c
    · refine (chance_pure fun _ => rfl).trans (one fun y => ⟨fun h => Option.some.inj h.2, fun h => ⟨⟨?_, by simp⟩, congrArg _ h⟩⟩)
      rintro ⟨l, s, o⟩
      rcases List.suffix_cons_iff.1 s with rfl | s
      · simp [List.suffix_cons_iff] at o
      · exact shut _ ⟨l, s, o⟩
    · exact zero_game fun y f => f.1.1 ⟨_, List.suffix_rfl, .inl ⟨[], List.suffix_rfl, trivial⟩⟩
  · have : System.Fresh (S := (probed (values X V 1 c) false).guessing) [] (0, x) := ⟨closedAt _ (fun _ => by simp) _, fun _ h => nomatch h⟩
    simp [this]
theorem mean_start {X V : Type} [Fintype X] [Fintype V] [Nonempty V] {n c} (any) {G a} (h : ∀ g, G (fun _ => (), keys X V n c g, []) = a) :
    mean (fixed (fun _ => ()) (probed (values X V n c) any).start) G = a :=
  (congrArg (mean · G) (fixed_map ..)).trans ((mean_map ..).trans
    ((congrArg (mean · fun y => G (y.1, y.2, [])) (start_keys X V n c)).trans ((mean_map ..).trans (mean_all h))))
theorem wide : Wide := fun any => by
  refine ⟨?_, (chance_pure fun _ => rfl).trans ((congrArg _ (mean_start any fun g => ind_pos ?_)).trans ENNReal.toReal_one)⟩
  · refine (chance_pure fun _ => rfl).trans ((congrArg _ (mean_probed () any 0 (fun u => ind (any ∨ u = false)) fun y => ind_congr ?_)).trans ?_)
    · have := shut (X := Unit) (V := Bool) (n := 1) (c := false) (0, ())
      cases any <;> cases e : (y.2 0).1 () <;> simp [values, scheme.valued, e, this] <;> exact fresh_nil _
    · cases any
      · simpa using real_one false
      · simp
  · exact @decide_eq_true _ (_) ⟨by simp [keys], .inr ⟨_, List.suffix_rfl, .inr ⟨(), (), List.mem_cons_self, .inl rfl⟩⟩⟩
theorem pinsClaim : PinsClaim := ⟨losers, tooLate, checks, blind, wide⟩
end Vrf.Qrom.Normal.Witness
