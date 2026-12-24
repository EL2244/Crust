import Quantum.Lift.Statement.Played
import Vrf.Core.Statement
/-! # The notions and reductions that the laws name

Each reduction is a `Code`: it runs the attacker once and answers its calls. -/
noncomputable section
namespace Vrf.Core
open Classical Common Quantum MeasureTheory
variable {Q G I J Y α β : Type} {R : Q → Type} {RG : G → Type}

/-! ## Environments -/
/-- The environment that answers each call by the routine `h` on the oracles of `E`. -/
def read (E : Env G RG) (h : (x : Q) → Prog G RG (R x)) : Env Q R := ⟨E.σ, E.start, fun x s => lawWith E.answer (h x) s⟩
/-- The environment acts as one draw and random oracles, read by routines with no draw. -/
def Whole (E : Env Q R) : Prop := ∃ (Ω Z : Type) (V : Z → Type) (ω : PMF Ω) (ν : (z : Z) → PMF (V z))
  (h : Ω → (x : Q) → Prog Z V (R x)), (∀ w x, NoDraw (h w x)) ∧
  ∀ (α : Type) (p : Prog Q R α), E.law p = ω.bind fun w => (Env.random ν).law (p.via (h w))
/-- Two programs with one law of result and state in `E`, from each state. -/
def Agree (E : Env Q R) (p p' : Prog Q R α) : Prop := ∀ s, lawWith E.answer p s = lawWith E.answer p' s

/-! ## Games and reductions around quantum attackers -/
/-- The counts and Born's rule of `PlayedBy`, for code that answers a marked call from `k` values of the oracles. -/
def Played (c : Code I R α Unit RG Prop) (o : Q → Bool) (k : ℕ) : Prop :=
  ∀ (A : Attacker I Q R α) j q d h, A.Caps o j q d h → let B := A.inside c
    B.Meets (fun _ => false) (Law.Plain (fun _ => true) · (j * k)) q d 0 ∧
    ∀ (E : Env G RG) (M : Mixture E fun _ => true), E.law (c.run A.shadow ()) True = ∫⁻ ω, ∑' s, (M.part ω).start s *
      (B.tree ()).form (M.part ω).answer (value (M.part ω).answer) (fun r => if r.1 then 1 else 0) A.start s ∂M.μ
/-- A layer as code on the oracles below and its own. -/
abbrev codeOf (L : Layer I R α J RG β) : Code I R α J (Two RG L.V) β := ⟨L.σ, L.first, L.host, L.last⟩
/-- An ideal game is its code beside random oracles, and that code is played by Born's rule. -/
def PlayedAside (L : Layer I R α Unit RG Prop) (o : Q → Bool) (k : ℕ) : Prop := Played (codeOf L) o k ∧
  ∀ (E : Env G RG) A, E.law (L.run A ()) = (beside E (.random L.ν)).law ((codeOf L).run A ())
/-- Code that passes each call on, and maps the result by `f`. -/
def thenDo (f : α → Prog Q R β) : Code I R α I R β := ⟨Unit, fun i => pure (i, ()), fun x s => (·, s) <$> call x, fun a _ => f a⟩
/-- A game with no honest party is such code. -/
def Judged (game : Env Q R → (Unit → Prog Q R α) → ℝ) : Prop :=
  ∃ f, PlayedBy ((thenDo f).run · ()) (fun _ => true) (thenDo f) ∧ ∀ E A, game E A = E.Pr ((thenDo f).run A ())
/-- The circuit `A.inside c` runs the reduction. It keeps slots, layers and routines of one call,
and adds `n` classical calls of oracles. -/
def Lifted (c : Code I R α J RG β) (o : Q → Bool) (a : G → Bool) (n : ℕ) (A : Attacker I Q R α) : Prop :=
  ∀ q d h, A.Caps o 1 q d h →
    (A.inside c).Within a (Law.Plain a · 1) q d (n + h) ∧ ∀ j, Same (c.run A.shadow j) ((A.inside c).shadow j)
/-- A call `x` costs at most the call `f x`, for each class of calls inside `on`, and the reduction adds at most `n` calls. -/
def Relays (c : Code I R α J RG β) (f : Q → G) (n : ℕ) (on : G → Bool := fun _ => true) : Prop :=
  ∀ (m : G → Bool) p N, (∀ y, m y → on y) → (∀ i, Law.Calls (m ∘ f) (p i) N) → ∀ j, Law.Calls m (c.run p j) (N + n)

/-- **An attacker on further random oracles,** which the layer holds as its own. -/
def privately {Z C : Type} {V : Z → Type} {RC : C → Type} (ν : (z : Z) → PMF (V z)) : Layer I (Two (Two R V) RC) α I (Two R RC) α :=
  ⟨Unit, Z, V, ν, fun i => pure (i, ()), fun
    | .inl (.inl x), s => (·, s) <$> call (R := Two (Two R RC) V) (.inl (.inl x))
    | .inl (.inr z), s => (·, s) <$> call (R := Two (Two R RC) V) (.inr z)
    | .inr c, s => (·, s) <$> call (R := Two (Two R RC) V) (.inl (.inr c)), fun a _ => pure a⟩

/-! ## Secrecy -/
namespace System
variable (S : System Q R)
@[reducible] def recode (start : Prog Q R (S.Pub × S.σ)) (output : S.Pub → S.Entry → S.σ → Prog Q R (Option S.Out))
    (act : S.Pub → (a : S.Act) → S.σ → Prog Q R (S.Ans a × S.σ)) (peek : S.Pub → (p : S.Peek) → S.σ → Prog Q R (S.Seen p)) :
    System Q R := { S with start, output, act, peek }
/-- The system beside further oracles, which it does not call. -/
@[reducible] def wider (RG : G → Type) : System (Q ⊕ G) (Two R RG) := { S with
  start := left S.start, output := fun k e s => left (S.output k e s), act := fun k a s => left (S.act k a s),
  peek := fun k p s => left (S.peek k p s) }
/-- The log after a request and its answer. -/
def note : (c : S.Ask) → S.Reply c → S.Log → S.Log | .peek _, _, l => l | c, r, l => ⟨c, r⟩ :: l
/-- **A tester as a player:** it answers a challenge from the output, as the world `real` does, and keeps the log itself. -/
def answers (μ : S.Entry → PMF S.Out) (real : Bool) : Code S.Pub S.Tests Prop S.Pub (Two R S.Reply) Prop :=
  ⟨S.Log × S.Drawn, fun k => pure (k, [], ∅, fun _ => none), fun
    | .inl x, s => (·, s) <$> call (R := Two R S.Reply) (.inl x)
    | .inr (.inl c), s => (fun r => (r, S.note c r s.1, s.2)) <$> call (R := Two R S.Reply) (.inr c)
    | .inr (.inr e), s => do
      let y ← call (R := Two R S.Reply) (.inr (.output e))
      if real ∨ y = none then pure (y, s.1, insert e s.2.1, s.2.2) else
        (fun u => (some u, s.1, insert e s.2.1, Function.update s.2.2 e (some u))) <$> (s.2.2 e).elim (sample (μ e)) pure,
   fun a s => pure (a ∧ ∀ e ∈ s.2.1, Fresh s.1 e)⟩
/-- **A predictor as a tester:** it challenges the fresh ones of the first `n` guesses, asks for the outputs of the others,
and says yes if a fresh one is right. -/
def checks (n : ℕ) : Code S.Pub (Two R S.Reply) (List (S.Entry × S.Out)) S.Pub S.Tests Prop :=
  ⟨S.Log, fun k => pure (k, []), fun
    | .inl x, l => (·, l) <$> call (R := S.Tests) (.inl x)
    | .inr c, l => (fun r => (r, S.note c r l)) <$> call (R := S.Tests) (.inr (.inl c)),
   fun g l => anyOf (g.take n) fun g => if Fresh l g.1 then (· = some g.2) <$> call (R := S.Tests) (.inr (.inr g.1))
     else (fun _ => False) <$> call (R := S.Tests) (.inr (.inl (.output g.1)))⟩
/-- A request in the system with guesses. -/
def plainAsk : S.Ask → S.guessing.Ask | .output e => .output e | .act a => .act (.inl a) | .peek p => .peek p
/-- **A predictor that hands in its first `n` guesses as acts.** -/
def hands (n : ℕ) : Code S.Pub (Two R S.Reply) (List (S.Entry × S.Out)) S.Pub (Two R S.guessing.Reply) Unit :=
  ⟨Unit, fun k => pure (k, ()), fun
    | .inl x, s => (·, s) <$> call (R := Two R S.guessing.Reply) (.inl x)
    | .inr (.output e), s => (·, s) <$> call (R := Two R S.guessing.Reply) (.inr (.output e))
    | .inr (.act a), s => (·, s) <$> call (R := Two R S.guessing.Reply) (.inr (.act (.inl a)))
    | .inr (.peek p), s => (·, s) <$> call (R := Two R S.guessing.Reply) (.inr (.peek p)),
   fun g _ => (g.take n).foldl (fun w g => do call (R := Two R S.guessing.Reply) (.inr (.act (.inr g))); w) (pure ())⟩
end System

/-! ## Uniqueness and grades -/
/-- The menu of the true output alone. -/
def Truth.menu {S : Verifier Q R} (T : S.Truth) : S.Menu S.Out :=
  ⟨fun k x => Option.toFinset <$> T.at' k x, fun k x => Hop.noDraw_bind (T.plain k x) fun _ => trivial⟩
namespace Verifier
variable (S : Verifier Q R)
@[reducible] def recode (verify : S.PK → S.In → S.Proof → Prog Q R (Option S.Out)) : Verifier Q R := { S with verify }
/-- A fork as a list of its two claims. -/
def pair : Code Unit R (S.Claim × S.Proof) Unit R (List S.Claim) := thenDo fun c => pure [c.1, (c.1.1, c.1.2.1, c.2)]
/-- The member of a set of one. -/
def only (m : Finset Y) : Option Y := if h : ∃ y, m = {y} then some h.choose else none
/-- The value on a menu of one. -/
def Menu.truth {S : Verifier Q R} (M : S.Menu S.Out) : S.Truth :=
  ⟨fun k x => only <$> M.at' k x, fun k x => Hop.noDraw_bind (M.plain k x) fun _ => trivial⟩
end Verifier
namespace Scheme
variable (S : Scheme Q R)
@[reducible] def recode (keygen : Prog Q R (S.PK × S.SK)) (eval : S.PK → S.SK → S.In → Prog Q R (Option S.Out))
    (prove : S.PK → S.SK → S.In → S.Aux → Prog Q R ((Option S.Proof × S.Leak) × S.SK))
    (verify : S.PK → S.In → S.Proof → Prog Q R (Option S.Out)) : Scheme Q R := { S with keygen, eval, prove, verify }
/-- The scheme that refuses lists of several candidates, and outputs the one candidate. -/
@[reducible] def refusing (list : S.Out → Finset Y) : Scheme Q R := { S with
  Out := Y, eval := fun pk k x => (Verifier.only <| S.seen list ·) <$> S.eval pk k x,
  verify := fun k x p => (Verifier.only <| S.seen list ·) <$> S.verify k x p }

/-! ## One user and many -/
variable {S} (U : S.Users)
/-- Some request for a proof got none. -/
def refused : (S.system U).Goal α := fun _ s => pure (∃ i x a z, ⟨.act (.prove i x a), (none, z)⟩ ∈ s.2.2)
abbrev alone : S.Users := { U with n := 1 }
/-- The request as one to the only user. -/
def toAlone : (S.system U).Ask → (S.system (alone U)).Ask
  | .output e => .output (0, e.2) | .act (.prove _ x a) => .act (.prove 0 x a) | .act (.corrupt _) => .act (.corrupt 0)
  | .peek p => p.elim
variable (j : Fin U.n)
/-- The given key at place `j`, and keys of the reduction's own at the other places. -/
def seat (pk : Fin 1 → S.PK) : Prog Q R ((Fin U.n → S.PK) × (S.system U).State) :=
  (fun y => (Function.update y.1 j (pk 0), Function.update y.1 j (pk 0), y.2, [])) <$> (S.system U).start
/-- Requests to user `j` go to the only user, and the reduction plays the others. -/
def stands : (c : Q ⊕ (S.system U).Ask) → (S.system U).State →
    Prog (Q ⊕ (S.system (alone U)).Ask) (Two R (S.system (alone U)).Reply) (Two R (S.system U).Reply c × (S.system U).State) :=
  let pass (c) (c') (f : (S.system (alone U)).Reply c' → (S.system U).Reply c) (i) (s : (S.system U).State) :=
    if i = j then (fun r => (f r, s.1, s.2.1, ⟨c, f r⟩ :: s.2.2)) <$> call (R := Two R (S.system (alone U)).Reply) (.inr c')
    else left ((S.system U).host (.inr c) s)
  fun | .inr (.output e), s => pass (.output e) (.output (0, e.2)) id e.1 s
      | .inr (.act (.prove i x a)), s => pass (.act (.prove i x a)) (.act (.prove 0 x a)) id i s
      | .inr (.act (.corrupt i)), s => pass (.act (.corrupt i)) (.act (.corrupt 0)) id i s
      | c, s => left ((S.system U).host c s)
/-- **A player against many users as one against user `j`,** with its last word read by `f`. -/
def embeds (f : α → β) :
    Code (Fin U.n → S.PK) (Two R (S.system U).Reply) α (Fin 1 → S.PK) (Two R (S.system (alone U)).Reply) β :=
  ⟨_, fun pk => left (seat U j pk), stands U j, fun a _ => pure (f a)⟩
/-- Those of the first `m` guesses that name user `j`. -/
def guessesOf (m : ℕ) (l : List ((Fin U.n × S.In) × S.Out)) : List ((Fin 1 × S.In) × S.Out) :=
  (l.take m).filterMap fun g => if g.1.1 = j then some ((0, g.1.2), g.2) else none
/-- **The same for a tester.** Challenges to user `j` go on, those to earlier users get drawn outputs and those to later users true ones. -/
def hybrid (μ : Fin U.n × S.In → PMF S.Out) :
    Code (Fin U.n → S.PK) (S.system U).Tests Prop (Fin 1 → S.PK) (S.system (alone U)).Tests Prop :=
  ⟨(S.system U).State × (S.system U).Drawn, fun pk => (fun y => (y.1, y.2, ∅, fun _ => none)) <$> left (seat U j pk), fun
    | .inl x, s => (·, s) <$> call (R := (S.system (alone U)).Tests) (.inl x)
    | .inr (.inl c), s => (fun r => (r.1, r.2, s.2)) <$> (stands U j (.inr c) s.1).via fun
      | .inl x => call (R := (S.system (alone U)).Tests) (.inl x)
      | .inr c => call (R := (S.system (alone U)).Tests) (.inr (.inl c))
    | .inr (.inr e), s => if e.1 = j then
        (fun y => (y, s.1, insert e s.2.1, s.2.2)) <$> call (R := (S.system (alone U)).Tests) (.inr (.inr (0, e.2)))
      else left ((S.system U).tested μ (j < e.1) (.inr (.inr e)) s),
   fun a s => pure (a ∧ ∀ e ∈ s.2.1, System.Fresh s.1.2.2 e)⟩
/-- **A tester that says no once it has asked for a secret key.** -/
def quits : Code (Fin U.n → S.PK) (S.system U).Tests Prop (Fin U.n → S.PK) (S.system U).Tests Prop :=
  ⟨Prop, fun pk => pure (pk, False), fun c s => (·, s ∨ ∃ i, c = .inr (.inl (.act (.corrupt i)))) <$> call c,
    fun a s => pure (a ∧ ¬ s)⟩
/-- Key generation makes at most `k` oracle calls, and an evaluation or a proof at most `w`. -/
def Costs (S : Scheme Q R) (k w : ℕ) : Prop := Law.Calls (fun _ => true) S.keygen k ∧
  ∀ pk sk x, Law.Calls (fun _ => true) (S.eval pk sk x) w ∧ ∀ a, Law.Calls (fun _ => true) (S.prove pk sk x a) w
end Scheme
@[reducible] def Tag.recode (T : Tag Q R) (keygen : Prog Q R (T.PK × T.SK)) (eval : T.PK → T.SK → T.In → Prog Q R (Option T.Out))
    (request : T.PK → Prog Q R (T.Req × T.Wait)) (reply : T.SK → T.Req → Prog Q R ((Option (T.Rep × T.Link) × T.Leak) × T.SK))
    (check : T.Wait → T.Rep → Prog Q R (Option T.VK × T.Told))
    (prove : T.SK → T.Link → T.In → T.Aux → Prog Q R ((Option T.Proof × T.Leak) × T.SK × T.Link))
    (verify : T.VK → T.In → T.Proof → Prog Q R ((Option T.Out × T.Told) × Option T.VK)) : Tag Q R :=
  { T with keygen, eval, request, reply, check, prove, verify }

/-! ## Rings -/
namespace Ring
variable (S : Ring Q R) (n : ℕ)
@[reducible] def recode (keygen : Prog Q R (S.PK × S.SK)) (eval : S.SK → S.In → Prog Q R (Option S.Out))
    (prove : S.SK → List S.PK → S.In → S.Msg → S.Aux → Prog Q R (Option S.Proof × S.Leak))
    (verify : List S.PK → S.In → S.Msg → S.Proof → Prog Q R (Option S.Out)) : Ring Q R := { S with keygen, eval, prove, verify }
/-- Beside its requests the attacker names two members, of whom one proves. -/
abbrev Either := (Fin n × Fin n) × List S.PK × S.In × S.Msg × S.Aux
abbrev Sides : Q ⊕ (S.system n false).Ask ⊕ S.Either n → Type :=
  Two R (Two (S.system n false).Reply fun _ => Option (Option S.Proof × S.Leak))
/-- On each input, members repeat on the left exactly where they repeat on the right. Otherwise outputs would tell the sides apart. -/
def Matched (l : List ((Fin n × Fin n) × S.In)) : Prop := ∀ p ∈ l, ∀ p' ∈ l, p.2 = p'.2 → (p.1.1 = p'.1.1 ↔ p.1.2 = p'.1.2)
/-- The world in which the member on the side `b` proves, if the ring holds both keys. A plain request names one member on both
sides. A yes counts only if the pairs are matched. -/
def side (b : Bool) : Code (Fin n → S.PK) (S.Sides n) Prop (Fin n → S.PK) (Two R (S.system n false).Reply) Prop :=
  let ask := call (R := Two R (S.system n false).Reply)
  ⟨(Fin n → S.PK) × List ((Fin n × Fin n) × S.In), fun k => pure (k, k, []), fun
    | .inl x, s => (·, s) <$> ask (.inl x)
    | .inr (.inl (.output e)), s => (·, s.1, ((e.1, e.1), e.2) :: s.2) <$> ask (.inr (.output e))
    | .inr (.inl (.act (.prove i l x m a))), s =>
      (·, s.1, if s.1 i ∈ l then ((i, i), x) :: s.2 else s.2) <$> ask (.inr (.act (.prove i l x m a)))
    | .inr (.inl c), s => (·, s) <$> ask (.inr c)
    | .inr (.inr (i, l, x, m, a)), s => if s.1 i.1 ∈ l ∧ s.1 i.2 ∈ l then
        (·, s.1, (i, x) :: s.2) <$> ask (.inr (.act (.prove (if b then i.2 else i.1) l x m a))) else pure (none, s),
   fun a s => pure (a ∧ S.Matched n s.2)⟩
/-- The signed advantage against **left-or-right anonymity**. -/
def anonymous (E : Env Q R) (A : (Fin n → S.PK) → Prog _ (S.Sides n) Prop) : ℝ :=
  (S.system n false).real E ((S.side n true).run A) - (S.system n false).real E ((S.side n false).run A)
variable {S n}
/-- **The blind simulator as a simulator.** It reads the entry that a proof opens. `y` stands for a value that is never missing. -/
def Blind.sim (M : S.Blind n) (y : S.Out) : (S.system n false).Sim where
  τ := (Fin n → S.PK) × M.τ
  Z := M.Z
  V := M.V
  ν := M.ν
  start := (fun r => (r.1, r)) <$> left M.start
  oracle x t := (fun r => (r.1, t.1, r.2)) <$> left (M.oracle x t.2)
  defined _ _ := pure true
  agrees | .prove i l .., t => pure (decide (t.1 i ∈ l), t) | .corrupt _, t => pure (false, t)
  act | .prove i l x m a, true, t => do
          let v ← right (call (R := fun _ : Fin n × S.In => Option S.Out) (i, x))
          (fun r => (some (some r.1.1, r.1.2), t.1, r.2)) <$> left (M.prove l x m a (v.getD y) t.2)
      | .prove .., false, t => pure (none, t)
      | .corrupt _, _, t => pure (none, t)
  keeps | .prove i l x m a, t => by
          have all {β : Type} (f : β → _) (p : (S.system n false).Reads M.V β) (h : ∀ b, ((f b).1.bind (·.1)).isSome = true) :
              Leaves (fun r : Option (Option S.Proof × S.Leak) × (Fin n → S.PK) × M.τ => (r.1.bind (·.1)).isSome = true) (f <$> p) := by
            induction p with | ret b => exact h b | draw _ _ ih => exact ih | ask _ _ ih => exact ih
          show Leaves _ (pure (decide _, t))
          cases decide (t.1 i ∈ l)
          exacts [rfl, fun _ => all _ _ fun _ => rfl]
        | .corrupt _, _ => rfl
end Ring
end Vrf.Core
