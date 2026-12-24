import Vrf.Qrom.Statement.Normal
import Vrf.Qrom.Statement.Damp
/-! # The outer hash on values that are hard to predict (parts (b) and (c) of the normal form, and the classical case)

The simulator runs the honest parties, and sets H′ at the values of open entries. A reduction finds a value that is not open.

An output shows whether its value exists, so a predictor may ask that too (a *gap test*). Without checks it
may still test guesses at open entries. `Untested` and `Stored` remove these tests where the values can be asked for. In (b) classical calls
of H′ do not count in the depth. Slots and layers on the oracles below count in q and D. The reductions hold private random oracles and
look up names inside routines, which a circuit does with a PRF and a scan (Quantum.Lift). Corruptions are acts, so they are allowed
where the system of values allows them. -/
noncomputable section
namespace Vrf.Qrom.Normal
open Classical Quantum Vrf.Core Function
open Common hiding right
variable {Q J G α σ : Type} {R : Q → Type} {RG : G → Type}

/-- Each entry has one value, a function of the tables that acts keep. An output is that value, or a gap. For schemes and tags
`val` is the output itself. -/
structure Valued (S : System Q R) where
  val : S.Pub → S.Entry → S.σ → Prog Q R (Option S.Out)
  plain : ∀ k c s, NoDraw (val k c s)
  keeps : ∀ k a s, Leaves (fun r => ∀ c, val k c r.2 = val k c s) (S.act k a s)
  shows : ∀ k c s, S.output k c s = val k c s ∨ S.output k c s = pure none
section Games
variable {S : System Q R} (W : Valued S)
/-- The system with a gap test beside its peeks. -/
@[reducible] def gaps (S : System Q R) : System Q R := { S with
  Peek := S.Peek ⊕ S.Entry, Seen := Two S.Seen fun _ => Bool,
  peek := fun k => fun | .inl p, s => S.peek k p s | .inr c, s => Option.isSome <$> S.output k c s }
/-- The same with checks of guesses. A check is *wide*, or asks at open entries alone. If `any` is false, a wide
check too answers at open entries alone. -/
@[reducible] def probed (any : Bool) : System Q R := { S with
  σ := S.σ × List (S.Act × Bool), start := (fun y => (y.1, y.2, [])) <$> S.start, output := fun k c s => S.output k c s.1,
  act := fun k a s => (fun r => (r.1, r.2, (a, S.done a r.1) :: s.2)) <$> S.act k a s.1,
  Peek := (gaps S).Peek ⊕ Bool × S.Entry × S.Out, Seen := Two (gaps S).Seen fun _ => Bool, peek := fun k => fun
    | .inl p, s => (gaps S).peek k p s.1
    | .inr g, s => (fun y => decide (y = some g.2.2 ∧ ((any ∧ g.1) ∨ System.Opened s.2 g.2.1))) <$> W.val k g.2.1 s.1 }
/-- **Adv_chk and Adv_unp:** the guess is the value of an entry that is fresh at the end. -/
def guesses (any : Bool) : (probed W any).Goal (Option (S.Entry × S.Out)) := fun g s =>
  g.elim (pure False) fun g => (fun y => System.Fresh s.2.2 g.1 ∧ y = some g.2) <$> W.val s.1 g.1 s.2.1.1
/-- Some guess was the value of an entry that was fresh when it was made. -/
def foretold : (probed W false).guessing.Goal Unit := fun _ s => anyOf s.2.2.tails fun
  | ⟨.act (.inr g), _⟩ :: l => (fun y => System.Fresh l g.1 ∧ y = some g.2) <$> W.val s.1 g.1 s.2.1.1
  | _ => pure False
variable (Y : Type) {En : Type} (cell : En → S.Entry) (name : S.Pub → En → J)
/-- **The honest simulator.** It keeps the answer to an act until it gives it. -/
def honest : (hashed S Y cell name).Sim :=
  let up {α : Type} (p : Prog Q R α) : (hashed S Y cell name).Reads Nothing α := left (left (left p))
  { τ := S.Pub × S.σ × ((a : S.Act) → Option (S.Ans a)), Z := Empty, V := Nothing, ν := fun _ => pure (),
    start := (fun y => (y.1, y.1, y.2, fun _ => none)) <$> up S.start,
    oracle := fun
      | .inl x, t => (·, t) <$> up (call x)
      | .inr z, t => (·, t) <$> matched cell name (fun c => up (W.val t.1 c t.2.1)) t.1 z,
    defined := fun e t => Option.isSome <$> up (S.output t.1 (cell e) t.2.1),
    agrees := fun a t => (fun r => (S.done a r.1, t.1, r.2, update t.2.2 a (some r.1))) <$> up (S.act t.1 a t.2.1),
    act := fun a _ t => (t.2.2 a).elim ((fun r => (r.1, t)) <$> up (S.act t.1 a t.2.1)) fun r => pure (r, t),
    peek := fun p t => up (S.peek t.1 p t.2.1),
    keeps := fun a t => Hop.leaves_map _ fun r => by simp only [update_self]; rfl }
variable {Y} (μ : PMF Y)
/-- The calls of an attacker on outputs. -/
abbrev Above := Two (Hash R (J × S.Out) Y) (hashed S Y cell name).Reply
/-- The private tables of a reduction: H′ off the values, and the outputs. -/
abbrev Tables (P En Y : Type) : P ⊕ En → Type := fun _ => Y

/-- The game on outputs, played from tests of values. Outputs come from a table Y. H′ is Y at each value if `any` and `wide` hold, which is
the real game, and else at open values alone, which is the ideal one. -/
def toChecks (any wide : Bool) : Layer S.Pub (Above cell name (Y := Y)) Prop S.Pub (Two R (probed W any).Reply) Prop :=
  let T := probed W any
  let ask (c : T.Ask) : Prog _ (Two (Two R T.Reply) (Tables (J × S.Out) En Y)) (T.Reply c) := left (right (call c))
  let own (z : (J × S.Out) ⊕ En) : Prog _ (Two (Two R T.Reply) (Tables (J × S.Out) En Y)) Y := right (call z)
  { σ := S.Pub, Z := (J × S.Out) ⊕ En, V := Tables _ En Y, ν := fun _ => μ, first := fun k => pure (k, k),
    host := fun c k => (·, k) <$> match c with
      | .inl (.inl x) => left (left (call x))
      | .inl (.inr z) => (owner name k z.1).elim (own (.inl z)) fun e => do
        if ← ask (.peek (.inr (wide, cell e, z.2))) then own (.inr e) else own (.inl z)
      | .inr (.output e) => do if ← ask (.peek (.inl (.inr (cell e)))) then some <$> own (.inr e) else pure none
      | .inr (.act a) => ask (.act a)
      | .inr (.peek p) => ask (.peek (.inl (.inl p))),
    last := fun a _ => pure a }
/-- The guess that a call of H′ makes. -/
def guess (k : S.Pub) : (Q ⊕ J × S.Out) ⊕ (hashed S Y cell name).Ask → Option (S.Entry × S.Out)
  | .inl (.inr z) => (owner name k z.1).map (cell ·, z.2)
  | _ => none
/-- The chance that two entries have one name. -/
def clashes (E : Env Q R) : ℝ := E.Pr ((fun y => ¬ Injective (name y.1)) <$> S.start)

/-! ## Classical attackers -/
/-- A program on checks, where guesses may be handed in. -/
def handing {Z : Type} {V : Z → Type} (p : Prog ((Q ⊕ (probed W false).Ask) ⊕ Z) (Two (Two R (probed W false).Reply) V) α) :
    Prog ((Q ⊕ (probed W false).guessing.Ask) ⊕ Z) (Two (Two R (probed W false).guessing.Reply) V) α := p.via fun
  | .inl (.inl x) => left (left (call x))
  | .inl (.inr (.output c)) => left (right (call (R := (probed W false).guessing.Reply) (.output c)))
  | .inl (.inr (.act a)) => left (right (call (R := (probed W false).guessing.Reply) (.act (.inl a))))
  | .inl (.inr (.peek p)) => left (right (call (R := (probed W false).guessing.Reply) (.peek p)))
  | .inr z => right (call z)
/-- **The guesser** plays the ideal game, and hands in each call of H′ as a guess. -/
def guesser : Layer S.Pub (Above cell name (Y := Y)) Prop S.Pub (Two R (probed W false).guessing.Reply) Unit :=
  let L := toChecks W cell name μ false false
  { L with
    first := fun k => pure (k, k), last := fun _ _ => pure (), host := fun c k => do
      (guess cell name k c).elim (pure ()) fun g => left (right (call (R := (probed W false).guessing.Reply) (.act (.inr g))))
      handing W (L.host c k) }
/-- A tester as a player whose challenges are requests for outputs. -/
def asked {T : System Q R} (A : T.Tester) : T.Player Prop := fun k => (A k).via fun
  | .inl x => left (call x)
  | .inr (.inl c) => right (call c)
  | .inr (.inr e) => right (call (R := T.Reply) (.output e))
/-- Where gaps are public (`defined`), a guesser needs no tests: at an open entry it asks for the value. -/
def untested (defined : S.Pub → S.Entry → Prog Q R Bool) :
    Code S.Pub (Two R (probed W false).guessing.Reply) Unit S.Pub (Two R S.guessing.Reply) Unit :=
  ⟨S.Pub × List (S.Act × Bool), fun k => pure (k, k, []), fun
    | .inl x, s => (·, s) <$> left (call x)
    | .inr (.output c), s => (·, s) <$> right (call (R := S.guessing.Reply) (.output c))
    | .inr (.act (.inl a)), s => (fun r => (r, s.1, (a, S.done a r) :: s.2)) <$> right (call (R := S.guessing.Reply) (.act (.inl a)))
    | .inr (.act (.inr g)), s => (·, s) <$> right (call (R := S.guessing.Reply) (.act (.inr g)))
    | .inr (.peek (.inl (.inl p))), s => (·, s) <$> right (call (R := S.guessing.Reply) (.peek p))
    | .inr (.peek (.inl (.inr c))), s => (·, s) <$> left (defined s.1 c)
    | .inr (.peek (.inr g)), s => if System.Opened s.2 g.2.1 then
        (fun y => (decide (y = some g.2.2), s)) <$> right (call (R := S.guessing.Reply) (.output g.2.1)) else pure (false, s),
    fun _ _ => pure ()⟩
end Games
/-- A claim on each system of values with its names. -/
def Each (P : ∀ {Q J Y En : Type} {R : Q → Type} {S : System Q R} (_ : Valued S) (_ : En → S.Entry) (_ : S.Pub → En → J)
    (_ : PMF Y) (_ : Env Q R), Prop) : Prop :=
  ∀ (Q J Y En : Type) (R : Q → Type) (S : System Q R) W (cell : En → S.Entry) (name : S.Pub → En → J) (μ : PMF Y) E,
    Tabled E all → P W cell name μ E
/-- **The classical case.** δ, and the advantage against pseudorandomness with no factor 2, are at most the chance that one of
the attacker's h calls of H′ names a value in time, plus clashes. -/
def Listed : Prop := Each fun {_ _ Y _ _ S} W cell name μ E =>
  let win A := (probed W false).guessing.chance E (foretold W) ((guesser W cell name μ).run A)
  (∀ A, (honest W Y cell name).delta (world E _ μ) (fun _ => μ) A ≤ win A + clashes name E) ∧
  (∀ A, |(hashed S Y cell name).pseudorandom (world E _ μ) (fun _ => μ) A| ≤ win (asked A) + clashes name E) ∧
  ∀ A h k, Law.Calls onHash (A k) h →
    Law.Calls (fun c => c matches .inr (.act (.inr _))) ((guesser W cell name μ).run A k) h ∧
    Law.Calls (fun c => c matches .inr (.output _)) ((guesser W cell name μ).run A k) 0
/-- If values are outputs and gaps are public, the game is Core's prediction in time. With no gaps, `defined` is always true. For a
guesser that asks for no value, the new one asks for values at open entries alone. -/
def Untested : Prop := ∀ (Q : Type) (R : Q → Type) (S : System Q R) (W : Valued S) (E : Env Q R) defined B, Tabled E all →
  W.val = S.output → (∀ g k c s, fixed g (Option.isSome <$> S.output k c s) = fixed g (defined k c)) →
  let p := (probed W false).guessing.chance E (foretold W) B
  p = S.guessing.chance E S.foretells ((untested W defined).run B) ∧
  ((∀ k, Law.Calls (fun c => c matches .inr (.output _)) (B k) 0) → p = S.guessing.chance E (fun u s => (· ∧
    ∀ c y l, ⟨.output c, y⟩ :: l <:+ s.2.2 → System.Opened (System.acts l) c) <$> S.foretells u s) ((untested W defined).run B))
/-- A scheme has values if eval draws nothing. -/
def scheme.valued (S : Scheme Q R) (U : S.Users) (h : ∀ pk k x, NoDraw (S.eval pk k x)) : Valued (S.system U) :=
  ⟨(S.system U).output, fun _ _ _ => h .., fun
    | _, .prove i .., s => Hop.leaves_map _ fun _ c => by
      by_cases e : c.1 = i
      · subst e; simp only [update_self]
      · simp only [update_of_ne e]
    | _, .corrupt _, _ => fun _ => rfl, fun _ _ _ => .inl rfl⟩
/-- For lasting users with no corruption, code that asks for each value as it opens and keeps it answers the tests from its state. -/
def stored (S : Scheme Q R) (n : ℕ) (asked : Bool) (h) (defined : S.PK → S.In → Prog Q R Bool) :
    let T := S.system (S.lasting n false asked)
    Code T.Pub (Two R (probed (scheme.valued S (S.lasting n false asked) h) false).Reply) (Option (T.Entry × S.Out)) T.Pub (Two R T.Reply) (List (T.Entry × S.Out)) :=
  let T := S.system (S.lasting n false asked)
  ⟨T.Pub × List (T.Entry × Option S.Out), fun k => pure (k, k, []), fun
    | .inl x, s => (·, s) <$> left (call x)
    | .inr (.output c), s => (·, s) <$> right (call (R := T.Reply) (.output c))
    | .inr (.act (.prove i x a)), s => do
      let r ← right (call (R := T.Reply) (.act (.prove i x a)))
      if T.done (.prove i x a) r then (fun v => (r, s.1, ((i, x), v) :: s.2)) <$> right (call (R := T.Reply) (.output (i, x))) else pure (r, s)
    | .inr (.act (.corrupt i)), s => (·, s) <$> right (call (R := T.Reply) (.act (.corrupt i)))
    | .inr (.peek (.inl (.inr c))), s => (·, s) <$> left (defined (s.1 c.1) c.2)
    | .inr (.peek (.inr g)), s => pure (decide ((g.2.1, some g.2.2) ∈ s.2), s), fun g _ => pure g.toList⟩
/-- So Adv_unp is Core's prediction with one guess, also for quantum attackers. -/
def Stored : Prop := ∀ (Q : Type) (R : Q → Type) (S : Scheme Q R) n asked h defined, let T := S.system (S.lasting n false asked)
  let W := scheme.valued S (S.lasting n false asked) h; let c := stored S n asked h defined
  (∀ E B, Tabled E all → (∀ g pk k x, fixed g (Option.isSome <$> S.eval pk k x) = fixed g (defined pk x)) →
    (probed W false).chance E (guesses W false) B = T.chance E (T.predicts 1) (c.run B)) ∧
  ∀ k, (∀ pk x, Law.Plain all (defined pk x) k) → Law.Pointwise (probed W false).mark Sum.isLeft (max k 1) c.host
/-- Checks are no artefact. Whoever knows an output tests a guess v at its value by one call of H′, and errs with chance at most γ. -/
def Tests : Prop := Each fun {_ _ Y _ _ S} _ cell name μ E => ∀ e (v : S.Pub → S.Out) (γ : ℝ), Spread μ γ →
  (world E _ μ).Pr (do
    let y ← left S.start; let u ← left (S.output y.1 (cell e) y.2); let out ← (hashed S Y cell name).output y.1 e y.2
    let test ← right (call (R := fun _ => Y) (name y.1 e, v y.1)); pure ¬ (out = some test ↔ u = some (v y.1))) ≤ γ

/-! ## Quantum attackers -/
section Probe
variable {T : Regs}
/-- The run under the host h up to query number i, counted over slots of layers and classical calls that c marks. It measures
that query, and outputs its point with the host's state. -/
def probe (h : (x : Q) → σ → Prog G RG (R x × σ)) (c : Q → Bool) : Tree T Q R α → σ → ℕ → Tree T G RG (Option (Q × σ))
  | .ret _, _, _ => .ret none
  | .draw ω k, s, i => .draw ω fun b => probe h c (k b) s i
  | .ask x k, s, i => if c x ∧ i = 0 then .ret (some (x, s)) else after (h x s) fun r => probe h c (k r.1) r.2 (i - (c x).toNat)
  | .act m op k, s, i => .act m op fun o => probe h c (k o) s i
  | .layer l f k, s, i => l.toList[i]?.elim (.layer l (fun x => Prod.fst <$> (f x).serve h s) (probe h c k s (i - l.card))) fun u =>
      .act _ (Textbook.measure T) fun n => .ret ((Finset.univ.filter fun z => (Fintype.equivFin _ z).castSucc = n).toList.head?.bind
        fun z => match f (z.1 u) with | .ask x _ => some (x, s) | _ => none)
variable {I I' Q' α' : Type} {R' : Q' → Type}
/-- The prober draws the number of the query below n. -/
def prober (L : Layer I R α I' R' α') (A : Attacker I Q R α) (c : Q → Bool) (n : ℕ) : Puncture.Over L (Option (Q × L.σ)) :=
  ⟨A.S, A.start, fun i => .draw (unif (Fin (n - 1 + 1))) fun j => after (L.first i) fun y => probe L.host c (A.tree y.1) y.2 j⟩
end Probe
/-- The hybrid bound with one measured query. The test w holds where the hosts differ, and may read the oracles below. -/
def Probes : Prop := Puncture.Each fun L E i A o c a k q d n => let mark := Sum.elim a fun _ => true
  (prober L A c (q + n)).Meets (fun _ => false) (Law.Plain mark · k) q d 0 ∧
  (∀ m N, Law.Calls m (L.first i >>= fun y => (A.tree y.1).skel.serve L.host y.2) N → Law.Calls m ((prober L A c (q + n)).tree i).skel N) ∧
  ∀ h (w : _ → L.σ → Prog _ _ Bool) m P, Damp.Twin L h o a k → (∀ x s, Law.Plain mark (w x s) m) →
  (∀ g x s, o x → fixed g (L.host x s) ≠ fixed g (h x s) → c x ∧ fixed g (w x s) = .pure true) →
  let p := Textbook.pr (E.law (aside L.ν ((prober L A c (q + n)).shadow i >>= fun r => r.elim (pure false) fun y => w y.1 y.2))) (· = true)
  Damp.gap L E i A h P ≤ √((4 * d + 1) * (q + n) * p) ∧ Damp.gap L E i A h P ≤ 2 * √((q + n) * (d + n) * p)
/-- Values and peeks take at most m calls. -/
def Valued.Short {S : System Q R} (W : Valued S) (m : ℕ) : Prop :=
  (∀ k c s, Law.Plain all (W.val k c s) m) ∧ ∀ k p s, Law.Plain all (S.peek k p s) m
/-- **Part (b):** δ ≤ (2 + ln D) √Adv_chk + clashes, at the finder of the damping lemma, for answers added by XOR, and at 2 D for any group if
answers have one-to-one codes in bit strings. With N requests the finder has the slots and layers of the attacker that it runs, two calls
for a query, 2 N + 4 h + 4 q classical calls of oracles and tests (8 q when unrolled), and N acts. -/
def Checked : Prop := Each fun {_ _ Y _ _ S} W cell name μ E => ∀ m (A : Attacker S.Pub _ (Above cell name (Y := Y)) Prop) q d h,
  let o := (hashed S Y cell name).mark; let L := toChecks W cell name μ true false; let mark := Sum.elim (probed W true).mark fun _ => true
  let F (B : Attacker ..) D n := Damp.finder L B (toChecks W cell name μ true true).host o D n
  let adv B D n := (probed W true).chance E (guesses W true) fun k =>
    (·.bind fun r => guess cell name r.2.2 r.2.1) <$> aside L.ν ((F B D n).shadow k)
  let δ := (honest W Y cell name).delta (world E _ μ) (fun _ => μ) A.shadow
  W.Short m → A.Caps o 1 q d h → (honest W Y cell name).Still (fun _ => μ) (m + 2) ∧
  (∀ n : ℕ, (∀ v : A.S.V, v + v = 0) → Real.log d ≤ n → δ ≤ (2 + Real.log d) * √(adv A d n) + clashes name E) ∧
  (∀ (V : Type) [Fintype V] [AddCommGroup V] (enc : ∀ x, Above cell name x → V) (n : ℕ), (∀ v : V, v + v = 0) →
    (∀ x, o x → Injective (enc x)) → Real.log (2 * d : ℕ) ≤ n →
    δ ≤ (2 + Real.log (2 * d : ℕ)) * √(adv (A.unrolled o enc 1) (2 * d) n) + clashes name E) ∧
  ∀ D n B q' d', B = A ∧ q' = q ∧ d' = d ∨ (∃ (V : Type) (_ : Fintype V) (_ : AddCommGroup V) (enc : ∀ x, Above cell name x → V),
      (∀ x, o x → Injective (enc x)) ∧ B = A.unrolled o enc 1 ∧ q' = 2 * q ∧ d' = 2 * d) →
    (F B D n).Meets (fun _ => false) (Law.Plain mark · 2) q' d' 0 ∧ ∀ N k, Law.Calls (!o ·) (A.tree k).skel N →
    Law.Calls mark ((F B D n).tree k).skel (2 * N + 4 * h + 4 * q') ∧ Law.Calls (!mark ·) ((F B D n).tree k).skel N
/-- **Part (c):** δ ≤ 2 √(q D Adv_unp) + clashes, where the h classical calls of H′ count as quantum ones. With N requests and
h' classical oracle calls in all, the prober makes 2 N + 2 h' such calls and N acts. The simulator is that of (b). -/
def Unpredictable : Prop := Each fun {_ _ Y _ _ S} W cell name μ E => ∀ m (A : Attacker S.Pub _ (Above cell name (Y := Y)) Prop) q d h,
  let o := (hashed S Y cell name).mark; let L := toChecks W cell name μ false false; let B := prober L A onHash (q + h)
  let adv := (probed W false).chance E (guesses W false) fun k => (·.bind fun r => guess cell name r.2 r.1) <$> aside L.ν (B.shadow k)
  let δ := (honest W Y cell name).delta (world E _ μ) (fun _ => μ) A.shadow
  W.Short m → A.Meets onHash (Law.Plain o · 1) q d h →
  δ ≤ 2 * √((q + h) * (d + h) * adv) + clashes name E ∧ δ ≤ √((4 * d + 1) * (q + h) * adv) + clashes name E ∧
  let mark := Sum.elim (probed W false).mark fun _ => true
  B.Meets (fun _ => false) (Law.Plain mark · 2) q d 0 ∧ (honest W Y cell name).Still (fun _ => μ) (m + 2) ∧
  ∀ N h' k, Law.Calls (!o ·) (A.tree k).skel N → Law.Calls o (A.tree k).skel h' →
    Law.Calls mark (B.tree k).skel (2 * N + 2 * h') ∧ Law.Calls (!mark ·) (B.tree k).skel N
end Vrf.Qrom.Normal
