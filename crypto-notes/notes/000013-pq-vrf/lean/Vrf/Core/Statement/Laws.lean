import Vrf.Core.Statement.Reductions
/-! # Laws of the shared games

What all designs use: the games are games of the quantum random oracle model, the ideal primitives are tables, and the
notions imply one another by the reductions of `Reductions`. A law holds for all programs, and so for shadows. -/
noncomputable section
namespace Vrf.Core.Laws
open Classical Common Quantum MeasureTheory Finset
open scoped ENNReal

/-! ## Work -/
/-- Work grows with each count, is `c` for classical attackers and `4 q d` for purely quantum ones, and bounds the terms of the hiding lemma
(`Vrf.Qrom.hides`). Works spent on separate oracles at one depth add to at most the whole, so errors `√(Wᵢ εᵢ)` add to at most `√(W Σ εᵢ)`. -/
def Works : Prop :=
  (∀ q d c q' d' c' : ℝ, 0 ≤ q → 0 ≤ d → q ≤ q' → d ≤ d' → c ≤ c' → work q d c ≤ work q' d' c') ∧
  (∀ q d c : ℝ, 0 ≤ q → 0 ≤ d → 0 ≤ c → work 0 d c = c ∧ work q 0 c = c ∧ work q d 0 = 4 * q * d ∧ ∀ ε, 0 ≤ ε →
    √(work q d c * ε) = √(c * ε) + 2 * √(q * d * ε) ∧ min 1 (c * ε + 2 * √(q * d * ε)) ≤ √(work q d c * ε)) ∧
  ∀ (ι : Type) (s : Finset ι) (q c ε : ι → ℝ) (d : ℝ), (∀ i, 0 ≤ q i) → (∀ i, 0 ≤ c i) → (∀ i, 0 ≤ ε i) → 0 ≤ d →
    let W := work (∑ i ∈ s, q i) d (∑ i ∈ s, c i)
    ∑ i ∈ s, work (q i) d (c i) ≤ W ∧ ∑ i ∈ s, √(work (q i) d (c i) * ε i) ≤ √(W * ∑ i ∈ s, ε i)
/-- A claim on all shadows with no quantum query holds for all programs with `h` calls. -/
def NoQuery : Prop := ∀ (I Q α : Type) (R : Q → Type) o h (P : (I → Prog Q R α) → Prop),
  (∀ A : Attacker I Q R α, A.Caps o 1 0 0 h → P A.shadow) → ∀ p, (∀ i, Law.Calls o (p i) h) → P p

/-! ## Environments -/
/-- Random oracles, fixed functions, tables and the ideal primitives are whole, also side by side and read through routines, and what
is whole can be queried in superposition. -/
def Tables : Prop :=
  (∀ (Q : Type) (R : Q → Type), (∀ ν, Whole (Env.random (R := R) ν)) ∧ (∀ g, Whole (Env.fixed (R := R) g)) ∧
    (∀ (Ω : Type) (ω : PMF Ω) g, Whole (table (R := R) ω g)) ∧ (∀ E : Env Q R, Whole E → ∀ o, Tabled E o) ∧
    ∀ (Q' : Type) (R' : Q' → Type) (E : Env Q R), Whole E → (∀ E' : Env Q' R', Whole E' → Whole (beside E E')) ∧
      ∀ h : (x : Q') → Prog Q R (R' x), (∀ x, NoDraw (h x)) → Whole (read E h)) ∧
  ∀ (K X : Type) [Fintype K] [Fintype X], Whole (idealPerm X) ∧ Whole (idealCipher K X)
/-- Programs on one side do not see the other, private oracles are random oracles beside the rest, and counts pass. -/
def Sides : Prop := ∀ (Q Q' α : Type) (R : Q → Type) (R' : Q' → Type) (E : Env Q R),
  (∀ (E' : Env Q' R'), (∀ p : Prog Q R α, (beside E E').law (left p) = E.law p) ∧
    ∀ p : Prog Q' R' α, (beside E E').law (right p) = E'.law p) ∧
  (∀ ν (p : Prog (Q ⊕ Q') (Two R R') α), E.law (aside ν p) = (beside E (.random ν)).law p) ∧
  (∀ h (p : Prog Q' R' α), E.law (p.via h) = (read E h).law p) ∧
  ∀ (m : Q ⊕ Q' → Bool) n, (∀ p : Prog Q R α, Law.Calls m (left (R' := R') p) n ↔ Law.Calls (m ∘ .inl) p n) ∧
    ∀ p : Prog Q' R' α, Law.Calls m (right (R := R) p) n ↔ Law.Calls (m ∘ .inr) p n
/-- A linear bound among chances that holds at all fixed functions holds on tables. On random oracles a chance is the mean of
the chances at fixed functions. -/
def Means : Prop := ∀ (Q : Type) (R : Q → Type),
  (∀ (ι : Type) (s : Finset ι) (c : ι → ℝ) (p : ι → Prog Q R Prop) (b : ℝ) (E : Env Q R), Tabled E (fun _ => true) →
    (∀ g, ∑ i ∈ s, c i * (Env.fixed g).Pr (p i) ≤ b) → ∑ i ∈ s, c i * E.Pr (p i) ≤ b) ∧
  ∀ [∀ x, MeasurableSpace (R x)] [∀ x, DiscreteMeasurableSpace (R x)] [∀ x, Countable (R x)] (ν : (x : Q) → PMF (R x))
    (p : Prog Q R Prop), let m := Measure.infinitePi fun x => (ν x).toMeasure
    Integrable (fun g => (Env.fixed g).Pr p) m ∧ (Env.random ν).Pr p = ∫ g, (Env.fixed g).Pr p ∂m

/-! ## The games under quantum queries -/
/-- Pointwise code is played by Born's rule. A lifted reduction is an attacker with the same slots and layers and `n` more
calls. Games see an attacker's law alone. -/
def Plays : Prop := ∀ (I J Q G α β : Type) (R : Q → Type) (RG : G → Type) o,
  (∀ (c : Code I R α Unit RG Prop) k, Law.Pointwise o (fun _ => true) k c.host → Played c o k) ∧
  (∀ (L : Layer I R α Unit RG Prop) k, Law.Pointwise o (fun _ => true) k L.host → PlayedAside L o k) ∧
  (∀ (c : Code I R α J RG β) a n A q d h, Lifted c o a n A → A.Caps o 1 q d h → Lifts c.run A a (Law.Plain a · 1) q d (n + h) ∧
    ∀ b, let B := (A.inside c).trimmed a b (n + h); B.Caps a 1 q d (n + h) ∧ ∀ j, Same (c.run A.shadow j) (B.shadow j)) ∧
  (∀ (f : α → β) (A : Attacker I Q R α), Lifted (thenDo fun a => pure (f a)) o o 0 A) ∧
  ∀ (A A' : I → Prog Q R α), (∀ i, Same (A i) (A' i)) → (∀ (c : Code I R α J RG β) j, Same (c.run A j) (c.run A' j)) ∧
    ∀ (L : Layer I R α J RG β) j, Same (L.run A j) (L.run A' j)
/-- **The games on honest parties,** so those of schemes, tags, committees and rings. Peeks of `k` calls may be in superposition, and in
the game with no log so may outputs. -/
def SystemPlayed : Prop := ∀ (Q α : Type) (R : Q → Type) (S : System Q R) (win : S.Goal α) μ b,
  PlayedBy ((S.game win).run · ()) Sum.isLeft (S.game win) ∧ PlayedBy ((S.test μ b).run · ()) Sum.isLeft (S.test μ b) ∧
  PlayedBy (S.bare.run · ()) Sum.isLeft S.bare ∧
  (∀ k, 1 ≤ k → (∀ pk p s, Law.Plain (fun _ => true) (S.peek pk p s) k) → Played (S.game win) S.mark k ∧
    Played (S.test μ b) S.markTest k ∧ Played S.bare S.mark k ∧
    ((∀ pk e s, Law.Plain (fun _ => true) (S.output pk e s) k) → Played S.bare (fun c => ¬ c matches .inr (.act _)) k)) ∧
  ∀ (M : S.Sim) k, let still {β : Type} (p : S.Reads M.V β) := Law.Plain (fun _ => true) p k
    ((∀ x t, ∃ f, still f ∧ M.oracle x t = (·, t) <$> f) → (∀ p t, still (M.peek p t)) → M.Still μ k) ∧
    (M.Still μ k → PlayedAside (M.game μ) S.mark k)
/-- **The games under any key.** -/
def AnyKeyPlayed : Prop := ∀ (Q Y : Type) (R : Q → Type),
  (∀ S : Verifier Q R, (∀ T, Judged (S.wrong · T)) ∧ Judged S.forks ∧ Judged S.collides ∧ (∀ T, Judged (S.hits · T)) ∧
    (∀ w, Judged (S.displays · w)) ∧ (∀ list : S.Out → Finset Y, (∀ M, Judged (S.escapes · list M)) ∧ Judged (S.splits · list)) ∧
    ∀ m N χ last, PlayedBy ((S.late (m := m) (N := N) χ last).run · ()) Sum.isLeft (S.late χ last)) ∧
  (∀ (T : Tag Q R) win, PlayedBy ((T.judged win).run · ()) Sum.isLeft (T.judged win)) ∧
  ∀ S : Ring Q R, (∀ T, Judged (S.wrong · T)) ∧ Judged S.exceeds ∧ (∀ T, Judged (S.hits · T)) ∧
    ∀ n (M : S.Blind n) μ k, M.Still μ k → PlayedAside (M.game μ) Sum.isLeft k

/-! ## Secrecy -/
section
variable {Q : Type} {R : Q → Type} (S : System Q R)
/-- The request that a tester's call becomes. -/
def asked : Q ⊕ S.Ask ⊕ S.Entry → Q ⊕ S.Ask | .inl x => .inl x | .inr (.inl c) => .inr c | .inr (.inr e) => .inr (.output e)
end
/-- The log plays no part in the real game. -/
def RealIsChance : Prop := ∀ (Q : Type) (R : Q → Type) (S : System Q R) E A, S.real E A = S.chance E (fun a _ => pure a) A
/-- **δ gives pseudorandomness.** -/
def DeltaHides : Prop := ∀ (Q : Type) (R : Q → Type) (S : System Q R) μ,
  (∀ (M : S.Sim) E A, |S.pseudorandom E μ A| ≤ M.delta E μ ((S.answers μ true).run A) + M.delta E μ ((S.answers μ false).run A)) ∧
  ∀ b, (∀ E A, E.Pr ((S.test μ b).run A ()) = S.real E ((S.answers μ b).run A)) ∧ Relays (S.answers μ b) (asked S) 0 ∧
    ∀ A, Lifted (S.answers μ b) S.markTest S.mark 0 A ∧ Lifted (S.answers μ b) Sum.isLeft Sum.isLeft 0 A
/-- **Pseudorandomness gives unpredictability,** at `n ε` for `n` guesses, if the drawn outputs have no mass above `ε`. -/
def HiddenIsUnpredictable : Prop := ∀ (Q : Type) (R : Q → Type) (S : System Q R) n,
  (∀ μ ε E A, 0 ≤ ε → (∀ e, Spread (μ e) ε) →
    S.chance E (S.predicts n) A ≤ S.pseudorandom E μ ((S.checks n).run A) + n * ε) ∧
  Relays (S.checks n) (Sum.map id .inl) n ∧
  ∀ A, Lifted (S.checks n) S.mark S.markTest 0 A ∧ Lifted (S.checks n) Sum.isLeft Sum.isLeft 0 A
/-- A guess at an entry fresh at the end is a guess in time. -/
def PredictsForetells : Prop := ∀ (Q : Type) (R : Q → Type) (S : System Q R) n,
  (∀ E A, S.chance E (S.predicts n) A ≤ S.guessing.chance E S.foretells ((S.hands n).run A)) ∧
  Relays (S.hands n) (Sum.map id S.plainAsk) n ∧
  ∀ A, Lifted (S.hands n) S.mark S.guessing.mark 0 A ∧ Lifted (S.hands n) Sum.isLeft Sum.isLeft 0 A
/-- **A blind simulator gives anonymity and δ,** with no corruption. -/
def BlindHides : Prop := ∀ (Q : Type) (R : Q → Type) (S : Ring Q R) n,
  (∀ (M : S.Blind n) μ E, (∀ A, |S.anonymous n E A| ≤ M.delta E μ ((S.side n true).run A) + M.delta E μ ((S.side n false).run A)) ∧
    ∀ y, (∀ A, (M.sim y).delta E (fun _ => μ) A = M.delta E μ A) ∧ ∀ k, M.Still μ k → (M.sim y).Still (fun _ => μ) k) ∧
  ∀ b, (∀ A, Lifted (S.side n b) Sum.isLeft Sum.isLeft 0 A) ∧
    ∀ A N, Sends Sum.isLeft A N → Sends Sum.isLeft ((S.side n b).run A) N
/-- Whether a refused request opens its input matters only if a request is refused. -/
def Asked : Prop := ∀ (Q : Type) (R : Q → Type) (S : Scheme Q R) (U : S.Users) E,
  let S₀ := S.system { U with asked := false }; let S₁ := S.system { U with asked := true }
  (∀ n A, |S₀.chance E (S₀.predicts n) A - S₁.chance E (S₁.predicts n) A| ≤ S₀.chance E (Scheme.refused _) A) ∧
  ∀ μ b A, |E.Pr ((S₀.test μ b).run A ()) - E.Pr ((S₁.test μ b).run A ())| ≤
    S₀.chance E (Scheme.refused _) ((S₀.answers μ b).run A)

/-- **Further random oracles do not help:** a reduction holds them as its own, forwards each oracle call and makes none of its own. -/
def Further : Prop := ∀ (Q Z α : Type) (R : Q → Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)) (E : Env Q R),
  let E' := beside E (.random ν); let up := fun x => left (R' := V) (call (R := R) x)
  (∀ S : System Q R, let S' := S.wider V
    (∀ (win : S.Goal α) A, S'.chance E' (fun a s => left (win a s)) A = S.chance E win ((privately ν).run A)) ∧
    (∀ n A, S'.chance E' (S'.predicts n) A = S.chance E (S.predicts n) ((privately ν).run A)) ∧
    (∀ A, S'.real E' A = S.real E ((privately ν).run A)) ∧ ∀ μ A, S'.pseudorandom E' μ A = S.pseudorandom E μ ((privately ν).run A)) ∧
  (∀ (S : Scheme Q R) U, (S.via up).system U = (S.system U).wider V) ∧
  (∀ S : Verifier Q R, (∀ T A, (S.via up).wrong E' (Truth.left T) A = S.wrong E T fun _ => aside ν (A ())) ∧
    (∀ A, (S.via up).forks E' A = S.forks E fun _ => aside ν (A ())) ∧
    (∀ A, (S.via up).collides E' A = S.collides E fun _ => aside ν (A ())) ∧
    ∀ T A, (S.via up).hits E' T A = S.hits E T fun _ => aside ν (A ())) ∧
  ∀ (I C : Type) (RC : C → Type), let L : Layer I (Two (Two R V) RC) α I (Two R RC) α := privately ν
    let mark := Sum.elim Sum.isLeft fun _ : Z => true
    Law.Pointwise Sum.isLeft mark 1 L.host ∧ ∀ A, L.Own Sum.isLeft mark A 0

/-! ## One user and many -/
/-- **Many users cost a factor `n`:** the chance or advantage is at most a sum over the users, with corruption as the game allows it. A
reduction makes `n` keys and plays the other users, and sends on at most one request for each request that it gets. -/
def ManyUsers : Prop := ∀ (Q : Type) (R : Q → Type) (S : Scheme Q R) (U : S.Users),
  let one := S.system (Scheme.alone U); let all := S.system U
  (∀ E, Tabled E (fun _ => true) →
    (∀ m A, all.chance E (all.predicts m) A ≤ ∑ j, one.chance E (one.predicts m) ((Scheme.embeds U j (Scheme.guessesOf U j m)).run A)) ∧
    (∀ A, all.chance E (Scheme.errs U) A ≤ ∑ j, one.chance E (Scheme.errs _) ((Scheme.embeds U j fun g => (0, g.2)).run A)) ∧
    (∀ A, all.chance E (Scheme.lies U) A ≤ ∑ j, one.chance E (Scheme.lies _) ((Scheme.embeds U j fun g => (0, g.2)).run A)) ∧
    (∀ A, all.chance E (Scheme.mauls U) A ≤ ∑ j, one.chance E (Scheme.mauls _) ((Scheme.embeds U j fun g => (0, g.2)).run A)) ∧
    ∀ μ A, all.pseudorandom E μ A = ∑ j, one.pseudorandom E (fun e => μ (j, e.2)) ((Scheme.hybrid U j μ).run A)) ∧
  ∀ j, (∀ (α β : Type) (f : α → β), Relays (Scheme.embeds U j f) (Sum.map id (Scheme.toAlone U)) 0 Sum.isRight ∧
      ∀ k w N A, S.Costs k w → Sends Sum.isLeft A.shadow N → Lifted (Scheme.embeds U j f) Sum.isLeft Sum.isLeft (U.n * k + w * N) A) ∧
    ∀ μ, Relays (Scheme.hybrid U j μ) (Sum.map id (Sum.map (Scheme.toAlone U) fun e => (0, e.2))) 0 Sum.isRight ∧
      ∀ k w N A, S.Costs k w → Sends Sum.isLeft A.shadow N → Lifted (Scheme.hybrid U j μ) Sum.isLeft Sum.isLeft (U.n * k + w * N) A
/-- **Against one user, corruption that opens all inputs is of no use.** -/
def LoneUser : Prop := ∀ (Q : Type) (R : Q → Type) (S : Scheme Q R) (U : S.Users), U.n = 1 → (∀ X, U.theft X = .univ) →
  let S₀ := S.system { U with corrupt := false }; let S₁ := S.system { U with corrupt := true }
  (∀ E, (∀ m A, S₁.chance E (S₁.predicts m) A ≤ S₀.chance E (S₀.predicts m) A) ∧
    ∀ μ A, S₁.pseudorandom E μ A = S₀.pseudorandom E μ ((Scheme.quits U).run A)) ∧
  Relays (Scheme.quits U) id 0 ∧ ∀ A, Lifted (Scheme.quits U) Sum.isLeft Sum.isLeft 0 A

/-! ## Uniqueness -/
/-- **A fork holds a wrong output,** on tables, for public proofs, tags and rings. -/
def ForksAreWrong : Prop := ∀ (Q : Type) (R : Q → Type) (E : Env Q R), Tabled E (fun _ => true) →
  (∀ (S : Verifier Q R) T A, S.forks E A ≤ S.wrong E T (S.pair.run A)) ∧
  (∀ (T : Tag Q R) t A, T.forks E A ≤ T.wrong E t A) ∧ ∀ (S : Ring Q R) T A, S.exceeds E A ≤ S.wrong E T A
/-- On single candidates the games on lists are those on outputs. -/
def SingleCandidates : Prop := ∀ (Q : Type) (R : Q → Type) (S : Verifier Q R) (E : Env Q R),
  (∀ A, S.splits E ({·}) A = S.forks E A) ∧ (∀ T : S.Truth, (Truth.menu T).Single ∧ ∀ A, S.escapes E ({·}) (Truth.menu T) A = S.wrong E T A) ∧
  ∀ M : S.Menu S.Out, M.Single → ∀ A, S.escapes E ({·}) M A = S.wrong E M.truth A
/-- **How the grades relate,** for pinned menus. Refusing long lists adds their rate `δ` to the rate `η` of failures. -/
def Grades : Prop := ∀ (Q Y : Type) (R : Q → Type) (S : Scheme Q R),
  (∀ E M η, S.Gapped E M η → S.Listed E ({·}) M η η 1) ∧
  (∀ E (list : S.Out → Finset Y) M η δ L, S.Listed E list M η δ L → (S.refusing list).Gapped E ⟨M.at', M.plain⟩ (η + δ) ∧
    ∀ A, (S.refusing list).escapes E ({·}) ⟨M.at', M.plain⟩ A ≤ S.escapes E list M A) ∧
  (∀ ν M inner a δ, δ < 1 → S.Stateless → Function.Injective (Function.uncurry inner) → M.Local inner → S.Gapped (.random ν) M δ →
    S.Counted ν M inner [a] (1 - δ) (δ / (1 - δ))) ∧
  ∀ E (list : S.Out → Finset Y) (M : S.Menu Y) A, Tabled E (fun _ => true) → M.Single →
    S.splits E list A ≤ S.escapes E list M (S.pair.run A)

/-! ## Other code with the same law -/
/-- At fixed functions, programs agree if they have one law. -/
def AgreeFixed : Prop := ∀ (Q α : Type) (R : Q → Type) g (p p' : Prog Q R α), Agree (.fixed g) p p' ↔ fixed g p = fixed g p'
/-- Two systems on the same types have the same values in `E`: goals that agree, the real game, tests and δ. -/
def Equal {Q : Type} {R : Q → Type} (E : Env Q R) (S : System Q R) (start : Prog Q R (S.Pub × S.σ))
    (output : S.Pub → S.Entry → S.σ → Prog Q R (Option S.Out)) (act : S.Pub → (a : S.Act) → S.σ → Prog Q R (S.Ans a × S.σ))
    (peek : S.Pub → (p : S.Peek) → S.σ → Prog Q R (S.Seen p)) : Prop :=
  let S' := S.recode start output act peek
  (∀ (α : Type) (win win' : S.Goal α) A, (∀ a s, Agree E (win a s) (win' a s)) → S.chance E win A = S'.chance E win' A) ∧
  (∀ n A, S.chance E (S.predicts n) A = S'.chance E (S'.predicts n) A) ∧ (∀ A, S.real E A = S'.real E A) ∧
  (∀ μ A, S.pseudorandom E μ A = S'.pseudorandom E μ A) ∧
  ∀ M : S.Sim, ∃ M' : S'.Sim, ∀ μ, M'.game μ = M.game μ ∧ ∀ A, M.delta E μ A = M'.delta E μ A
def RecodeSystem : Prop := ∀ (Q : Type) (R : Q → Type) (E : Env Q R) (S : System Q R) start output act peek,
  Agree E S.start start → (∀ k e s, Agree E (S.output k e s) (output k e s)) → (∀ k a s, Agree E (S.act k a s) (act k a s)) →
  (∀ k p s, Agree E (S.peek k p s) (peek k p s)) → Equal E S start output act peek
def RecodeVerifier : Prop := ∀ (Q Y : Type) (R : Q → Type) (E : Env Q R) (S : Verifier Q R) v,
  (∀ k x p, Agree E (S.verify k x p) (v k x p)) → let S' := S.recode v
  (∀ T A, S.wrong E T A = S'.wrong E T A) ∧ (∀ A, S.forks E A = S'.forks E A) ∧ (∀ A, S.collides E A = S'.collides E A) ∧
  (∀ T A, S.hits E T A = S'.hits E T A) ∧ (∀ w A, S.displays E w A = S'.displays E w A) ∧
  (∀ m N χ w (A : S.Owner m N), S.steers E χ w A = S'.steers E χ w A ∧ ∀ μ, S.allowed E χ w A μ = S'.allowed E χ w A μ) ∧
  ∀ list : S.Out → Finset Y, (∀ A, S.splits E list A = S'.splits E list A) ∧
    ∀ M A, S.escapes E list M A = S'.escapes E list ⟨M.at', M.plain⟩ A
def RecodeScheme : Prop := ∀ (Q : Type) (R : Q → Type) (E : Env Q R) (S : Scheme Q R) g e p v, Agree E S.keygen g →
  (∀ k s x, Agree E (S.eval k s x) (e k s x)) → (∀ k s x a, Agree E (S.prove k s x a) (p k s x a)) →
  (∀ k x π, Agree E (S.verify k x π) (v k x π)) → let S' := S.recode g e p v
  (∀ x a, S.gapAt E x a = S'.gapAt E x a) ∧ ∀ U : S.Users, let T := S.system U; let T' := S'.system U
    T' = T.recode T'.start T'.output T'.act T'.peek ∧ Equal E T T'.start T'.output T'.act T'.peek ∧
    (∀ due A, T.chance E (Scheme.gaps U due) A = T'.chance E (Scheme.gaps (S := S') U due) A) ∧
    (∀ A, T.chance E (Scheme.errs U) A = T'.chance E (Scheme.errs (S := S') U) A) ∧
    (∀ A, T.chance E (Scheme.lies U) A = T'.chance E (Scheme.lies (S := S') U) A) ∧
    ∀ A, T.chance E (Scheme.mauls U) A = T'.chance E (Scheme.mauls (S := S') U) A
def RecodeTag : Prop := ∀ (Q : Type) (R : Q → Type) (E : Env Q R) (S : Tag Q R) g e q r c p v, Agree E S.keygen g →
  (∀ k s x, Agree E (S.eval k s x) (e k s x)) → (∀ k, Agree E (S.request k) (q k)) → (∀ s z, Agree E (S.reply s z) (r s z)) →
  (∀ w z, Agree E (S.check w z) (c w z)) → (∀ s l x a, Agree E (S.prove s l x a) (p s l x a)) →
  (∀ k x π, Agree E (S.verify k x π) (v k x π)) → let S' := S.recode g e q r c p v
  (∀ xs, S.gapAt E xs = S'.gapAt E xs) ∧ (∀ A, S.forks E A = S'.forks E A) ∧ (∀ t A, S.wrong E t A = S'.wrong E t A) ∧
  (∀ W A, S.hits E W A = S'.hits E W A) ∧ ∀ n b, let T := S.system n b; let T' := S'.system n b
    T' = T.recode T'.start T'.output T'.act T'.peek ∧ Equal E T T'.start T'.output T'.act T'.peek
def RecodeRing : Prop := ∀ (Q : Type) (R : Q → Type) (E : Env Q R) (S : Ring Q R) g e p v, Agree E S.keygen g →
  (∀ s x, Agree E (S.eval s x) (e s x)) → (∀ s l x m a, Agree E (S.prove s l x m a) (p s l x m a)) →
  (∀ l x m π, Agree E (S.verify l x m π) (v l x m π)) → let S' := S.recode g e p v
  (∀ T A, S.wrong E T A = S'.wrong E T A) ∧ (∀ A, S.exceeds E A = S'.exceeds E A) ∧ (∀ T A, S.hits E T A = S'.hits E T A) ∧
  ∀ n, (∀ c, let T := S.system n c; let T' := S'.system n c
    T' = T.recode T'.start T'.output T'.act T'.peek ∧ Equal E T T'.start T'.output T'.act T'.peek ∧
    (∀ A, T.chance E S.gaps A = T'.chance E S'.gaps A) ∧ (∀ A, T.chance E S.forges A = T'.chance E S'.forges A) ∧
    ∀ A, T.chance E S.frames A = T'.chance E S'.frames A) ∧
    ∀ (M : S.Blind n) μ A, M.delta E μ A = Ring.Blind.delta E (S := S') ⟨M.τ, M.Z, M.V, M.ν, M.start, M.oracle, M.prove⟩ μ A
/-- The normal form of a scheme or a tag has the system that the outer hash makes of its system. -/
def HashedSystems : Prop := ∀ (Q J Y : Type) (R : Q → Type),
  (∀ (S : Scheme Q R) (name : S.PK → S.In → Prog Q R J) U,
    (S.hashedBy Y name).system U = (S.system U).hashed Y id fun k e => name (k e.1) e.2) ∧
  ∀ (T : Tag Q R) n b, (T.hashed Y).system n b = (T.system n b).hashed Y id fun k e => pure (k e.1, e.2)
end Vrf.Core.Laws
