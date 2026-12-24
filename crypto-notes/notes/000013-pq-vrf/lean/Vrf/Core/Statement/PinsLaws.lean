import Vrf.Core.Statement.Laws
import Vrf.Core.Statement.TableBias
import Vrf.Core.Statement.Ledger
/-! # The laws and the witnesses' claims, written out again

A law that loses a clause, gains a premise or gains a term stays true. Each clause is read here as a consequence of its theorem, with its
game, its reduction, its terms and its counts. -/
noncomputable section
namespace Vrf.Core.Read
open Classical Common Quantum MeasureTheory Finset Scheme
variable (Q : Type) (R : Q → Type)
abbrev all {Q : Type} : Q → Bool := fun _ => true
/-- The reduction relays each call with `n` more, and lifts with no oracle call of its own, with peeks in superposition or not. -/
def Free {I J Q G α β : Type} {R : Q → Type} {RG : G → Type} (c : Code I R α J RG β) (f : Q → G) (n : ℕ) (o o' : Q → Bool)
    (a a' : G → Bool) : Prop := Relays c f n all ∧ (∀ A, Lifted c o a 0 A) ∧ ∀ A, Lifted c o' a' 0 A

/-! ## Work and environments -/
def Work : Prop :=
  (∀ q d c q' d' c' : ℝ, 0 ≤ q → 0 ≤ d → q ≤ q' → d ≤ d' → c ≤ c' → work q d c ≤ work q' d' c') ∧
  (∀ q d c ε : ℝ, 0 ≤ q → 0 ≤ d → 0 ≤ c → 0 ≤ ε → work 0 d c = c ∧ work q 0 c = c ∧ work q d 0 = 4 * q * d ∧
    √(work q d c * ε) = √(c * ε) + 2 * √(q * d * ε) ∧ min 1 (c * ε + 2 * √(q * d * ε)) ≤ √(work q d c * ε)) ∧
  ∀ (ι : Type) (s : Finset ι) (q c ε : ι → ℝ) (d : ℝ), (∀ i, 0 ≤ q i ∧ 0 ≤ c i ∧ 0 ≤ ε i) → 0 ≤ d →
    ∑ i ∈ s, work (q i) d (c i) ≤ work (s.sum q) d (s.sum c) ∧
    ∑ i ∈ s, √(work (q i) d (c i) * ε i) ≤ √(work (s.sum q) d (s.sum c) * s.sum ε)
def Environments : Prop := ∀ (Q' α : Type) (R' : Q' → Type) (E : Env Q R) (E' : Env Q' R'),
  (∀ ν, Whole (Env.random (R := R) ν)) ∧ (∀ g, Whole (Env.fixed (R := R) g)) ∧ (∀ (ω : PMF α) g, Whole (table (R := R) ω g)) ∧
  (∀ [Fintype Q'] [Fintype α], Whole (idealPerm α) ∧ Whole (idealCipher Q' α)) ∧
  (Whole E → (∀ o, Tabled E o) ∧ (Whole E' → Whole (beside E E')) ∧ ∀ h : (x : Q') → Prog Q R (R' x), (∀ x, NoDraw (h x)) →
      Whole (read E h)) ∧
  (∀ p : Prog Q R α, (beside E E').law (left p) = E.law p ∧ ∀ m n, Law.Calls m (left (R' := R') p) n ↔ Law.Calls (m ∘ .inl) p n) ∧
  (∀ p : Prog Q' R' α, (beside E E').law (right p) = E'.law p ∧ (∀ h, E.law (p.via h) = (read E h).law p) ∧
    ∀ m n, Law.Calls m (right (R := R) p) n ↔ Law.Calls (m ∘ .inr) p n) ∧
  (∀ ν (p : Prog (Q ⊕ Q') (Two R R') α), E.law (aside ν p) = (beside E (.random ν)).law p) ∧
  (∀ (s : Finset α) (c : α → ℝ) (p : α → Prog Q R Prop) b, Tabled E all →
    (∀ g, ∑ i ∈ s, c i * (Env.fixed g).Pr (p i) ≤ b) → ∑ i ∈ s, c i * E.Pr (p i) ≤ b) ∧
  (∀ [∀ x, MeasurableSpace (R x)] [∀ x, DiscreteMeasurableSpace (R x)] [∀ x, Countable (R x)] (ν : (x : Q) → PMF (R x)) p,
    Integrable (fun g => (Env.fixed g).Pr p) (.infinitePi fun x => (ν x).toMeasure) ∧
    (Env.random ν).Pr p = ∫ g, (Env.fixed g).Pr p ∂(.infinitePi fun x => (ν x).toMeasure)) ∧
  ∀ g (p p' : Prog Q R α), Agree (.fixed g) p p' ↔ fixed g p = fixed g p'

/-! ## Quantum queries -/
def Circuits : Prop := ∀ (I J G α β : Type) (RG : G → Type) o,
  (∀ h (P : (I → Prog Q R α) → Prop), (∀ A : Attacker I Q R α, A.Caps o 1 0 0 h → P A.shadow) → ∀ p, (∀ i, Law.Calls o (p i) h) → P p) ∧
  (∀ k, (∀ c : Code I R α Unit RG Prop, Law.Pointwise o all k c.host → Played c o k) ∧
    ∀ L : Layer I R α Unit RG Prop, Law.Pointwise o all k L.host → PlayedAside L o k) ∧
  (∀ (c : Code I R α J RG β) a n A q d h, Lifted c o a n A → A.Caps o 1 q d h → Lifts c.run A a (Law.Plain a · 1) q d (n + h) ∧
    ∀ b, ((A.inside c).trimmed a b (n + h)).Caps a 1 q d (n + h) ∧
        ∀ j, Same (c.run A.shadow j) (((A.inside c).trimmed a b (n + h)).shadow j)) ∧
  (∀ (f : α → β) (A : Attacker I Q R α), Lifted (thenDo fun a => pure (f a)) o o 0 A) ∧
  ∀ (A A' : I → Prog Q R α) (j : J), (∀ i, Same (A i) (A' i)) → (∀ c : Code I R α J RG β, Same (c.run A j) (c.run A' j)) ∧
    ∀ L : Layer I R α J RG β, Same (L.run A j) (L.run A' j)
def Games : Prop := ∀ α Y : Type,
  let by' {I C γ : Type} {RC : C → Type} (c : Code I (Two R RC) γ Unit R Prop) := PlayedBy (c.run · ()) Sum.isLeft c
  (∀ (S : System Q R) (win : S.Goal α) μ b, by' (S.game win) ∧ by' (S.test μ b) ∧ by' S.bare ∧ ∀ k,
    (1 ≤ k → (∀ pk p s, Law.Plain all (S.peek pk p s) k) → Played (S.game win) S.mark k ∧ Played (S.test μ b) S.markTest k ∧
      Played S.bare S.mark k ∧ ((∀ pk e s, Law.Plain all (S.output pk e s) k) → Played S.bare (fun c => ¬ c matches .inr (.act _)) k)) ∧
    ∀ M : S.Sim, (M.Still μ k → PlayedAside (M.game μ) S.mark k) ∧
      ((∀ x t, ∃ f, Law.Plain all f k ∧ M.oracle x t = (·, t) <$> f) → (∀ p t, Law.Plain all (M.peek p t) k) → M.Still μ k)) ∧
  (∀ S : Verifier Q R, Judged S.forks ∧ Judged S.collides ∧ (∀ T, Judged (S.wrong · T)) ∧ (∀ T, Judged (S.hits · T)) ∧
    (∀ w, Judged (S.displays · w)) ∧ (∀ (list : S.Out → Finset Y) M, Judged (S.escapes · list M)) ∧
    (∀ list : S.Out → Finset Y, Judged (S.splits · list)) ∧ ∀ m N χ last, by' (S.late (m := m) (N := N) χ last)) ∧
  (∀ (T : Tag Q R) win, by' (T.judged win)) ∧
  ∀ S : Ring Q R, Judged S.exceeds ∧ (∀ T, Judged (S.wrong · T)) ∧ (∀ T, Judged (S.hits · T)) ∧
    ∀ n (M : S.Blind n) μ k, M.Still μ k → PlayedAside (M.game μ) Sum.isLeft k

/-! ## Secrecy -/
def Secrecy : Prop := ∀ (S : System Q R) (E : Env Q R) μ n,
  (∀ A, S.real E A = S.chance E (fun a _ => pure a) A) ∧
  (∀ (M : S.Sim) A, |S.pseudorandom E μ A| ≤ M.delta E μ ((S.answers μ true).run A) + M.delta E μ ((S.answers μ false).run A)) ∧
  (∀ b, (∀ A, E.Pr ((S.test μ b).run A ()) = S.real E ((S.answers μ b).run A)) ∧
    Free (S.answers μ b) (Laws.asked S) 0 S.markTest Sum.isLeft S.mark Sum.isLeft) ∧
  (∀ ε A, 0 ≤ ε → (∀ e, Spread (μ e) ε) → S.chance E (S.predicts n) A ≤ S.pseudorandom E μ ((S.checks n).run A) + n * ε) ∧
  Free (S.checks n) (Sum.map id .inl) n S.mark Sum.isLeft S.markTest Sum.isLeft ∧
  (∀ A, S.chance E (S.predicts n) A ≤ S.guessing.chance E S.foretells ((S.hands n).run A)) ∧
  Free (S.hands n) (Sum.map id S.plainAsk) n S.mark Sum.isLeft S.guessing.mark Sum.isLeft
def Rings : Prop := ∀ (S : Ring Q R) n,
  (∀ (M : S.Blind n) μ E A, |S.anonymous n E A| ≤ M.delta E μ ((S.side n true).run A) + M.delta E μ ((S.side n false).run A)) ∧
  (∀ (M : S.Blind n) μ y E, (∀ A, (M.sim y).delta E (fun _ => μ) A = M.delta E μ A) ∧ ∀ k, M.Still μ k → (M.sim y).Still (fun _ => μ) k) ∧
  ∀ b, (∀ A, Lifted (S.side n b) Sum.isLeft Sum.isLeft 0 A) ∧ ∀ A N, Sends Sum.isLeft A N → Sends Sum.isLeft ((S.side n b).run A) N
def Aside : Prop := ∀ (Z α : Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)) (E : Env Q R),
  let E' := beside E (.random ν); let up := fun x => left (R' := V) (call (R := R) x)
  (∀ S : System Q R, (∀ (win : S.Goal α) A, (S.wider V).chance E' (fun a s => left (win a s)) A = S.chance E win ((privately ν).run A)) ∧
    (∀ n A, (S.wider V).chance E' ((S.wider V).predicts n) A = S.chance E (S.predicts n) ((privately ν).run A)) ∧
    (∀ A, (S.wider V).real E' A = S.real E ((privately ν).run A)) ∧
    ∀ μ A, (S.wider V).pseudorandom E' μ A = S.pseudorandom E μ ((privately ν).run A)) ∧
  (∀ (S : Scheme Q R) U, (S.via up).system U = (S.system U).wider V) ∧
  (∀ S : Verifier Q R, let hold {β : Type} (A : Unit → Prog _ (Two R V) β) := fun _ : Unit => aside ν (A ())
    (∀ T A, (S.via up).wrong E' (Truth.left T) A = S.wrong E T (hold A)) ∧ (∀ A, (S.via up).forks E' A = S.forks E (hold A)) ∧
    (∀ A, (S.via up).collides E' A = S.collides E (hold A)) ∧ ∀ T A, (S.via up).hits E' T A = S.hits E T (hold A)) ∧
  ∀ (I C : Type) (RC : C → Type), let L : Layer I (Two (Two R V) RC) α I (Two R RC) α := privately ν
    Law.Pointwise Sum.isLeft (Sum.elim Sum.isLeft all) 1 L.host ∧ ∀ A, L.Own Sum.isLeft (Sum.elim Sum.isLeft all) A 0
def Users : Prop := ∀ (S : Scheme Q R) (U : S.Users) (E : Env Q R),
  (let S₀ := S.system { U with asked := false }; let S₁ := S.system { U with asked := true }
    (∀ n A, |S₀.chance E (S₀.predicts n) A - S₁.chance E (S₁.predicts n) A| ≤ S₀.chance E (refused _) A) ∧
    ∀ μ b A, |E.Pr ((S₀.test μ b).run A ()) - E.Pr ((S₁.test μ b).run A ())| ≤ S₀.chance E (refused _) ((S₀.answers μ b).run A)) ∧
  (U.n = 1 → (∀ X, U.theft X = .univ) → let S₀ := S.system { U with corrupt := false }; let S₁ := S.system { U with corrupt := true }
    (∀ m A, S₁.chance E (S₁.predicts m) A ≤ S₀.chance E (S₀.predicts m) A) ∧
    (∀ μ A, S₁.pseudorandom E μ A = S₀.pseudorandom E μ ((quits U).run A)) ∧
    Free (quits U) id 0 Sum.isLeft Sum.isLeft Sum.isLeft Sum.isLeft) ∧
  let one := S.system (alone U); let many := S.system U
  let sum {P : Type} (win : one.Goal (Fin 1 × P)) (A : many.Player (Fin U.n × P)) :=
      ∑ j, one.chance E win ((embeds U j fun g => (0, g.2)).run A)
  (Tabled E all → (∀ m A, many.chance E (many.predicts m) A ≤ ∑ j, one.chance E (one.predicts m) ((embeds U j (guessesOf U j m)).run A)) ∧
    (∀ A, many.chance E (errs U) A ≤ sum (errs _) A) ∧ (∀ A, many.chance E (lies U) A ≤ sum (lies _) A) ∧
    (∀ A, many.chance E (mauls U) A ≤ sum (mauls _) A) ∧
    ∀ μ A, many.pseudorandom E μ A = ∑ j, one.pseudorandom E (fun e => μ (j, e.2)) ((hybrid U j μ).run A)) ∧
  ∀ j μ (α β : Type) (f : α → β), Relays (embeds U j f) (Sum.map id (toAlone U)) 0 Sum.isRight ∧
    Relays (hybrid U j μ) (Sum.map id (Sum.map (toAlone U) fun e => (0, e.2))) 0 Sum.isRight ∧ ∀ k w N, S.Costs k w →
      (∀ A, Sends Sum.isLeft A.shadow N → Lifted (embeds U j f) Sum.isLeft Sum.isLeft (U.n * k + w * N) A) ∧
      ∀ A, Sends Sum.isLeft A.shadow N → Lifted (hybrid U j μ) Sum.isLeft Sum.isLeft (U.n * k + w * N) A

/-! ## Uniqueness -/
def Uniqueness : Prop := ∀ (Y : Type) (E : Env Q R),
  (Tabled E all → (∀ (S : Verifier Q R) T A, S.forks E A ≤ S.wrong E T (S.pair.run A)) ∧
      (∀ (T : Tag Q R) t A, T.forks E A ≤ T.wrong E t A) ∧
    (∀ (S : Ring Q R) T A, S.exceeds E A ≤ S.wrong E T A) ∧
    ∀ (S : Scheme Q R) (list : S.Out → Finset Y) M A, M.Single → S.splits E list A ≤ S.escapes E list M (S.pair.run A)) ∧
  (∀ S : Verifier Q R, (∀ A, S.splits E ({·}) A = S.forks E A) ∧
    (∀ T : S.Truth, (Truth.menu T).Single ∧ ∀ A, S.escapes E ({·}) (Truth.menu T) A = S.wrong E T A) ∧
    ∀ (M : S.Menu S.Out) A, M.Single → S.escapes E ({·}) M A = S.wrong E M.truth A) ∧
  ∀ S : Scheme Q R, (∀ M η, S.Gapped E M η → S.Listed E ({·}) M η η 1) ∧
    (∀ (list : S.Out → Finset Y) M η δ L, S.Listed E list M η δ L → (S.refusing list).Gapped E ⟨M.at', M.plain⟩ (η + δ) ∧
      ∀ A, (S.refusing list).escapes E ({·}) ⟨M.at', M.plain⟩ A ≤ S.escapes E list M A) ∧
    ∀ ν M inner a δ, δ < 1 → S.Stateless → Function.Injective (Function.uncurry inner) → M.Local inner → S.Gapped (.random ν) M δ →
      S.Counted ν M inner [a] (1 - δ) (δ / (1 - δ))

/-! ## Other code, and the normal form -/
def Recoded : Prop := ∀ (J Y : Type) (E : Env Q R),
  (∀ (S : System Q R) a b c d, Agree E S.start a → (∀ k e s, Agree E (S.output k e s) (b k e s)) →
      (∀ k x s, Agree E (S.act k x s) (c k x s)) →
    (∀ k p s, Agree E (S.peek k p s) (d k p s)) → Laws.Equal E S a b c d) ∧
  (∀ (S : Verifier Q R) v, (∀ k x p, Agree E (S.verify k x p) (v k x p)) → let S' := S.recode v
    (∀ T A, S.wrong E T A = S'.wrong E T A) ∧ (∀ A, S.forks E A = S'.forks E A) ∧ (∀ A, S.collides E A = S'.collides E A) ∧
    (∀ T A, S.hits E T A = S'.hits E T A) ∧ (∀ w A, S.displays E w A = S'.displays E w A) ∧
    (∀ m N χ w (A : S.Owner m N) μ, S.steers E χ w A = S'.steers E χ w A ∧ S.allowed E χ w A μ = S'.allowed E χ w A μ) ∧
    (∀ (list : S.Out → Finset Y) A, S.splits E list A = S'.splits E list A) ∧
    ∀ (list : S.Out → Finset Y) M A, S.escapes E list M A = S'.escapes E list ⟨M.at', M.plain⟩ A) ∧
  (∀ (S : Scheme Q R) g e p v, Agree E S.keygen g → (∀ k s x, Agree E (S.eval k s x) (e k s x)) →
    (∀ k s x a, Agree E (S.prove k s x a) (p k s x a)) → (∀ k x u, Agree E (S.verify k x u) (v k x u)) → let S' := S.recode g e p v
    (∀ x a, S.gapAt E x a = S'.gapAt E x a) ∧ ∀ U : S.Users, let T := S.system U; let T' := S'.system U
      T' = T.recode T'.start T'.output T'.act T'.peek ∧ Laws.Equal E T T'.start T'.output T'.act T'.peek ∧
      (∀ due A, T.chance E (gaps U due) A = T'.chance E (gaps (S := S') U due) A) ∧
      (∀ A, T.chance E (errs U) A = T'.chance E (errs (S := S') U) A) ∧ (∀ A, T.chance E (lies U) A = T'.chance E (lies (S := S') U) A) ∧
      ∀ A, T.chance E (mauls U) A = T'.chance E (mauls (S := S') U) A) ∧
  (∀ (S : Tag Q R) g e q r c p v, Agree E S.keygen g → (∀ k s x, Agree E (S.eval k s x) (e k s x)) → (∀ k, Agree E (S.request k) (q k)) →
    (∀ s z, Agree E (S.reply s z) (r s z)) → (∀ w z, Agree E (S.check w z) (c w z)) → (∀ s l x a, Agree E (S.prove s l x a) (p s l x a)) →
    (∀ k x u, Agree E (S.verify k x u) (v k x u)) → let S' := S.recode g e q r c p v
    (∀ xs, S.gapAt E xs = S'.gapAt E xs) ∧ (∀ A, S.forks E A = S'.forks E A) ∧ (∀ t A, S.wrong E t A = S'.wrong E t A) ∧
    (∀ W A, S.hits E W A = S'.hits E W A) ∧ ∀ n b, let T := S.system n b; let T' := S'.system n b
      T' = T.recode T'.start T'.output T'.act T'.peek ∧ Laws.Equal E T T'.start T'.output T'.act T'.peek) ∧
  (∀ (S : Ring Q R) g e p v, Agree E S.keygen g → (∀ s x, Agree E (S.eval s x) (e s x)) →
    (∀ s l x m a, Agree E (S.prove s l x m a) (p s l x m a)) → (∀ l x m u, Agree E (S.verify l x m u) (v l x m u)) →
    let S' := S.recode g e p v
    (∀ T A, S.wrong E T A = S'.wrong E T A) ∧ (∀ A, S.exceeds E A = S'.exceeds E A) ∧ (∀ T A, S.hits E T A = S'.hits E T A) ∧
    (∀ n c, let T := S.system n c; let T' := S'.system n c
      T' = T.recode T'.start T'.output T'.act T'.peek ∧ Laws.Equal E T T'.start T'.output T'.act T'.peek ∧
      (∀ A, T.chance E S.gaps A = T'.chance E S'.gaps A) ∧
      (∀ A, T.chance E S.forges A = T'.chance E S'.forges A) ∧ ∀ A, T.chance E S.frames A = T'.chance E S'.frames A) ∧
    ∀ n (M : S.Blind n) μ A, M.delta E μ A = Ring.Blind.delta E (S := S') ⟨M.τ, M.Z, M.V, M.ν, M.start, M.oracle, M.prove⟩ μ A) ∧
  (∀ (S : Scheme Q R) (name : S.PK → S.In → Prog Q R J) U,
    (S.hashedBy Y name).system U = (S.system U).hashed Y id fun k e => name (k e.1) e.2) ∧
  ∀ (T : Tag Q R) n b, (T.hashed Y).system n b = (T.system n b).hashed Y id fun k e => pure (k e.1, e.2)
def AllLaws : Prop :=
  Work ∧ ∀ (Q : Type) (R : Q → Type), Environments Q R ∧ Circuits Q R ∧ Games Q R ∧ Secrecy Q R ∧ Rings Q R ∧ Aside Q R ∧
  Users Q R ∧ Uniqueness Q R ∧ Recoded Q R

/-! ## The witnesses, with their terms written out -/
section
variable (N : ℕ) (K C X M Y : Type) [Fintype K] [Nonempty K] [Fintype C] [Nonempty C] [Fintype X] [Fintype Y] [Nonempty Y]
/-- The table. Its one user may be corrupted, and both oracles are uniform. -/
def OfTable : Prop :=
  let S := Table.vrf N K C Y; let E : Env _ (Table.Answer N K C Y) := .random fun | .inl _ => unif C | .inr _ => unif Y
  let k : ℝ := Fintype.card K; let y : ℝ := Fintype.card Y; let ε := N * k ^ 2 / Fintype.card C; let menu := Table.menu N K C Y
  let V : S.Users := { n := 1, shows := fun _ _ => False, corrupt := true }; let U := S.system V; let μ := fun _ : U.Entry => unif Y
  (∀ x a, S.gapAt E x a = 0) ∧ (∀ U : S.Users, (∀ due A, (S.system U).chance E (gaps U due) A = 0) ∧
    (∀ A, (S.system U).chance E (errs U) A = 0) ∧ ∀ A, (S.system U).chance E (lies U) A ≤ ε) ∧
  (∀ A, S.wrong E (Table.truth N K C Y) A ≤ ε ∧ S.escapes E ({·}) menu A ≤ ε) ∧
  (∀ A, S.forks E A ≤ ε ∧ S.splits E ({·} : Y → Finset Y) A ≤ ε) ∧ S.Gapped E menu 0 ∧ S.Listed E ({·}) menu 0 0 1 ∧
  (∀ s, S.Counted (Table.coins N K C Y) menu (fun c x => .inr ((c, x), s)) [()] 1 0) ∧ ∃ sim : U.Sim, sim.Still μ 2 ∧
  (∀ q : ℕ, (∀ A, Law.Calls all (A ()) q → S.collides E A ≤ (q + 4) ^ 2 / y) ∧
    (∀ T p A, 0 ≤ p → (∀ c x, mass (unif Y) (T c x) ≤ p) → Law.Calls all (A ()) q → S.hits E T A ≤ (q + 2) * p) ∧
    (∀ A, (∀ c, Law.Calls Sum.isLeft (A c) q) → sim.delta E μ A ≤ q / k) ∧
    ∀ A, (∀ c, Law.Calls Sum.isLeft (A c) q) → U.chance E (mauls V) A ≤ (q + 1) / k + ε) ∧
  ∀ q d h : ℕ, let e := √(work q d h / k)
    (∀ A : Attacker _ _ _ Prop, A.Caps Sum.isLeft 1 q d h → sim.delta E μ A.shadow ≤ e) ∧
    (∀ A : Attacker _ _ U.Tests Prop, A.Caps Sum.isLeft 1 q d h → |U.pseudorandom E μ A.shadow| ≤ 2 * e) ∧
    (∀ n (A : Attacker _ _ _ _), A.Caps Sum.isLeft 1 q d h → U.chance E (U.predicts n) A.shadow ≤ 2 * e + n / y) ∧
    (∀ A : Attacker _ _ _ _, A.Caps Sum.isLeft 1 q d h → U.chance E (mauls V) A.shadow ≤ e + 1 / k + ε) ∧
    (∀ T p (A : Attacker _ _ _ _), 0 ≤ p → (∀ c x, mass (unif Y) (T c x) ≤ p) → A.Caps all 1 q d h →
      S.hits E T A.shadow ≤ work q d (h + 1) * p) ∧
    ∀ m Z χ want p (A : Attacker Unit _ (S.Fixes m Z) _), 0 ≤ p → (∀ x, mass χ {xs | ∃ i, xs i = x} ≤ p) → A.Caps Sum.isLeft 1 q d h →
      S.steers E χ want A.shadow ≤ S.allowed E χ want A.shadow (unif Y) + ε + √(work q d h * p)
/-- The ring on a ledger. -/
def OfLedger : Prop := let S := Ledger.vrf K C X M Y; let E := Ledger.env K C X M Y
  let k : ℝ := Fintype.card K; let c : ℝ := Fintype.card C; let x : ℝ := Fintype.card X; let y : ℝ := Fintype.card Y
  (∀ A, S.wrong E (Ledger.truth K C X M Y) A ≤ k ^ 2 / c ∧ S.exceeds E A ≤ k ^ 2 / c) ∧
  (∀ T p A, 0 ≤ p → (∀ z, mass (unif Y) (T z) ≤ p) → S.hits E T A ≤ k * x * p ∧ ∀ q : ℕ, Law.Calls all (A ()) q → S.hits E T A ≤ q * p) ∧
  ∀ n : ℕ, let guess (q : ℕ) := (q * n + n ^ 2) / k
    (∀ b A, (S.system n b).chance E S.gaps A = 0) ∧
    (∀ b q A, (∀ pk, Law.Calls Sum.isLeft (A pk) q) → (S.system n b).chance E S.forges A ≤ guess q + n * k / c) ∧
    (∀ b q A, (∀ pk, Law.Calls Sum.isLeft (A pk) q) → (S.system n b).chance E S.frames A ≤ guess q + ((n * x) ^ 2 + n * x * (k * x)) / y) ∧
    ∃ B : S.Blind n, ∀ q A, (∀ pk, Law.Calls Sum.isLeft (A pk) q) → B.delta E (unif Y) A ≤ guess q
end
/-- The terms at 2^20 inputs or members, secrets of 128 bits, hashes of 512 bits, outputs of 256 bits and 2^64 calls, and the quantum term
at seeds of 256 bits and 2^64 queries of each kind in as many rounds. -/
def Numbers : Prop := let K := Fin (2 ^ 128); let C := Fin (2 ^ 512); let X := Fin (2 ^ 20); let Y := Fin (2 ^ 256)
  Table.clash (2 ^ 20) K C ≤ 1 / 2 ^ 236 ∧ ((2 ^ 64 : ℕ) + 4 : ℝ) ^ 2 / Fintype.card Y ≤ 1 / 2 ^ 127 ∧ Ledger.clash K C ≤ 1 / 2 ^ 256 ∧
  Ledger.guess K (2 ^ 20) (2 ^ 64) ≤ 1 / 2 ^ 43 ∧ Ledger.second K C (2 ^ 20) ≤ 1 / 2 ^ 364 ∧ Ledger.echo K X Y (2 ^ 20) ≤ 1 / 2 ^ 67 ∧
  √(work (2 ^ 64) (2 ^ 64) (2 ^ 64) / Fintype.card Y) ≤ 1 / 2 ^ 62
def Witnesses : Prop :=
  (∀ (N : ℕ) (K C X M Y : Type) [Fintype K] [Nonempty K] [Fintype C] [Nonempty C] [Fintype X] [Fintype Y] [Nonempty Y],
  OfTable N K C Y ∧ OfLedger K C X M Y) ∧ Numbers ∧ Table.Needs ∧ Ledger.Needs
end Vrf.Core.Read
