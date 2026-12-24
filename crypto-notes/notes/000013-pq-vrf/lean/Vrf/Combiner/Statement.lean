import Vrf.Core.Statement.Reductions
import Vrf.Qrom.Statement.Digest
/-! # The combiner of designs/d-hybrid

Two VRFs run on m = (id, x), and the output is H(m, y, Γ) for their values y and Γ. The claims on pairs hold for any two schemes on
shared oracles, which may be any mixture of tables. H and the challenge hash of ECVRF are random oracles.

Differences from the page. Values are typed, so code that reads bytes must test that points lie in the group. The group is any group of
prime order. id is any function of the two keys, and its collisions are terms. Nobody is corrupted, and each request opens its input. -/
noncomputable section
namespace Vrf.Combiner
open Classical Vrf.Core Vrf.Qrom Quantum Finset
open Common hiding right
variable {Q X M α β : Type} {R : Q → Type}

/-! ## Pairs -/
/-- id, and the one-to-one encodings of m = (id, x) as inputs of the two VRFs. -/
structure Naming (S T : Verifier Q R) (X : Type) where
  (Id : Type) (id : S.PK × T.PK → Id) (a : Id × X ↪ S.In) (b : Id × X ↪ T.In)
def twin (y : Option α) (g : Option β) : Option (α × β) := y.bind fun y => g.map (y, ·)
section
variable {S T : Verifier Q R} (N : Naming S T X)
/-- Both proofs must pass, and the value is the pair. -/
@[reducible] def checks : Verifier Q R := ⟨S.PK × T.PK, X, S.Out × T.Out, S.Proof × T.Proof, fun K x p => do
  let y ← S.verify K.1 (N.a (N.id K, x)) p.1; let g ← T.verify K.2 (N.b (N.id K, x)) p.2; pure (twin y g)⟩
def truth (t : S.Truth) (u : T.Truth) : (checks N).Truth :=
  ⟨fun K x => do let y ← t.at' K.1 (N.a (N.id K, x)); let g ← u.at' K.2 (N.b (N.id K, x)); pure (twin y g),
    fun _ _ => Hop.noDraw_bind (t.plain ..) fun _ => Hop.noDraw_bind (u.plain ..) fun _ => trivial⟩
/-- The halves of a claim. -/
def first (c : (checks N).Claim) : S.Claim := (c.1.1, N.a (N.id c.1, c.2.1), c.2.2.1)
def second (c : (checks N).Claim) : T.Claim := (c.1.2, N.b (N.id c.1, c.2.1), c.2.2.2)
/-- The name m under which H hashes a value. -/
def name (K : S.PK × T.PK) (x : X) : Prog Q R (N.Id × X) := pure (N.id K, x)
end
/-- The verifier draws nothing. -/
def Plain (S : Verifier Q R) : Prop := ∀ k x p, NoDraw (S.verify k x p)
section
variable {S T : Scheme Q R} (N : Naming S.toVerifier T.toVerifier X)
/-- Independent keys, and both VRFs on m. -/
@[reducible] def pair : Scheme Q R where
  toVerifier := checks N
  SK := S.SK × T.SK
  Aux := S.Aux × T.Aux
  Leak := S.Leak × T.Leak
  keygen := do let k ← S.keygen; let s ← T.keygen; pure ((k.1, s.1), k.2, s.2)
  eval K s x := do let y ← S.eval K.1 s.1 (N.a (N.id K, x)); let g ← T.eval K.2 s.2 (N.b (N.id K, x)); pure (twin y g)
  prove K s x c := do
    let p ← S.prove K.1 s.1 (N.a (N.id K, x)) c.1; let r ← T.prove K.2 s.2 (N.b (N.id K, x)) c.2
    pure ((twin p.1.1 r.1.1, p.1.2, r.1.2), p.2, r.2)
/-- **The combiner:** the output is H(m, y, Γ). -/
abbrev hybrid (Y : Type) := (pair N).hashedBy Y (name N)
end
/-- **Unique if both are.** A fork of the output is a fork of one half, and a wrong pair has a wrong half. The reductions hold H. -/
def PairUnique : Prop := ∀ (Q X : Type) (R : Q → Type) (S T : Verifier Q R) (N : Naming S T X) E, Tabled E all → Plain S → Plain T →
  (∀ (Y : Type) (μ : PMF Y) A, let B := aside (fun _ => μ) (A ())
    ((checks N).hashedBy Y (name N)).forks (Normal.world E _ μ) A ≤
      S.forks E (fun _ => (fun c => (first N c.1, c.2.1)) <$> B) + T.forks E fun _ => (fun c => (second N c.1, c.2.2)) <$> B) ∧
  ∀ t u A, (checks N).wrong E (truth N t u) A ≤
    S.wrong E t (fun _ => List.map (first N) <$> A ()) + T.wrong E u fun _ => List.map (second N) <$> A ()
/-- **Unbiased if keys fix both values.** The owner fixes m keys, and no input is among the late ones with a chance above ε. It gains
over withholding at most a wrong value of a half, a collision of id, and √(W ε) for its work W on H. -/
def PairUnbiased : Prop := ∀ (Q X Y Note : Type) (R : Q → Type) (S T : Verifier Q R) (N : Naming S T X) E (μ : PMF Y) t u (m : ℕ)
  (χ : PMF (Fin m → X)) want (A : ((checks N).hashedBy Y (name N)).Owner m Note) (ε : ℝ) j q d h, Tabled E all → Plain S → Plain T → 0 ≤ ε →
  (∀ x, Core.mass χ {xs | ∃ i, xs i = x} ≤ ε) → Counted Sum.isLeft Normal.onHash j q d h (A ()) →
  let V := (checks N).hashedBy Y (name N); let B := (Normal.toClaimsBy (S := checks N) (name N) μ χ).run A ()
  V.steers (Normal.world E _ μ) χ want A ≤ V.allowed (Normal.world E _ μ) χ want A μ +
    (S.wrong E t (fun _ => List.map (first N) <$> B) + T.wrong E u fun _ => List.map (second N) <$> B) +
    Normal.sameName (S := checks N) (name N) μ χ E A + √(work (j * q) d h * ε)

/-! ## Secrecy -/
/-- n honest owners. -/
abbrev owners (S : Scheme Q R) (n : ℕ) := S.system (S.lasting n (asked := true))
/-- Values are functions of the tables, with no gaps. -/
def Total (S : Scheme Q R) : Prop := ∀ k s x, NoDraw (S.eval k s x) ∧ Leaves (· ≠ none) (S.eval k s x)
/-- Under each pair of keys, an honest run fails only if the run of a half does. -/
def PairCorrect : Prop := ∀ (Q X : Type) (R : Q → Type) (S T : Scheme Q R) (N : Naming S.toVerifier T.toVerifier X) (E : Env Q R) K k k' x c,
  Tabled E all → Plain S.toVerifier → Plain T.toVerifier → Total S → Total T → E.Pr ((pair N).fails true K (k, k') x c) ≤
    E.Pr (S.fails true K.1 (k.1, k'.1) (N.a (N.id K, x)) c.1) + E.Pr (T.fails true K.2 (k.2, k'.2) (N.b (N.id K, x)) c.2)
section
variable {S T : Scheme Q R} (N : Naming S.toVerifier T.toVerifier X) (n : ℕ)
/-- The reduction to the first VRF makes the second keys itself, and passes on the first half of each guess. -/
def toFirst : Code (owners (pair N) n).Pub (Two R (owners (pair N) n).guessing.Reply) Unit (owners S n).Pub
    (Two R (owners S n).guessing.Reply) Unit :=
  let ask := call (R := (owners S n).guessing.Reply)
  ⟨(Fin n → S.PK × T.PK) × (Fin n → T.SK × T.SK),
   fun k => (fun s => (fun i => (k i, (s i).1), fun i => (k i, (s i).1), fun i => ((s i).2, (s i).2))) <$> left (each n fun _ => T.keygen),
   fun
    | .inl z, u => (·, u) <$> left (call z)
    | .inr (.output e), u => do
      let y ← right (ask (.output (e.1, N.a (N.id (u.1 e.1), e.2)))); let g ← left (T.eval (u.1 e.1).2 (u.2 e.1).1 (N.b (N.id (u.1 e.1), e.2)))
      pure (twin y g, u)
    | .inr (.act (.inl (.prove i x c))), u => do
      let p ← right (ask (.act (.inl (.prove i (N.a (N.id (u.1 i), x)) c.1)))); let r ← left (T.prove (u.1 i).2 (u.2 i).2 (N.b (N.id (u.1 i), x)) c.2)
      pure ((twin p.1 r.1.1, p.2, r.1.2), u.1, Function.update u.2 i ((u.2 i).1, r.2))
    | .inr (.act (.inl (.corrupt _))), u => pure (none, u)
    | .inr (.act (.inr g)), u => (·, u) <$> right (ask (.act (.inr ((g.1.1, N.a (N.id (u.1 g.1.1), g.1.2)), g.2.1)))),
   fun _ _ => pure ()⟩
/-- The reduction to the second VRF makes the first keys itself. -/
def toSecond : Code (owners (pair N) n).Pub (Two R (owners (pair N) n).guessing.Reply) Unit (owners T n).Pub
    (Two R (owners T n).guessing.Reply) Unit :=
  let ask := call (R := (owners T n).guessing.Reply)
  ⟨(Fin n → S.PK × T.PK) × (Fin n → S.SK × S.SK),
   fun k => (fun s => (fun i => ((s i).1, k i), fun i => ((s i).1, k i), fun i => ((s i).2, (s i).2))) <$> left (each n fun _ => S.keygen),
   fun
    | .inl z, u => (·, u) <$> left (call z)
    | .inr (.output e), u => do
      let y ← left (S.eval (u.1 e.1).1 (u.2 e.1).1 (N.a (N.id (u.1 e.1), e.2))); let g ← right (ask (.output (e.1, N.b (N.id (u.1 e.1), e.2))))
      pure (twin y g, u)
    | .inr (.act (.inl (.prove i x c))), u => do
      let p ← left (S.prove (u.1 i).1 (u.2 i).2 (N.a (N.id (u.1 i), x)) c.1); let r ← right (ask (.act (.inl (.prove i (N.b (N.id (u.1 i), x)) c.2))))
      pure ((twin p.1.1 r.1, p.1.2, r.2), u.1, Function.update u.2 i ((u.2 i).1, p.2))
    | .inr (.act (.inl (.corrupt _))), u => pure (none, u)
    | .inr (.act (.inr g)), u => (·, u) <$> right (ask (.act (.inr ((g.1.1, N.b (N.id (u.1 g.1.1), g.1.2)), g.2.2)))),
   fun _ _ => pure ()⟩
abbrev names (k : (owners (pair N) n).Pub) (e : Fin n × X) : N.Id × X := (N.id (k e.1), e.2)
/-- The tester as a guesser: it runs in the world of random outputs, and each of its calls of H is a guess at a pair of values. -/
def guesser {Y : Type} (μ : PMF Y) (s : Total S) (t : Total T) (A : (owners (hybrid N Y) n).Tester) : (owners (pair N) n).guessing.Player Unit :=
  let W := Normal.scheme.valued (pair N) _ fun _ _ _ => Hop.noDraw_bind (s ..).1 fun _ => Hop.noDraw_bind (t ..).1 fun _ => trivial
  (Normal.untested W fun _ _ => pure true).run ((Normal.guesser W id (names N n) μ).run (Normal.asked (T := Normal.hashed _ Y id (names N n)) A))
end
/-- The run up to guess number i, which it returns. -/
def upTo {S : System Q R} : ℕ → Prog _ (Two R S.guessing.Reply) α → Prog _ (Two R S.Reply) (List (S.Entry × S.Out))
  | _, .ret _ => .ret []
  | i, .draw p k => .draw p fun b => upTo i (k b)
  | i, .ask (.inl x) k => .ask (.inl x) fun r => upTo i (k r)
  | i, .ask (.inr (.output e)) k => .ask (.inr (.output e)) fun r => upTo i (k r)
  | i, .ask (.inr (.act (.inl a))) k => .ask (.inr (.act a)) fun r => upTo i (k r)
  | i, .ask (.inr (.peek p)) k => .ask (.inr (.peek p)) fun r => upTo i (k r)
  | 0, .ask (.inr (.act (.inr g))) _ => .ret [g]
  | i + 1, .ask (.inr (.act (.inr _))) k => upTo i (k ())
/-- The tester that challenges guess number i. -/
def testing {S : System Q R} (B : S.guessing.Player Unit) (i : ℕ) : S.Tester := (S.checks 1).run fun k => upTo i (B k)
/-- The run that keeps the log l and the guesses at fresh entries, and at its end says whether one of them was right. -/
def audit {S : System Q R} : S.Log → List (S.Entry × S.Out) → Prog _ (Two R S.guessing.Reply) α → Prog _ (Two R S.Reply) Prop
  | _, w, .ret _ => anyOf w fun g => (· = some g.2) <$> call (R := Two R S.Reply) (.inr (.output g.1))
  | l, w, .draw p k => .draw p fun b => audit l w (k b)
  | l, w, .ask (.inl x) k => .ask (.inl x) fun r => audit l w (k r)
  | l, w, .ask (.inr (.output e)) k => .ask (.inr (.output e)) fun r => audit (⟨.output e, r⟩ :: l) w (k r)
  | l, w, .ask (.inr (.act (.inl a))) k => .ask (.inr (.act a)) fun r => audit (⟨.act a, r⟩ :: l) w (k r)
  | l, w, .ask (.inr (.peek p)) k => .ask (.inr (.peek p)) fun r => audit l w (k r)
  | l, w, .ask (.inr (.act (.inr g))) k => audit l (if System.Fresh l g.1 then g :: w else w) (k ())
/-- A claim on each pair of schemes, each number of owners and each tester. -/
def Each (P : ∀ {Q X Y : Type} {R : Q → Type} {S T : Scheme Q R} (N : Naming S.toVerifier T.toVerifier X) (n : ℕ) (_ : Env Q R)
    (_ : (owners (hybrid N Y) n).Tester) (_ : (owners (pair N) n).guessing.Player Unit) (_ : ℝ), Prop) : Prop :=
  ∀ (Q X Y : Type) (R : Q → Type) (S T : Scheme Q R) (N : Naming S.toVerifier T.toVerifier X) n E (μ : PMF Y) s t A, Tabled E all →
    P N n E A (guesser N n μ s t A) (|(owners (hybrid N Y) n).pseudorandom (Normal.world E _ μ) (fun _ => μ) A| -
      Normal.clashes (S := owners (pair N) n) (names N n) E)
/-- **Pseudorandom if either value is unpredictable.** Beside the chance that two owners have one id, the advantage is at most the
chance of naming a value of the first VRF before it is shown, and at most the same chance for the second. The other VRF is arbitrary,
so its public key may hold its secret. -/
def EitherUnpredictable : Prop := Each fun {_ _ _ _ S T} N n E _ B adv =>
  adv ≤ (owners S n).guessing.chance E (System.foretells _) ((toFirst N n).run B) ∧
  adv ≤ (owners T n).guessing.chance E (System.foretells _) ((toSecond N n).run B)
/-- **Pseudorandom if either is,** at a factor q for q classical calls of H, where no value of the law η has a chance above ε. -/
def EitherPseudorandom : Prop := Each fun {_ _ _ _ S T} N n E A B adv => ∀ (q : ℕ) (ε : ℝ), 0 ≤ ε → (∀ k, Law.Calls Normal.onHash (A k) q) →
  (∀ η, Spread η ε → adv ≤ ∑ i ∈ range q, (owners S n).pseudorandom E (fun _ => η) (testing ((toFirst N n).run B) i) + q * ε) ∧
  ∀ η, Spread η ε → adv ≤ ∑ i ∈ range q, (owners T n).pseudorandom E (fun _ => η) (testing ((toSecond N n).run B) i) + q * ε
/-- **With no such factor,** if either VRF is within δ of an ideal game with values of law η and simulated proofs. -/
def EitherSimulated : Prop := Each fun {_ _ _ _ S T} N n E A B adv => ∀ (q : ℕ) (ε : ℝ), 0 ≤ ε → (∀ k, Law.Calls Normal.onHash (A k) q) →
  (∀ η (M : (owners S n).Sim), Spread η ε → adv ≤ M.delta E (fun _ => η) (fun k => audit [] [] ((toFirst N n).run B k)) + q * ε) ∧
  ∀ η (M : (owners T n).Sim), Spread η ε → adv ≤ M.delta E (fun _ => η) (fun k => audit [] [] ((toSecond N n).run B k)) + q * ε

/-! ## ECVRF -/
/-- A group of prime order ℓ with a generator B. Challenges lie below C. -/
structure Curve where
  (ℓ : ℕ) [prime : Fact ℓ.Prime] (G : Type) [g : AddCommGroup G] [m : Module (ZMod ℓ) G]
  (B : G) (line : Module.finrank (ZMod ℓ) G = 1) (base : B ≠ 0) (C : ℕ) [pos : NeZero C] (short : C ≤ ℓ)
attribute [instance] Curve.prime Curve.g Curve.m Curve.pos
namespace Curve
variable (κ : Curve) (point : M → Prog Q R κ.G)
/-- The challenge hash, beside the other oracles. -/
abbrev Hash (R : Q → Type) (M : Type) := Normal.Hash R (M × (Fin 5 → κ.G)) (Fin κ.C)
def oracles (E : Env Q R) (M : Type) : Env _ (κ.Hash R M) := Normal.world E _ (unif (Fin κ.C))
def challenge (m : M) (v : Fin 5 → κ.G) : Prog _ (κ.Hash R M) (Fin κ.C) := right (call (R := fun _ => Fin κ.C) (m, v))
def scalar (c : Fin κ.C) : ZMod κ.ℓ := c.val
/-- Steps 2 and 3 of the page, where `point` hashes m to the group. The value is Γ. -/
@[reducible] def ecvrf : Scheme _ (κ.Hash R M) where
  PK := κ.G
  SK := ZMod κ.ℓ
  In := M
  Out := κ.G
  Proof := κ.G × Fin κ.C × ZMod κ.ℓ
  Aux := Unit
  Leak := Unit
  keygen := (fun s => (s.val • κ.B, s.val)) <$> sample (unif (ZMod κ.ℓ)ˣ)
  eval _ s m := (fun P => some (s • P)) <$> left (point m)
  prove Y s m _ := do
    let P ← left (point m); let r ← sample (unif (ZMod κ.ℓ)); let c ← κ.challenge m ![Y, P, s • P, r • κ.B, r • P]
    pure ((some (s • P, c, r + κ.scalar c * s), ()), s)
  verify Y m p := do
    let P ← left (point m)
    let c ← κ.challenge m ![Y, P, p.1, p.2.2 • κ.B - κ.scalar p.2.1 • Y, p.2.2 • P - κ.scalar p.2.1 • p.1]
    pure (if c = p.2.1 ∧ Y ≠ 0 ∧ p.1 ≠ 0 then some p.1 else none)
/-- The logarithm of a key. -/
def log (Y : κ.G) : ZMod κ.ℓ := if h : ∃ s : ZMod κ.ℓ, Y = s • κ.B then h.choose else 0
/-- The true value is s P, for Y = s B. -/
def truth (h : ∀ m, NoDraw (point m)) : (κ.ecvrf point).Truth :=
  Truth.left ⟨fun Y m => (fun P => some (κ.log Y • P)) <$> point m, fun _ m => Hop.noDraw_map _ (h m)⟩
end Curve
/-- **ECVRF is unique** under all keys and for any hash to the group. One of n claims is accepted with a false Γ with chance at most W/C, for
q quantum queries to the challenge hash in d layers and h + n classical ones. -/
def EcvrfUnique : Prop := ∀ (Q M : Type) (R : Q → Type) (κ : Curve) (point : M → Prog Q R κ.G) nd E j q d h n A, Tabled E all →
  Short n A → Counted all Sum.isRight j q d h (A ()) →
  (κ.ecvrf point).wrong (κ.oracles E M) (κ.truth point nd) A ≤ work (j * q) d (h + n) / κ.C
/-- Honest proofs verify, if no input hashes to the identity. -/
def EcvrfCorrect : Prop := ∀ (Q M : Type) (R : Q → Type) (κ : Curve) (point : M → Prog Q R κ.G) E m, Tabled E all →
  (∀ m, NoDraw (point m) ∧ Leaves (· ≠ 0) (point m)) →
  (κ.ecvrf point).gapAt E m () = 0 ∧ Plain (κ.ecvrf point).toVerifier ∧ Total (κ.ecvrf point)
/-- **The hybrid is unique under any key** if the VRF S is: a fork is a fork of S, or has chance at most W/C. -/
def HybridUnique : Prop := ∀ (Q M X Y : Type) (R : Q → Type) (κ : Curve) (point : M → Prog Q R κ.G) (S : Scheme _ (κ.Hash R M))
  (N : Naming S.toVerifier (κ.ecvrf point).toVerifier X) E (μ : PMF Y) j q d h A, Tabled E all → (∀ z, Finite (R z)) →
  (∀ m, NoDraw (point m)) → Plain S.toVerifier → Counted all Normal.onHash j q d h (A ()) →
  (hybrid N Y).forks (Normal.world (κ.oracles E M) _ μ) A ≤
    S.forks (κ.oracles E M) (fun _ => (fun c => (first N c.1, c.2.1)) <$> aside (fun _ => μ) (A ())) + work (j * q) d (h + 2) / κ.C
/-- **The hybrid is unbiased** on late inputs, if keys fix the values t of the VRF S, against an owner of m keys with q quantum
queries in d layers and h classical ones. -/
def HybridUnbiased : Prop := ∀ (Q M X Y Note : Type) (R : Q → Type) (κ : Curve) (point : M → Prog Q R κ.G) (S : Scheme _ (κ.Hash R M))
  (N : Naming S.toVerifier (κ.ecvrf point).toVerifier X) E (μ : PMF Y) t (m : ℕ) (χ : PMF (Fin m → X)) want
  (A : Attacker Unit _ ((hybrid N Y).Fixes m Note) _) (ε : ℝ) q d h, Tabled E all → (∀ z, Finite (R z)) → (∀ m, NoDraw (point m)) →
  Plain S.toVerifier → 0 ≤ ε → (∀ x, Core.mass χ {xs | ∃ i, xs i = x} ≤ ε) → A.Caps Sum.isLeft 1 q d h →
  let E' := κ.oracles E M; let B := (Normal.toClaimsBy (S := checks N) (name N) μ χ).run A.shadow ()
  (hybrid N Y).steers (Normal.world E' _ μ) χ want A.shadow ≤ (hybrid N Y).allowed (Normal.world E' _ μ) χ want A.shadow μ +
    (S.wrong E' t (fun _ => List.map (first N) <$> B) + work q d (h + m) / κ.C) +
    Normal.sameName (S := checks N) (name N) μ χ E' A.shadow + √(work q d h * ε)
end Vrf.Combiner
