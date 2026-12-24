import Vrf.Transparency.Statement.CascadePrivacy
/-! # The cascade has a simulator, also against theft (section 5)

The simulator holds real keys, publishes a random label for an insertion, and programs `H` when it learns the name. This is what
Lemma 2 denies to the permutations. Any key may be stolen at any time. -/
noncomputable section
namespace Vrf.Transparency.Cascade
open Classical Vrf.Core Quantum
open Common hiding right
variable {Q J α : Type} {R : Q → Type} (S : Scheme Q R) (N : ℕ) (asked : Bool)

/-- What the simulator hears. An insertion shows its name only if `told`. A lookup or theft brings `news`: names, each with the
generation of its insertion and the label published then. -/
inductive Leak (Q Z X A : Type) (N : ℕ)
  | pass (c : Q) | hash (z : Z) | insert (g : Fin N) (told : Option X) | lookup (g : Fin N) (x : X) (a : X → A) (news : List (X × Fin N × X))
  | rotate (g : Fin N) (a : X → A) | steal (j : Fin N) (news : List (X × Fin N × X))
abbrev Heard {J : Type} : Leak Q (Cell S J) S.In S.Aux N → Type
  | .pass c => R c | .hash _ | .insert .. => S.In | .lookup .. | .rotate .. => List (Step S) | .steal .. => Option S.SK
/-- The directory's lists, as in `Books`, and the insertions of which the simulator was not told. -/
structure Desk (X : Type) (N : ℕ) where
  (gen : Fin N) (named looked : List X) (stolen : List (Fin N)) (secret : List (X × Fin N × X))
variable {S N}
/-- **The leakage.** An insertion is told if the name was looked up in this generation or the present key is stolen. A lookup opens
its own name, and a theft the names inserted under the stolen key. -/
def leaks : (c : Calls S N J) → Desk S.In N → Prog _ (Heard S N (J := J)) (Reply S N c × Desk S.In N)
  | .pass c, t => (·, t) <$> call (Leak.pass c)
  | .hash z, t => (·, t) <$> call (Leak.hash z)
  | .insert x, t => if x ∈ t.named then pure (none, t) else if x ∈ t.looked ∨ t.gen ∈ t.stolen then
      (fun y => (some y, { t with named := x :: t.named })) <$> call (Leak.insert t.gen (some x)) else
      (fun y : S.In => (some y, { t with named := x :: t.named, secret := (x, t.gen, y) :: t.secret })) <$> call (Leak.insert t.gen none)
  | .lookup x a, t => (fun l => (some l, { t with looked := x :: t.looked, secret := t.secret.filter (·.1 ≠ x) })) <$>
      call (Leak.lookup t.gen x a (t.secret.filter (·.1 = x)))
  | .rotate a, t => if h : t.gen.val + 1 < N then
      (fun l => (some l, { t with gen := ⟨_, h⟩, looked := [] })) <$> call (Leak.rotate ⟨_, h⟩ a) else pure (none, t)
  | .steal j, t => if j ≤ t.gen then (·, { t with stolen := j :: t.stolen, secret := t.secret.filter (·.2.1 ≠ j) }) <$>
      call (Leak.steal j (t.secret.filter (·.2.1 = j))) else pure (none, t)
  | .challenge .., t => pure (none, t)
variable (tag : Fin N → S.PK → J) (μ : PMF S.In) (k : Fin N → S.PK)
/-- Code on the programmed hash. -/
def patched (set : Cell S J → Option S.In) (p : Prog _ (Below S N asked J) α) : Prog _ (Below S N asked J) α :=
  p.via fun | .inl c => call (Sum.inl c) | .inr z => (set z).elim (call (Sum.inr z)) pure
/-- Program the point of the last step of a name to its published label. -/
def learn (set : Cell S J → Option S.In) (r : S.In × Fin N × S.In) : Prog _ (Below S N asked J) (Cell S J → Option S.In) := do
  let u := last r.1 (← patched asked set (chain asked tag k none r.1 r.2.1))
  (fun v => Function.update set (tag r.2.1 (k r.2.1), u, v) (some r.2.2)) <$> ask asked (.output (r.2.1, u))
/-- **The simulator** keeps the labels of this generation and the programmed points. -/
def simulator : (c : Leak Q (Cell S J) S.In S.Aux N) → List S.In × (Cell S J → Option S.In) →
    Prog _ (Below S N asked J) (Heard S N c × List S.In × (Cell S J → Option S.In))
  | .pass c, s => (·, s) <$> left (left (call c))
  | .hash z, s => (·, s) <$> patched asked s.2 (right (call (R := fun _ => S.In) z))
  | .insert g told, s => (fun y => (y, s.1 ++ [y], s.2)) <$>
      told.elim (sample μ) fun x => last x <$> patched asked s.2 (chain asked tag k none x (g + 1))
  | .lookup g x a news, s => do
      let set ← news.foldlM (learn asked tag k) s.2
      (·, s.1, set) <$> patched asked set (chain asked tag k (some a) x (g + 1))
  | .rotate g a, s => (fun l => (l, l.map (·.1), s.2)) <$> patched asked s.2 (s.1.mapM (step asked tag k (some a) g))
  | .steal j news, s => do
      let set ← news.foldlM (learn asked tag k) s.2
      (·, s.1, set) <$> ask asked (.act (.corrupt j))
variable [NeZero N]
/-- The directory, the simulator and a program above them, as a player against the keys. -/
def simulated (A : (Fin N → S.PK) → Prog (Calls S N J) (Reply S N) α) : (Keys S N asked).Player α := fun k => aside (fun _ => μ)
  (Prod.fst <$> (Prod.fst <$> (A k).serve leaks ⟨0, [], [], [], []⟩).serve (simulator asked tag μ k) ([], fun _ => none))
/-- This game has no challenges. -/
def plain (A : Attacker S N J) : Attacker S N J := fun k => (A k).via fun | .challenge .. => pure none | c => call c

/-! ## The player that guesses in time -/
/-- One honest key, which may be stolen. -/
abbrev One (S : Scheme Q R) (asked : Bool) : System Q R := S.system (S.lasting 1 true asked)
omit [NeZero N] in
/-- The simulator, which first hands on the point of each call of `H` by the attacker. -/
def telling (c : Leak Q (Cell S J) S.In S.Aux N) (s : List S.In × (Cell S J → Option S.In)) :
    Prog _ (Two (Below S N asked J) fun _ : Cell S J => Unit) (Heard S N c × List S.In × (Cell S J → Option S.In)) := do
  if let .hash z := c then right (call (R := fun _ => Unit) z)
  left (simulator asked tag μ k c s)
omit [NeZero N] in
/-- Requests to key `t` go to the honest key, and the other keys are played here. A point that is handed on becomes a guess. -/
def relay (t : Fin N) : (c : _) → (Keys S N asked).State → Prog _ (Two (Two R (One S asked).guessing.Reply) fun _ : Cell S J => S.In)
    (Two (Below S N asked J) (fun _ : Cell S J => Unit) c × (Keys S N asked).State)
  | .inl (.inl c), s => left ((Scheme.stands (users S N asked) t c s).via fun c => Prod.fst <$> ((One S asked).hands 0).host c ())
  | .inl (.inr z), s => (·, s) <$> right (call (R := fun _ => S.In) z)
  | .inr z, s => (·, s) <$> z.2.2.elim (pure ()) fun v =>
      left (right (call (R := (One S asked).guessing.Reply) (.act (.inr ((0, z.2.1), v)))))
/-- **The predictor for generation `t`** plays the honest key, makes the others, runs the attacker once above the simulator, and
hands in each of its calls of `H` as a guess at the time of the call. -/
def foreteller (A : Attacker S N J) (t : Fin N) : (One S asked).guessing.Player Unit := fun pk => do
  let y ← left (Scheme.seat (users S N asked) t pk)
  aside (fun _ => μ) ((fun _ => ()) <$> (((A y.1).serve leaks ⟨0, [], [], [], []⟩).serve (telling asked tag μ y.1)
    ([], fun _ => none)).serve (relay asked t) y.2)
/-- **Simulation.** If every input has a value, then against `h` calls of `H` and `n` insertions and lookups the simulator errs by at
most `N` chances of a right guess in time, a birthday term and the chance of equal tags. A guess counts if it precedes the output,
the opening of its input and the theft of the key. -/
def Simulated : Prop := ∀ (Q J : Type) (R : Q → Type) (S : Scheme Q R) (N : ℕ) [NeZero N] (asked : Bool) (tag : Fin N → S.PK → J)
    (μ : PMF S.In) (A : Attacker S N J) (E : Env Q R) (γ : ℝ) (h n : ℕ),
  Tabled E (fun _ => true) → (∀ pk k x, NoDraw (S.eval pk k x) ∧ Leaves (· ≠ none) (S.eval pk k x)) → Spread μ γ →
  (∀ k, Law.Calls (· matches .hash _) (A k) h) → (∀ k, Law.Calls (fun | .insert _ | .lookup .. => true | _ => false) (A k) n) →
  |real asked tag μ false (plain A) E - (Keys S N asked).real E (simulated asked tag μ A)| ≤
    ∑ t, (One S asked).guessing.chance E (One S asked).foretells (foreteller asked tag μ A t) +
      (h + 3 * n * N) ^ 2 / 2 * γ + clash asked tag E
/-- The simulator calls the oracles as often as the program above it does, and with `n` insertions and lookups it makes at most
`6nN` requests to the keys beside the thefts. -/
def SimulatorCounts : Prop := ∀ (Q J α : Type) (R : Q → Type) (S : Scheme Q R) (N : ℕ) [NeZero N] (asked : Bool) (tag : Fin N → S.PK → J)
    (μ : PMF S.In) (A : (Fin N → S.PK) → Prog (Calls S N J) (Reply S N) α) (k : Fin N → S.PK) (n m : ℕ),
  Law.Calls (fun | .insert _ | .lookup .. => true | _ => false) (A k) n →
  (Law.Calls (· matches .pass _) (A k) m → Law.Calls Sum.isLeft (simulated asked tag μ A k) m) ∧
  (Law.Calls (· matches .steal _) (A k) m → Law.Calls Sum.isRight (simulated asked tag μ A k) (m + 6 * n * N))
/-- The predictor guesses at most as often as the attacker calls `H`, asks for at most `6nN` outputs and proofs, and steals at most as
often as the attacker. Beside the attacker's oracle calls it makes those of `N` keys and of `6nN` outputs and proofs. -/
def ForetellerCounts : Prop := ∀ (Q J : Type) (R : Q → Type) (S : Scheme Q R) (N : ℕ) [NeZero N] (asked : Bool) (tag : Fin N → S.PK → J)
    (μ : PMF S.In) (A : Attacker S N J) (t : Fin N) (pk : Fin 1 → S.PK) (n m c w : ℕ), let B := foreteller asked tag μ A t pk
  ((∀ k, Law.Calls (· matches .hash _) (A k) m) → Law.Calls (· matches .inr (.act (.inr _))) B m) ∧
  ((∀ k, Law.Calls (fun | .insert _ | .lookup .. => true | _ => false) (A k) n) →
    ((∀ k, Law.Calls (· matches .steal _) (A k) m) → Law.Calls (· matches .inr (.act (.inl (.corrupt _)))) B m) ∧
    Law.Calls (fun | .inr (.output _) | .inr (.act (.inl (.prove ..))) => true | _ => false) B (6 * n * N) ∧
    (S.Costs c w → (∀ k, Law.Calls (· matches .pass _) (A k) m) → Law.Calls Sum.isLeft B (m + N * c + 6 * n * N * w)))
end Vrf.Transparency.Cascade
