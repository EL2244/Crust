import Vrf.Core.Statement.Reductions
/-! # Privacy of the cascade: the game of Theorem 2, for any VRF (section 5)

The keys of the `N` generations are Core's honest users, who may be corrupted. The attacker gets all public keys at the start, picks
the provers' auxiliary inputs, and sees each label, value, proof and leak that the server makes. `H` is a random oracle with answers
of law `μ`. It reads `tag j pk`, which is `pk` on the page, and may also hold the number of the generation. -/
noncomputable section
namespace Vrf.Transparency.Cascade
open Classical Vrf.Core Quantum
open Common hiding right
variable {Q J α : Type} {R : Q → Type} (S : Scheme Q R) (N : ℕ) (asked : Bool)

abbrev users : S.Users := S.lasting N true asked
abbrev Keys : System Q R := S.system (users S N asked)
/-- A point of `H`. An input with no value is hashed with `none`. -/
abbrev Cell (J : Type) := J × S.In × Option S.Out
/-- One step of the cascade: the new label, the value, and the proof with its leak if one was made. -/
abbrev Step := S.In × Option S.Out × Option (Option S.Proof × S.Leak)
/-- The attacker's calls. -/
inductive Call (Q Z X A : Type) (N : ℕ)
  | pass (c : Q) | hash (z : Z) | insert (x : X) | lookup (x : X) (a : X → A) | rotate (a : X → A) | steal (j : Fin N)
  | challenge (x₀ x₁ : X)
abbrev Calls (J : Type) := Call Q (Cell S J) S.In S.Aux N
abbrev Reply : Calls S N J → Type
  | .pass c => R c | .hash _ => S.In | .insert _ | .challenge .. => Option S.In
  | .lookup .. | .rotate _ => Option (List (Step S)) | .steal _ => Option S.SK
abbrev Attacker (J : Type) := (Fin N → S.PK) → Prog (Calls S N J) (Reply S N) Prop
/-- Code on the oracles, the keys and `H`; and the same with a call for the label of a challenge. -/
abbrev Below (J : Type) : (Q ⊕ (Keys S N asked).Ask) ⊕ Cell S J → Type := Two (Two R (Keys S N asked).Reply) fun _ => S.In
abbrev Back (J : Type) : ((Q ⊕ (Keys S N asked).Ask) ⊕ Cell S J) ⊕ Fin N × S.In → Type := Two (Below S N asked J) fun _ => S.In
/-- `labels`: the tree of this generation. `named`: the inserted names. `looked`: the names looked up in this generation. `barred`:
both names of each challenge. `first`: the generation of the first challenge. The server never reads the last two lists: the
attacker's calls of `H`, and the inputs of the last steps of the challenges. -/
structure Books (X Z : Type) (N : ℕ) where
  (gen : Fin N) (labels named looked barred : List X) (stolen : List (Fin N)) (first : Option (Fin N))
  (hashed : List Z) (hidden : List (Fin N × X))

variable {S N} (tag : Fin N → S.PK → J) (μ : PMF S.In) (k : Fin N → S.PK)
def ask (c : (Keys S N asked).Ask) : Prog _ (Below S N asked J) ((Keys S N asked).Reply c) := left (right (call c))
/-- The step from the label `u` in generation `j`, with a proof if `a` is given. -/
def step (a : Option (S.In → S.Aux)) (j : Fin N) (u : S.In) : Prog _ (Below S N asked J) (Step S) := do
  let v ← ask asked (.output (j, u))
  let y ← right (call (R := fun _ => S.In) (tag j (k j), u, v))
  (y, v, ·) <$> a.elim (pure none) fun a => some <$> ask asked (.act (.prove j u (a u)))
/-- The label after the steps `l`, newest first. Label 0 is the name. -/
def last (x : S.In) (l : List (Step S)) : S.In := l.head?.elim x (·.1)
/-- The steps of `x` through the first `n` generations. -/
def chain (a : Option (S.In → S.Aux)) (x : S.In) : ℕ → Prog _ (Below S N asked J) (List (Step S))
  | 0 => pure []
  | n + 1 => do let l ← chain a x n; if h : n < N then (· :: l) <$> step asked tag k a ⟨n, h⟩ (last x l) else pure l
/-- The server with the bit `b`. Every refusal is `none`, and reads lists that do not depend on the bit. -/
def front (b : Bool) : (c : Calls S N J) → Books S.In (Cell S J) N →
    Prog _ (Back S N asked J) (Reply S N c × Books S.In (Cell S J) N)
  | .pass c, t => (·, t) <$> left (left (left (call c)))
  | .hash z, t => (·, { t with hashed := z :: t.hashed }) <$> left (right (call (R := fun _ => S.In) z))
  | .insert x, t => if x ∈ t.barred ∨ x ∈ t.named then pure (none, t) else
      (fun l => (some (last x l), { t with labels := t.labels ++ [last x l], named := x :: t.named })) <$>
        left (chain asked tag k none x (t.gen + 1))
  | .lookup x a, t => if x ∈ t.barred then pure (none, t) else
      (fun l => (some l, { t with looked := x :: t.looked })) <$> left (chain asked tag k (some a) x (t.gen + 1))
  | .rotate a, t => if h : t.gen.val + 1 < N then
      (fun l => (some l, { t with gen := ⟨_, h⟩, labels := l.map (·.1), looked := [] })) <$>
        left (t.labels.mapM (step asked tag k (some a) ⟨_, h⟩)) else pure (none, t)
  | .steal j, t => if j ≤ t.gen ∧ ∀ g ∈ t.first, j < g then
      (·, { t with stolen := j :: t.stolen }) <$> left (ask asked (.act (.corrupt j))) else pure (none, t)
  | .challenge x₀ x₁, t =>
      if t.gen ∈ t.stolen ∨ ∃ x ∈ [x₀, x₁], x ∈ t.barred ∨ x ∈ t.looked ∨ x ∈ t.named then pure (none, t) else do
      let x := if b then x₁ else x₀
      let u := last x (← left (chain asked tag k none x t.gen))
      let y ← right (call (R := fun _ => S.In) (t.gen, u))
      pure (some y, { t with labels := t.labels ++ [y], barred := x₀ :: x₁ :: t.barred, first := t.first.or (some t.gen),
                             hidden := (t.gen, u) :: t.hidden })
/-- The last step of a challenge is the true one, or a random label if `hide` holds. -/
def back (hide : Bool) : (c : _) → Prog _ (Below S N asked J) (Back S N asked J c)
  | .inl c => call c
  | .inr e => if hide then sample μ else (·.1) <$> step asked tag k none e.1 e.2
variable [NeZero N] (b : Bool) (A : Attacker S N J)
def run : Prog _ (Back S N asked J) (Prop × Books S.In (Cell S J) N) :=
  (A k).serve (front asked tag k b) ⟨0, [], [], [], [], [], none, [], []⟩
/-- The server and the attacker, as a player against the keys. -/
def play (hide : Bool) : (Keys S N asked).Player (Prop × Books S.In (Cell S J) N) := fun k =>
  aside (fun _ => μ) ((run asked tag k b A).via (back asked tag μ k hide))
variable (E : Env Q R)
/-- The chance that the attacker says yes. -/
def real : ℝ := (Keys S N asked).real E fun k => Prod.fst <$> play asked tag μ b A false k
/-- **The predictor for generation `t`** plays one honest key. It makes the other keys itself, runs the attacker once with random
labels for the challenges, and hands in the attacker's calls of `H` as guesses. -/
def predictor (t : Fin N) : (S.system (S.lasting 1 false asked)).Player (List ((Fin 1 × S.In) × S.Out)) :=
  (Scheme.embeds (users S N asked) t fun r : Prop × Books S.In (Cell S J) N =>
    r.2.hashed.filterMap fun z => z.2.2.map ((0, z.2.1), ·)).run (play asked tag μ b A true)
/-- The chance that the last step of a challenge has no value. It is zero if `eval` always gives one. -/
def gap : ℝ := (Keys S N asked).chance E
  (fun r s => anyOf r.2.hidden fun e => (· = none) <$> (Keys S N asked).output s.1 e s.2.1) (play asked tag μ b A true)
/-- The chance that two generations have one tag. It is zero if the tag holds the number. -/
def clash : ℝ := E.Pr ((fun y => ¬ Function.Injective fun j => tag j (y.1 j)) <$> (Keys S N asked).start)
/-- The calls that make a label. -/
def hashes : ((Q ⊕ (Keys S N asked).Ask) ⊕ Cell S J) ⊕ Fin N × S.In → Bool | .inl (.inl _) => false | _ => true

/-- **Privacy of the cascade.** The attacker calls `H` at most `h` times, the whole run makes at most `q` labels and hashes, and no
label has a chance above `γ`. The advantage is at most `2N` chances of predicting with `h` guesses, `q² γ` for collisions, `gap`
for each bit, and `clash`. -/
def Privacy : Prop := ∀ (Q J : Type) (R : Q → Type) (S : Scheme Q R) (N : ℕ) [NeZero N] (asked : Bool) (tag : Fin N → S.PK → J)
    (μ : PMF S.In) (A : Attacker S N J) (E : Env Q R) (γ : ℝ) (h q : ℕ),
  Tabled E (fun _ => true) → (∀ pk k x, NoDraw (S.eval pk k x)) → Spread μ γ →
  (∀ k, Law.Calls (· matches .hash _) (A k) h) → (∀ k b, Law.Calls (hashes asked) (run asked tag k b A) q) →
  let one := S.system (S.lasting 1 false asked)
  |real asked tag μ false A E - real asked tag μ true A E| ≤
    ∑ b, (∑ t, one.chance E (one.predicts h) (predictor asked tag μ b A t) + gap asked tag μ b A E) + q ^ 2 * γ + clash asked tag E
/-- With `n` insertions, lookups and challenges, `q = h + 2nN` serves. The run calls the oracles as often as the attacker does, and
makes at most `4nN` requests to the keys beside the thefts. -/
def Counts : Prop := ∀ (Q J : Type) (R : Q → Type) (S : Scheme Q R) (N : ℕ) [NeZero N] (asked : Bool) (tag : Fin N → S.PK → J)
    (μ : PMF S.In) (A : Attacker S N J) (k : Fin N → S.PK) (b hide : Bool) (n m : ℕ),
  Law.Calls (fun | .insert _ | .lookup .. | .challenge .. => true | _ => false) (A k) n →
  (Law.Calls (· matches .hash _) (A k) m → Law.Calls (hashes asked) (run asked tag k b A) (m + 2 * n * N)) ∧
  (Law.Calls (· matches .pass _) (A k) m → Law.Calls Sum.isLeft (play asked tag μ b A hide k) m) ∧
  (Law.Calls (· matches .steal _) (A k) m → Law.Calls Sum.isRight (play asked tag μ b A hide k) (m + 4 * n * N))
end Vrf.Transparency.Cascade
