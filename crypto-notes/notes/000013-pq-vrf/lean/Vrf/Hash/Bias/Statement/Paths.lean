import Quantum.Textbook.Statement
/-! # Bias: schemes that open an input along a path of hashes

The class holds the schemes whose proof opens an input to a secret by hashes that lead to the key, and whose output hashes
the key, the input and the secret. The owner makes any key. It wins if the outputs that it shows hold a wanted list. -/
noncomputable section
namespace Vrf.Hash.Bias
open Classical Common Quantum Quantum.Textbook
variable {X Y Key In Lab O Show K B Q α : Type} {R : Q → Type}

/-- The result of a program that draws nothing at the fixed hash H, with the points that it hashes. -/
def run (H : X → Y) : Program X Y α → Option (α × List X)
  | .ret a => some (a, [])
  | .draw .. => none
  | .ask x k => (run H (k (H x))).map fun r => (r.1, x :: r.2)
/-- The points under a key and an input are digests (Dg) and outputs, which hold a secret (Sec). All other points are plain.
`opens` checks that a proof opens an input to a secret. `feeds x y t` says that y, as the hash of x, is a node in t. -/
structure Paths (X Y Key In : Type) where
  (Dg Sec Pf : Type) (keyed : (Key × In) × (Dg ⊕ Sec) ↪ X)
  (opens : Key × In → Sec → Pf → Program X Y Bool) (feeds : X → Y → X ⊕ Key → Prop)
namespace Paths
variable (S : Paths X Y Key In)
def Plain (x : X) : Prop := x ∉ Set.range S.keyed
/-- Some proof opens a to s, and its check hashes the points T. -/
def Opens (H : X → Y) (a : Key × In) (s : S.Sec) (T : List X) : Prop := ∃ π, run H (S.opens a s π) = some (true, T)
/-- An opening reads plain points and its own digests. Each plain hash feeds the key or a plain point of the opening. Two
openings of one input give one secret or a collision. A random answer feeds a given place with chance at most γ. -/
structure Ok [Fintype Y] [Nonempty Y] (γ : ℝ) : Prop where
  finite : Finite S.Dg ∧ Finite S.Sec ∧ Nonempty S.Sec
  reads : ∀ H a s T, S.Opens H a s T → ∀ x ∈ T, S.Plain x ∨ ∃ d, x = S.keyed (a, .inl d)
  linked : ∀ H a s T, S.Opens H a s T → ∀ x ∈ T, S.Plain x →
    S.feeds x (H x) (.inr a.1) ∨ ∃ x' ∈ T, S.Plain x' ∧ S.feeds x (H x) (.inl x')
  binds : ∀ H a s T s' T', S.Opens H a s T → S.Opens H a s' T' → s = s' ∨
    ∃ x ∈ T ++ T', ∃ x' ∈ T ++ T', S.Plain x ∧ S.Plain x' ∧ x ≠ x' ∧ H x = H x'
  rare : 0 ≤ γ ∧ ∀ x t, pr (unif Y) (S.feeds x · t) ≤ γ
/-- The points T hold the output point of a with the hash y, and the plain points of an opening to its secret. -/
def Backs (H : X → Y) (T : List X) (a : Key × In) (y : Y) : Prop := ∃ s T', S.keyed (a, .inr s) ∈ T ∧
  H (S.keyed (a, .inr s)) = y ∧ S.Opens H a s T' ∧ ∀ x ∈ T', S.Plain x → x ∈ T
/-- A verifier V returns outputs under labels, and `place` gives a label's key and input. At each hash V has the value of
a program with no draw and at most n calls, whose points back each output. -/
def Checks (n : ℕ) (place : Lab → Option (Key × In)) (V : Program X Y (List (Lab × Y))) : Prop :=
  ∃ V', (∀ H, fixed H V = fixed H V') ∧ Law.Plain (fun _ => true) V' n ∧
    ∀ H L T, run H V' = some (L, T) → ∀ z ∈ L, ∃ a ∈ place z.1, S.Backs H T a z.2
end Paths

/-! ## Games -/
/-- A bound for programs with q calls of the oracle, and one for quantum adversaries with q calls in all. Claims join the
two by And. Controls take one alone. -/
def Both (o : Q → Bool) (classical quantum : Prog Q R α → ℕ → Prop) (join : Prop → Prop → Prop := And) : Prop :=
  join (∀ A q, Law.Calls o A q → classical A q)
    (∀ (A : Attacker Unit Q R α) q d h, A.Caps o 1 q d h → quantum (A.shadow ()) (q + h))
/-- The list L holds a wanted list. -/
def Holds (W : List (Lab × O) → Prop) (L : List (Lab × O)) : Prop := ∃ w, W w ∧ w ⊆ L
/-- The function f holds a wanted list. -/
def Meets (W : List (Lab × O) → Prop) (f : Lab → O) : Prop := ∃ w, W w ∧ ∀ z ∈ w, f z.1 = z.2
variable [Fintype Y] [Nonempty Y] [Fintype Lab] [Fintype O] [Nonempty O]
/-- **Any key.** The owner shows outputs under keys of its choice, and those under one key hold a list wanted for it. -/
def shows (V : Show → Program X Y (List ((Key × In) × O))) (W : Key → List (In × O) → Prop) (A : Program X Y Show) : ℝ :=
  pr (random (A >>= V)) fun L => ∃ pk w, W pk w ∧ ∀ z ∈ w, ((pk, z.1), z.2) ∈ L
abbrev Owner (X Y K B : Type) := Prog (X ⊕ K) (Two (fun _ => Y) fun _ => B)
/-- The owner's first message k registers, and gets a draw from β k. Later messages get the same draw. -/
def register (β : K → PMF B) : (c : X ⊕ K) → Option (K × B) → Program X Y (Two (fun _ => Y) (fun _ => B) c × Option (K × B))
  | .inl x, s => (·, s) <$> call x
  | .inr k, s => s.elim ((fun b => (b, some (k, b))) <$> sample (β k)) fun f => pure (f.2, s)
def late (β : K → PMF B) (last : K × B → Show → Program X Y Prop) (A : Owner X Y K B Show) : ℝ :=
  pr (random do let r ← A.serve (register β) none; r.2.elim (pure False) (last · r.1)) id
variable (β : K → PMF B) (V : K × B → Show → Program X Y (List (Lab × O))) (W : K × B → List (Lab × O) → Prop)
/-- **Late inputs.** The owner registers, gets the draw, and shows outputs. -/
def steers : Owner X Y K B Show → ℝ := late β fun f σ => Holds (W f) <$> V f σ
/-- The same run, where a random function gives the outputs. -/
def allowed : Owner X Y K B Show → ℝ := late β fun f _ => Meets (W f) <$> sample (unif (Lab → O))

/-! ## Claims
N counts the owner's calls, the verifier's n calls and the a registered keys. c is the chance that an answer equals a given
earlier answer or feeds a given earlier point. -/
def AnyKey : Prop := ∀ (X Y Key In Show : Type) [Fintype Y] [Nonempty Y] [Fintype In] (S : Paths X Y Key In)
  (V : Show → Program X Y (List ((Key × In) × Y))) (W : Key → List (In × Y) → Prop) (n : ℕ) (γ ε : ℝ),
  S.Ok γ → (∀ σ, S.Checks n some (V σ)) → 0 ≤ ε →
  (∀ pk, ¬ W pk [] ∧ pr (unif (In → Y)) (Meets (W pk)) ≤ ε) → let c := 1 / Fintype.card Y + γ
  Both (fun _ => true) (fun A q => let N : ℝ := q + n; shows V W A ≤ N * ε + N ^ 2 * c)
    fun A q => let N : ℝ := q + n; shows V W A ≤ 10 * N ^ 2 * ε + 10 * N ^ 3 * c
/-- The bounds on late inputs, where P is the owner's chance and e the chance under a random function. -/
def Within (N c μ : ℝ) (quantum : Bool) (P e : ℝ) : Prop :=
  if quantum then √P ≤ √e + √(10 * N ^ 3 * c) + 2 * √(N * μ) else P ≤ e + N ^ 2 * c + N * μ
/-- Labels have different places, under at most a keys that the registration fixes. The draw puts a label at a given place
with chance at most μ. -/
def Late : Prop := ∀ (X Y Key In Lab Show K B : Type) [Fintype Y] [Nonempty Y] [Fintype Lab] (S : Paths X Y Key In)
  (β : K → PMF B) (place : K × B → Lab → Option (Key × In)) (V : K × B → Show → Program X Y (List (Lab × Y)))
  (W : K × B → List (Lab × Y) → Prop) (n a : ℕ) (γ μ : ℝ), S.Ok γ → (∀ f σ, S.Checks n (place f) (V f σ)) →
  (∀ f l l' u, u ∈ place f l → u ∈ place f l' → l = l') →
  (∀ k, ∃ keys : Finset Key, keys.card ≤ a ∧ ∀ b l, ∀ u ∈ place (k, b) l, u.1 ∈ keys) →
  (∀ k u, pr (β k) (fun b => ∃ l, u ∈ place (k, b) l) ≤ μ) → 0 ≤ μ → let c := 1 / Fintype.card Y + γ
  Both Sum.isLeft (fun A q => Within (q + n + a) c μ false (steers β V W A) (allowed β W A))
    fun A q => Within (q + n + a) c μ true (steers β V W A) (allowed β W A)
end Vrf.Hash.Bias
