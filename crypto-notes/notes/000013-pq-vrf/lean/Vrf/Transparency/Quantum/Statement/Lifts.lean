import Vrf.Transparency.Quantum.Statement.Privacy
/-! # The reductions of Theorem 2 keep superposition, and the bound from hiding -/
noncomputable section
namespace Vrf.Transparency.Post
open Classical Common Vrf.Nizk Vrf.Core Vrf.Qrom
variable {G X U Y Key Pub Z P S α : Type} {R : G → Type} {V : Z → Type} {N : ℕ}

/-- Marks on the calls of a front and of a distinguisher. -/
def onPass {H : Type} : Back H X S N → Bool | .pass _ => true | _ => false
def onMark {H : Type} (o : H → Bool) : Back H X S N → Bool | .pass c => o c | _ => false
def onPub {H : Type} : Back H X S N → Bool | .pub .. => true | _ => false
def onLabel {H : Type} : Back H X S N → Bool | .label .. => true | _ => false
def onProve {H : Type} : Back H X S N → Bool | .prove .. => true | _ => false
def toMark {H : Type} (o : H → Bool) (r : Bool) : Tell H X ⊕ Key → Bool | .inl (.pass c) => o c | .inl (.label _) => r | _ => false
def toPub {H : Type} : Tell H X ⊕ Key → Bool | .inl .pub => true | _ => false
/-- A quantum attacker plays `A`, with `q` queries in `d` rounds and `h` classical ones to the oracles that `o` marks. All
oracles may be called in superposition, and all other calls are classical. -/
def Queries (o : (G ⊕ X) ⊕ Z → Bool) (q d h : ℕ) (A : Attacker R X U Y Key Pub V P N) : Prop :=
  Counted (· matches .pass _) (fun | .pass c => o c | _ => false) 1 q d h A
/-- The same for a front, which asks for `a` public keys, `m` labels and `n` proofs. -/
structure Fronts (o : (G ⊕ X) ⊕ Z → Bool) (q d h a m n : ℕ) (F : Front R X U Y Key Pub V P S N α) : Prop where
  counted : Counted onPass (onMark o) 1 q d h F
  (pubs : Law.Calls onPub F a) (labels : Law.Calls onLabel F m) (proofs : Law.Calls onProve F n)
/-- A key takes at most `k` marked calls, and an input `i`. -/
def Takes (L : Labelling R U Y Key Pub) (o : (G ⊕ X) ⊕ Z → Bool) (k i : ℕ) : Prop :=
  (∀ j, Law.Calls (o <| .inl <| .inl ·) (L.keygen j) k ∧ Law.Calls (o <| .inl <| .inl ·) (L.fake j) k) ∧ ∀ x, (o (.inl (.inr x))).toNat ≤ i

/-- The front of the game adds one hash for each input of at most `l` lookups of at most `D` inputs, and asks for `N` keys. -/
def RunLifts : Prop := ∀ (G X U Y Key Pub Z P : Type) (R : G → Type) (V : Z → Type) [∀ g, Nonempty (R g)] [Nonempty U]
    [∀ z, Nonempty (V z)] (N : ℕ) [NeZero N] (cut : List (Y × Y) → List (List (Y × Y))) (b : Bool) (A : Attacker R X U Y Key Pub V P N)
    o (q d h i l D m n : ℕ), Queries o q d h A → (∀ x, (o (.inl (.inr x))).toNat ≤ i) →
  (i ≠ 0 → Law.Calls (· matches .lookup _) A l ∧ Law.Calls (fun | .lookup xs => D < xs.length | _ => false) A 0) →
  Law.Calls onLabel (run cut b A) m → Law.Calls onProve (run cut b A) n →
  Fronts o q d (h + i * D * l) N m n (run cut b A)
/-- **Lifts.** Against hiding the counts stay. The distinguisher for a generation makes one test for each query to the oracles of
the proofs at most, one call for each query that it passes on, and classical calls for keys, labels and simulated proofs. With `r`
its requests for labels count too. -/
def Lifts : Prop := ∀ (G X U Y Key Pub Z P K S α : Type) (R : G → Type) (V : Z → Type) [∀ g, Nonempty (R g)] [Nonempty U]
    [∀ z, Nonempty (V z)] [Nonempty Y] [Nonempty Pub] [Nonempty α] (N : ℕ) (L : Labelling R U Y Key Pub) (rel : S → Key × Key → Prop)
    (Γ : System rel V P K) (T : Tester S (Key × Key) P V) (pubs : S → List Pub) (keep two : Bool) (t q d h a m n : ℕ),
  (∀ (F : Front R X U Y Key Pub V P S N α) o, Fronts o q d h a m n F → Fronts o q d h a m n (stored keep F)) ∧
  (∀ F : Front R X U Y Key Pub V P S N Prop, Fronts Sum.isRight q d h a m n F → Vole.Plays 1 q d h n (asker L pubs F)) ∧
  ∀ F : Front R X U Y Key Pub V P S N α,
  (Fronts Sum.isRight q d h a m n F → Counted Prober.oracle Sum.isRight 1 q d h (teller L T two t F)) ∧
  ∀ o k i, Fronts o q d h a m n F → Takes L o k i →
    (∀ np, (∀ s w, Law.Calls (o <| .inr ·) (Γ.prove s w) np) →
      Counted all o 1 q d (h + k * a + (k + i) * m + np * n) (namer L Γ pubs keep F)) ∧
    (∀ ns (r : Bool), (∀ s u, Law.Calls (o <| .inr ·) (T.simulate s u) ns) → r.toNat ≤ i →
      Counted Prober.oracle (toMark o r) 1 q d (h + k * a + (k + i) * m + ns * n)
        (teller L T two t F)) ∧
    Law.Calls toPub (teller L T two t F) a ∧ Law.Calls (toMark (fun _ => false) true) (teller L T two t F) m

/-- The chance that an honest public key of generation `j` has a second key. -/
def lonely (L : Labelling R U Y Key Pub) (W : Env ((G ⊕ X) ⊕ Z) (Hashes R X U V)) (j : ℕ) : ℝ :=
  W.Pr ((Double L.opens ·.2) <$> left (left (L.keygen j)))
/-- **Theorem 2 from hiding,** for `q` quantum queries in `d` rounds and `h` classical ones to the oracles of the proofs, and `n`
proofs. Queries to the other oracles are free here. On steady oracles the term for second keys is that of key generation alone. -/
def PrivacyBound : Prop := ∀ (G X U Y Key Pub Z P K : Type) (R : G → Type) (V : Z → Type) [∀ g, Nonempty (R g)] [Nonempty U] [Countable U]
    [∀ z, Nonempty (V z)] [Nonempty Y] [Nonempty Pub] (N : ℕ) [NeZero N] (L : Labelling R U Y Key Pub) (Γ : System L.rel V P K)
    (T : Tester _ (Key × Key) P V) (keep : Bool) (cut : List (Y × Y) → List (List (Y × Y))) (E : Env G R) (νX : X → PMF U)
    (E₀ : Env Z V) (ε : ℕ → ℕ → ℕ → ℕ → ℝ) (q d h n : ℕ) (A : Attacker R X U Y Key Pub V P N),
  let W := world E νX E₀
  let F b := stored keep (run cut b A)
  (∀ l, ∀ s ∈ cut l, s ⊆ l) → Hides Γ T E₀ keep ε → Math.Steady E → Math.Steady W → Queries Sum.isRight q d h A →
  (∀ b, Law.Calls onProve (run cut b A) n) →
  |W.Pr (L.real Γ (Prod.fst <$> F false)) - W.Pr (L.real Γ (Prod.fst <$> F true))| ≤ 2 * ε q d h n + 2 * ∑ j : Fin N, lonely L W j +
    ∑ b, ∑ two, ∑ t : Fin N, |fresh L W t (teller L T two t ((fun r => r.1 ∧ (two → r.2 = some t)) <$> F b))|
end Vrf.Transparency.Post
