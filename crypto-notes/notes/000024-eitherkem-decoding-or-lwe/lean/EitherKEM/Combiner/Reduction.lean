import EitherKEM.Combiner.SecondCiphertexts
/-!
# Two attackers on the hard component (Step 1 of Theorem 10.4)

Each of the two receives a public key and challenges of the hard component, runs the other component itself, and lets
Eve attack the hybrid. The first gives her the hashes of the component keys as the shared keys, and the second gives her
strings of its own. Here we say what they do. `Cost.lean` shows that programs can do it.
-/
noncomputable section
namespace EitherKEM.Combiner
open Classical Sum ShannonKEM.KEM
open ShannonKEM (Bits)
variable {P : Params} {Coins PK CT Coins' PK' CT' Aux X Y : Type} {J h d : ℕ}

/-- Two components and a final hash. The problem of the first component is the one that is assumed to be hard. -/
structure Hybrid (P : Params) (Coins PK CT Coins' PK' CT' Aux : Type) where
  hard : Component P Coins PK CT
  other : Component P Coins' PK' CT'
  /-- The shared key is the hash of the two component keys and of `aux`. -/
  final : Region P (Key P × Key P × Bits Aux) (Fin P.keyLength)
  aux : Bits (PK ⊕ PK') → Bits (CT ⊕ CT') → Bits Aux
  {domains domains' : List ℕ}
  hard_uses : hard.Uses domains
  other_uses : other.Uses domains'
  heads : Heads other domains'
  /-- The three use different domains of the hash function. -/
  separate : final.domain ∉ domains ∧ final.domain ∉ domains' ∧ ∀ domain ∈ domains', domain ∉ domains

/-- The answer to a decapsulation query: two validity bits and a shared key. -/
abbrev Answer (P : Params) : Type := Bits ((Unit ⊕ Unit) ⊕ Fin P.keyLength)

/-- Eve's acceptance probability, given the public key, both secrets ζ, the challenges, their keys and her oracles. -/
abbrev Eve (P : Params) (PK CT : Type) (J : ℕ) : Type :=
  Bits PK → Seed × Seed → (Fin J → Bits CT) → (Fin J → Key P) → P.Hash → (Bits CT → Answer P) → ℝ

/-- The first challenge that equals `x`, if there is one. -/
def firstMatch (challenge : Fin J → X) (x : X) : Option (Fin J) := Fin.find? (challenge · = x)

theorem of_firstMatch_some {challenge : Fin J → X} {x c} (found : firstMatch challenge x = some c) :
    challenge c = x := of_decide_eq_true (Fin.find?_eq_some_iff.1 found).1

theorem of_firstMatch_none {challenge : Fin J → X} {x} (new : firstMatch challenge x = none) :
    ∀ c, challenge c ≠ x := fun c => of_decide_eq_false (Fin.find?_eq_none_iff.1 new c)

/-- The paper's ψ_c(y): the hash of the key of challenge `c` and a string `y`. -/
def keyed (hash : Key P × Y → Key P) (key : Fin J → Key P) (p : Fin J × Y) : Key P := hash (key p.1, p.2)

/-- The input of an attacker on one component, cut into its parts. -/
def View.ofInput (y : Bits (Input P PK (Fin 320) CT J)) : View P PK CT J where
  pk i := y (inl i)
  ζ i := y (inr (inl i))
  ct c i := y (inr (inr (c, inl i)))
  key c i := y (inr (inr (c, inr i)))

/-- What that attacker knows of the run: its view, and its decapsulation oracle. -/
def View.withOracle (a : View P PK CT J) (oracle : Bits CT → Bits (Unit ⊕ Fin P.keyLength)) : Run P PK CT J :=
  ⟨a, fun q => (oracle q ∘ inl, oracle q ∘ inr)⟩

/-- An attacker on one component does not care how its oracle answers the challenges. -/
def IgnoresChallenges (accepts : (queries P CT Unit h d).Oracles → Bits (Input P PK (Fin 320) CT J) → ℝ) : Prop :=
  ∀ (O O' : (queries P CT Unit h d).Oracles) y, O .hash = O' .hash →
    (∀ q : Bits CT, (∀ c, (View.ofInput y).ct c ≠ q) → O .decaps q = O' .decaps q) →
    accepts O y = accepts O' y

namespace Hybrid
variable (S : Hybrid P Coins PK CT Coins' PK' CT' Aux)

/-- The hybrid as a key encapsulation mechanism. -/
def kem := hybrid S.hard S.other fun H pk ct key key' => S.final.read H (key, key', S.aux pk ct)

/-! ## Answering a decapsulation query

Below, `a` is the run of the hard component and `b` that of the other. The second part of the query `ct` has already
been decapsulated, with the result `opened`. -/

/-- The answer in the real game. -/
def honestAnswer (hash : Key P × Key P × Bits Aux → Key P) (a : Run P PK CT J) :
    Answering P PK' CT' J (Bits (CT ⊕ CT')) (Answer P) := fun b ct opened =>
  if ∃ c, a.ct c ⧺ b.ct c = ct then 0
  else ((a.decaps (ct ∘ inl)).1 ⧺ opened.1) ⧺ hash ((a.decaps (ct ∘ inl)).2, opened.2, S.aux (a.pk ⧺ b.pk) ct)

/-- The query is *mixed* if its first part belongs to a challenge `c`. The attackers cannot have that part decapsulated.
They use `ψ` instead, and answer zero if the second part has the key of the same challenge. -/
def stagedAnswer (hash : Key P × Key P × Bits Aux → Key P) (ψ : Fin J × Key P × Bits Aux → Key P) (a : Run P PK CT J) :
    Answering P PK' CT' J (Bits (CT ⊕ CT')) (Answer P) := fun b ct opened =>
  if ∃ c, a.ct c ⧺ b.ct c = ct then 0
  else if ∃ c, (a.ct c, b.key c) = (ct ∘ inl, opened.2) then 0
  else (firstMatch a.ct (ct ∘ inl)).elim (S.honestAnswer hash a b ct opened) fun c =>
    (1 ⧺ opened.1) ⧺ ψ (c, opened.2, S.aux (a.pk ⧺ b.pk) ct)

/-! ## Running Eve -/

/-- The input `(c, y_c)` at which `ψ` gives the shared key of challenge `c`. -/
def challengeInput (a : View P PK CT J) (b : View P PK' CT' J) (c : Fin J) : Fin J × Key P × Bits Aux :=
  (c, b.key c, S.aux (a.pk ⧺ b.pk) (a.ct c ⧺ b.ct c))

variable (eve : Eve P (PK ⊕ PK') (CT ⊕ CT') J) (ω' : Secrets Coins' J) (strings : Option (Fin J → Key P))

/-- Eve is shown both components. As the shared keys she gets the `strings`, or if there are none, values of `ψ`. -/
def present (ψ : Fin J × Key P × Bits Aux → Key P) (a : View P PK CT J) (b : View P PK' CT' J) :
    P.Hash → (Bits (CT ⊕ CT') → Answer P) → ℝ :=
  eve (a.pk ⧺ b.pk) (a.ζ, b.ζ) (fun c => a.ct c ⧺ b.ct c) (strings.getD (ψ ∘ S.challengeInput a b))

/-- Run the other component with the secrets `ω'`, and then Eve. -/
def play (ψ : Fin J × Key P × Bits Aux → Key P) (answer : Answering P PK' CT' J (Bits (CT ⊕ CT')) (Answer P))
    (H : P.Hash) (a : View P PK CT J) : ℝ :=
  (S.other.run ω' H).elim 0 fun b =>
    S.present eve strings ψ a b.toView H fun ct => answer b.toView ct (b.decaps (ct ∘ inr))

/-- Her own game. -/
def honest (H : P.Hash) (a : Run P PK CT J) : ℝ :=
  S.play eve ω' strings (keyed (S.final.read H) a.key) (S.honestAnswer (S.final.read H) a) H a.toView

/-- The staged game, for any function `ψ`. It does not look at the keys of `a`. -/
def staged (ψ : Fin J × Key P × Bits Aux → Key P) (H : P.Hash) (a : Run P PK CT J) : ℝ :=
  S.play eve ω' strings ψ (S.stagedAnswer (S.final.read H) ψ a) H a.toView

/-- The attackers compute `ψ` from the keys that they are given. -/
def reduction (H : P.Hash) (a : Run P PK CT J) : ℝ := S.staged eve ω' strings (keyed (S.final.read H) a.key) H a

/-- **The two attackers,** with their coins `ω'` and `strings` built in. The first has no strings. -/
def attacker (O : (queries P CT Unit h d).Oracles) (y : Bits (Input P PK (Fin 320) CT J)) : ℝ :=
  S.reduction eve ω' strings (O .hash) ((View.ofInput y).withOracle (O .decaps))

theorem attacker_ignoresChallenges : IgnoresChallenges (h := h) (d := d) (S.attacker eve ω' strings) := by
  intro O O' y same_hash same
  have answers (hash ψ) : S.stagedAnswer hash ψ ((View.ofInput y).withOracle (O .decaps)) =
      S.stagedAnswer hash ψ ((View.ofInput y).withOracle (O' .decaps)) := by
    funext b ct opened
    dsimp only [stagedAnswer, honestAnswer, View.withOracle]
    cases found : firstMatch (View.ofInput y).ct (ct ∘ inl) with
    | none => rw [same _ (of_firstMatch_none found)]
    | some c => rfl
  simp only [attacker, reduction, staged, same_hash, answers]
  rfl

end Hybrid
end EitherKEM.Combiner
