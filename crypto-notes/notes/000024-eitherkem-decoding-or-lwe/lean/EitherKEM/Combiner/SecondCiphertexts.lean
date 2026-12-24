import EitherKEM.Combiner.Runs
import EitherKEM.Combiner.SecondPreimages
/-!
# Second ciphertexts (Lemma 10.2)

A second ciphertext for a challenge is a different string that decapsulates to the key of the challenge. To have one,
the attacker needs a second preimage, either of that key or of its pre-key. The secret key is of no help with that.
-/
noncomputable section
namespace EitherKEM.Combiner
open Classical ShannonKEM.KEM
open ShannonKEM (Bits)
variable {P : Params} {Coins PK CT Source Derived Q A Rest : Type} {J : ℕ} {u : Usage}

/-! ## How both components use the hash function -/

/-- What is known about a key pair before the *heads* are drawn: the hash values that serve as pre-keys and as keys. -/
structure Outline (Coins PK CT Source Derived : Type) where
  pk : Bits PK
  ζ : Seed
  /-- The ciphertext for a salt and a message. -/
  encrypt : Coins → Bits CT
  /-- The salt and the message that the recipient reads from a ciphertext. -/
  decrypt : Bits CT → Coins
  /-- The input of the encryption domain that a salt and a message select. -/
  select : Coins → Source
  /-- The input of the derivation domain for a pre-key and a ciphertext. -/
  derived : Seed → Bits CT → Derived
  contains_coins : Function.Injective select
  contains_preKey : ∀ {k k' q q'}, derived k q = derived k' q' → k = k'

namespace Outline
variable (o : Outline Coins PK CT Source Derived)

/-- Where the pre-key of a ciphertext comes from, if the recipient accepts it. -/
def source (q : Bits CT) : Option Source := if o.encrypt (o.decrypt q) = q then some (o.select (o.decrypt q)) else none

/-- The recipient accepts only one ciphertext for a given salt and message. -/
theorem one_ciphertext {q x} (same : o.source q = some (o.select x)) : q = o.encrypt x := by
  by_cases accepted : o.encrypt (o.decrypt q) = q
  · rw [← o.contains_coins (Option.some.inj ((ite_eq_left accepted).symm.trans same)), accepted]
  · cases (ite_eq_right accepted).symm.trans same

/-- The run for the pre-keys `E` and the keys `G`. A rejected ciphertext has ζ in place of its pre-key. -/
def run (x : Fin J → Coins) (E : Source → Seed) (G : Derived → Key P) : Run P PK CT J where
  pk := o.pk
  ζ := o.ζ
  ct c := o.encrypt (x c)
  key c := G (o.derived (E (o.select (x c))) (o.encrypt (x c)))
  decaps q := (if (o.source q).isSome then 1 else 0, G (o.derived ((o.source q).elim o.ζ E) q))

theorem run_eq {K : Component P Coins PK CT} {ω : Secrets Coins J} {H E G} (keyPair : K.keyPair H ω.1 = some o.pk)
    (ζ : K.ζ H ω.1 = o.ζ)
    (encaps : ∀ x, K.encaps H o.pk x = (o.encrypt x, G (o.derived (E (o.select x)) (o.encrypt x))))
    (accepts : ∀ q, o.encrypt (o.decrypt q) = q → K.decaps H ω.1 q = (1, G (o.derived (E (o.select (o.decrypt q))) q)))
    (rejects : ∀ q, o.encrypt (o.decrypt q) ≠ q → K.decaps H ω.1 q = (0, G (o.derived o.ζ q))) :
    K.run ω H = some (o.run ω.2 E G) := by
  have decaps : K.decaps H ω.1 = (o.run ω.2 E G).decaps := funext fun q => by
    by_cases accepted : o.encrypt (o.decrypt q) = q
    · simp [accepts q accepted, run, source, accepted]
    · simp [rejects q accepted, run, source, accepted]
  simp only [Component.run, keyPair, Option.map_some, ζ, encaps, decaps]
  rfl

end Outline

/-- The component takes its pre-keys and its keys from two regions within the given domains. The rest of the hash
function determines its key pair, its ciphertexts and all validity bits. -/
structure Heads (K : Component P Coins PK CT) (domains : List ℕ) where
  {Source Derived : Type}
  preKeys : Region P Source (Fin 320)
  keys : Region P Derived (Fin P.keyLength)
  finite : Finite Source ∧ Finite Derived
  apart : preKeys.domain ≠ keys.domain
  within : preKeys.domain ∈ domains ∧ keys.domain ∈ domains
  outline : ∀ {J : ℕ} (ω : Secrets Coins J) H, ∃ o : Option (Outline Coins PK CT Source Derived),
    ∀ E G, K.run ω (keys.write (preKeys.write H E) G) = o.map (·.run ω.2 E G)

/-! ## The lemma -/

/-- A way to answer a query, given the view and the decapsulation of this component's part of the query. -/
abbrev Answering (P : Params) (PK CT : Type) (J : ℕ) (Q A : Type) : Type := View P PK CT J → Q → Bits Unit × Key P → A

/-- The two agree on every query whose part is not a second ciphertext. -/
def AgreeButForSecond (part : Q → Bits CT) (D D' : Answering P PK CT J Q A) : Prop :=
  ∀ view q opened, (∀ c, opened.2 = view.key c → part q = view.ct c) → D view q opened = D' view q opened

/-- The lemma for one outline. We exclude second preimages of the keys, and then of the pre-keys. -/
theorem Outline.second_ciphertexts [Finite Source] [Finite Derived] (o : Outline Coins PK CT Source Derived)
    (x : Fin J → Coins) (preKeys : Region P Source (Fin 320)) (keys : Region P Derived (Fin P.keyLength))
    (apart : preKeys.domain ≠ keys.domain) (H : P.Hash) (few : J < 2 ^ min P.keyLength 320) (part : Q → Bits CT)
    (f : View P PK CT J → P.Hash → (Q → A) → ℝ) (observer : ∀ view, Observer u (f view))
    {D D' : Answering P PK CT J Q A} (agree : AgreeButForSecond part D D') :
    let game (D : Answering P PK CT J Q A) := (unif (Source → Seed)).ex fun E => (unif (Derived → Key P)).ex fun G =>
      f (o.run x E G).toView (keys.write (preKeys.write H E) G) fun q =>
        D (o.run x E G).toView q ((o.run x E G).decaps (part q))
    |game D - game D'| ≤ (2 * u.notices (J / 2 ^ P.keyLength) + J ^ 2 / 2 ^ P.keyLength) +
      (2 * u.notices (J / 2 ^ 320) + J ^ 2 / 2 ^ 320) := by
  dsimp only
  have room {k} (le : min P.keyLength 320 ≤ k) : J < 2 ^ k := few.trans_le (Nat.pow_le_pow_right (by decide) le)
  let view (key : Fin J → Key P) : View P PK CT J := ⟨o.pk, o.ζ, fun c => o.encrypt (x c), key⟩
  let valid (q : Q) : Bits Unit := if (o.source (part q)).isSome then 1 else 0
  let preKey (E : Source → Seed) (q : Q) := (o.source (part q)).elim o.ζ E
  -- In the game between the two, `D` answers only if the pre-key `k` of the query is a second preimage.
  let between (v : Fin J → Seed) (q : Q) (k : Seed) :=
    if ∀ c, k = v c → o.source (part q) = some (o.select (x c)) then D' else D
  let middle (E : Source → Seed) (q : Q) := between (fun c => E (o.select (x c))) q (preKey E q)
  refine (abs_sub_le _ ((unif (Source → Seed)).ex fun E => (unif (Derived → Key P)).ex fun G =>
    f (o.run x E G).toView (keys.write (preKeys.write H E) G) fun q =>
      middle E q (o.run x E G).toView q ((o.run x E G).decaps (part q))) _).trans (add_le_add ?_ ?_)
  · refine Law.abs_ex_sub_le_const _ fun E => ?_
    refine second_preimages (fun c => o.derived (E (o.select (x c))) (o.encrypt (x c))) 0 keys (preKeys.write H E)
      (room (min_le_left ..)) (fun q => some (o.derived (preKey E q) (part q))) (fun v => f (view v))
      (fun _ => observer _) (fun v q y => D (view v) q (valid q, y)) (fun v q y => middle E q (view v) q (valid q, y))
      fun v q y first => ?_
    by_cases own : ∀ c, preKey E q = E (o.select (x c)) → o.source (part q) = some (o.select (x c))
    · rw [show middle E q = D' from ite_eq_left own]
      exact agree _ _ _ fun c same => o.one_ciphertext (own c (o.contains_preKey (Option.some.inj (first c same))))
    · rw [show middle E q = D from ite_eq_right own]
  · simp only [preKeys.write_comm keys apart, Law.ex_comm (unif (Source → Seed)) (unif (Derived → Key P))]
    refine Law.abs_ex_sub_le_const _ fun G => ?_
    let shown (v : Fin J → Seed) := view fun c => G (o.derived (v c) (o.encrypt (x c)))
    exact second_preimages (fun c => o.select (x c)) o.ζ preKeys (keys.write H G) (room (min_le_right ..))
      (fun q => o.source (part q)) (fun v => f (shown v)) (fun _ => observer _)
      (fun v q k => between v q k (shown v) q (valid q, G (o.derived k (part q))))
      (fun v q k => D' (shown v) q (valid q, G (o.derived k (part q))))
      fun v q k own => by rw [show between v q k = D' from ite_eq_left own]

/-- The paper's ε: the chance that a fresh head equals a given key or a given pre-key. -/
def headChance (P : Params) : ℝ := 1 / 2 ^ P.keyLength + 1 / 2 ^ 320

/-- **Lemma 10.2,** in the form in which it is used. The attacker cannot tell apart two decapsulation oracles that
differ only on second ciphertexts. The secrets `ω` are fixed, so she may know them. The game may also use any data
`rest` that ignores the heads. -/
theorem second_ciphertexts {K : Component P Coins PK CT} {domains : List ℕ} (T : Heads K domains)
    (ω : Secrets Coins J) (few : J < 2 ^ min P.keyLength 320) (part : Q → Bits CT) (rest : P.Hash → Rest)
    (ignores : ∀ H E G, rest (T.keys.write (T.preKeys.write H E) G) = rest H)
    (f : Rest → View P PK CT J → P.Hash → (Q → A) → ℝ) (observer : ∀ r view, Observer u (f r view))
    (D D' : Rest → Answering P PK CT J Q A) (agree : ∀ r, AgreeButForSecond part (D r) (D' r)) :
    let game (D : Rest → Answering P PK CT J Q A) := K.average ω fun H a =>
      f (rest H) a.toView H fun q => D (rest H) a.toView q (a.decaps (part q))
    |game D - game D'| ≤ 4 * u.notices (J * headChance P) + J ^ 2 * headChance P := by
  obtain ⟨_, _⟩ := T.finite
  have heads_last (φ : P.Hash → ℝ) : (unif P.Hash).ex φ = (unif P.Hash).ex fun H =>
      (unif (T.Source → Seed)).ex fun E => (unif (T.Derived → Key P)).ex fun G =>
        φ (T.keys.write (T.preKeys.write H E) G) := (T.keys.ex_write φ).trans (T.preKeys.ex_write _)
  have bounds {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
      0 ≤ 4 * u.notices (J * (1 / a + 1 / b)) + J ^ 2 * (1 / a + 1 / b) ∧
      (2 * u.notices (J / a) + J ^ 2 / a) + (2 * u.notices (J / b) + J ^ 2 / b) ≤
        4 * u.notices (J * (1 / a + 1 / b)) + J ^ 2 * (1 / a + 1 / b) := by
    refine ⟨add_nonneg (mul_nonneg (by norm_num) (u.notices_nonneg (by positivity))) (by positivity), ?_⟩
    simp only [mul_add, mul_one_div]
    linarith [u.notices_mono (le_add_of_nonneg_right (by positivity) : (J / a : ℝ) ≤ J / a + J / b),
      u.notices_mono (le_add_of_nonneg_left (by positivity) : (J / b : ℝ) ≤ J / a + J / b)]
  obtain ⟨nonneg, total⟩ := bounds (pow_pos two_pos P.keyLength) (pow_pos two_pos 320)
  refine (congrArg₂ (fun x y => |x - y|) (heads_last _) (heads_last _)).trans_le
    (Law.abs_ex_sub_le_const _ fun H => ?_)
  obtain ⟨_ | o, runs⟩ := T.outline ω H
  · simp only [runs, Option.map_none, Option.elim_none, sub_self, abs_zero]
    exact nonneg
  · simp only [runs, ignores, Option.map_some, Option.elim_some]
    exact le_trans
      (o.second_ciphertexts ω.2 T.preKeys T.keys T.apart H few part _ (observer (rest H)) (agree (rest H))) total

end EitherKEM.Combiner
