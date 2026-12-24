import EKEM.ChosenCiphertexts.Simulation

/-! # Running the attacker on an embedded key (Step 5, items 2 to 5)

The reduction has a public key `pk` with the first code `M`, and two codes `C₀` and `C₁` from which to compute its
challenges. It puts this key in place number `i`, generates the other keys itself, and runs the attacker `m` times. -/

noncomputable section
namespace EKEM

/-- The random choices of the reduction that it does not read from its oracle. -/
structure Advice (U : ℕ) where
  seed : Fin U → List Bool
  mask : Fin U → Mask n
  message : Index U → Message
  /-- The hash value in which the first code is planted. -/
  pattern : ℕ → Bool

def randomAdvice (U : ℕ) : Law (Advice U) :=
  ((randomString 512).iid (Fin U)).bind fun seed => (unif (Fin U → Mask n)).bind fun mask =>
    (unif (Index U → Message)).bind fun message => (randomString maxQuery).map fun x => ⟨seed, mask, message, padded x⟩

/-- A challenge for the message `K`. The string `s` supplies the two halves, the tag and the shared key. -/
def freshChallenge (C₀ C₁ : Padded) (K : Message) (s : ℕ → Bool) : Option (List Bool) :=
  (makeSpaces C₀ C₁ (readHalf s) (readHalf fun k => s (8 * 46 * n + k)) K).map fun S =>
    S.encode ++ first (2176 + 512) fun k => s (8 * 46 * n + 8 * 46 * n + k)

/-- A public key, with the two codes from which its challenges are computed. -/
structure Source where
  pk : PublicKey
  (C₀ C₁ : Padded)

/-- An honest key, whose challenges are computed from its own codes. -/
def honestSource (H : Hash) (seed : List Bool) (g : Mask n) : Option Source :=
  (expand H seed).bind fun C₀ => (makeKey seed C₀ g).map fun sk => ⟨sk.pk, C₀, graph sk.pk.T sk.pk.t⟩

variable {U : ℕ}

/-- The name under which the random choices of a challenge are looked up. -/
def Index.name (c : Index U) : List Bool := binary 32 c.1 ++ binary 32 c.2

/-- The simulation with three independent oracles: `H` and `f` make the hash function, and `fresh` the challenges. -/
def simulate (keys : Fin U → Source) (message : Index U → Message) (H f fresh : Hash) : Simulation U where
  hash := revealingTags f H
  f := f
  pk i := (keys i).pk
  message := message
  challenge c := freshChallenge (keys c.1).C₀ (keys c.1).C₁ (message c) (fresh c.name)

/-- All the results, unless one of them is an abort. -/
def allSome {α : Type} (x : Fin U → Option α) : Option (Fin U → α) :=
  if h : ∀ i, (x i).isSome then some fun i => (x i).get (h i) else none

/-- The simulation in which key number `i` is `key`, with the first code `M`. -/
def Advice.simulation (a : Advice U) (i : Fin U) (M : FirstCode) (key : Source) (H f fresh : Hash) :
    Option (Simulation U) :=
  let H' := Function.update H (header 9 (a.seed i)) (plant M a.pattern)
  (allSome fun j => if j = i then some key else honestSource H' (a.seed j) (a.mask j)).map fun keys =>
    simulate keys a.message H' f fresh

/-- The probability that one of `m` independent runs is interrupted, if each is with probability `η`. -/
def atLeastOnce (m : ℕ) (η : ℝ) : ℝ := 1 - (1 - η) ^ m

/-- The probability that one of `m` runs, of `t` instructions each, is interrupted at a challenge of key `i`. -/
def Advice.acceptance (a : Advice U) (A : Program Query) (t m : ℕ) (i : Fin U) (M : FirstCode) (key : Source) : ℝ :=
  (randomOracle maxQuery).ex fun H => (randomOracle maxQuery).ex fun f => (randomOracle maxQuery).ex fun fresh =>
    (a.simulation i M key H f fresh).elim 0 fun S => atLeastOnce m (S.caught A t i)

end EKEM
