import ConstantNoise.Simulation.Books
import ConstantNoise.Simulation.QueryBounds

/-!
# The intermediate game and its bad events

In the intermediate game, whatever the honest parties derive from their secrets is drawn apart from the oracle. Only
the public values still come from the oracle: A, the hash of a key, the inner codes and the public strings. The attacker
is answered as in the simulation.
-/

noncomputable section
namespace ConstantNoise
open Parameters
variable {U c : ℕ}

/-- The matrix M for secret sets that do not come from the oracle. -/
def idealMatrix (H : Hash) (seedA : Str 256) (x : SecretSets) : KeyMatrix := withSyndromes (matrixA H seedA) x

def idealKey (H : Hash) (seedA : Str 256) (x : SecretSets) : PublicKey := (label, seedA, back (idealMatrix H seedA x))

/-- What is drawn for one challenge. -/
abbrev Drawn : Type := Header × MessageBytes × Secrets × Coins

/-- All random choices of the intermediate game, except the attacker's. -/
structure World (U c : ℕ) where
  H : Hash
  x : Fin U → SecretSets
  seedA : Fin U → Str 256
  drawn : Fin U × Fin c → Drawn

/-- The law of the world, given the secret sets. -/
def worlds (c : ℕ) (μ : Law Hash) (x : Fin U → SecretSets) : Law (World U c) :=
  (unif _).bind fun seedA => (unif _).bind fun drawn => μ.map fun H => ⟨H, x, seedA, drawn⟩

theorem sets_of_mem_worlds {μ : Law Hash} {x : Fin U → SecretSets} {W : World U c} (mem : W ∈ (worlds c μ x).support) :
    W.x = x := by
  simp only [worlds, Law.mem_support_bind, Law.mem_support_map] at mem
  obtain ⟨_, -, _, -, _, -, rfl⟩ := mem
  rfl

/-- With the randomness `ρ`, the compression aborts or the message is not a candidate. -/
def Fails (x : SecretSets) (M : KeyMatrix) (m : Message) (ρ : Randomness) : Prop :=
  ¬ ∃ y, compressedBody M m ρ = some y ∧ m ∈ decode ρ.1 (addSecretRows x (expand ρ.2.2.1 y))

namespace World
variable (W : World U c)

def M (ν : Fin U) : KeyMatrix := idealMatrix W.H (W.seedA ν) (W.x ν)

def pk (ν : Fin U) : PublicKey := idealKey W.H (W.seedA ν) (W.x ν)

def h (ν : Fin U) : Str 256 := keyHash W.H (W.pk ν)

def header (t : Fin U × Fin c) : Header := (W.drawn t).1

def message (t : Fin U × Fin c) : Message := messageOf (W.drawn t).2.1

def ξ (t : Fin U × Fin c) : Str 704 := messageInput (W.h t.1) (W.header t).salt (W.message t)

/-- The randomness of a challenge. The inner code and the public string come from the oracle, and S and the coins are drawn. -/
def ρ (t : Fin U × Fin c) : Randomness :=
  (innerCode W.H (W.header t).r₀, (W.drawn t).2.2.1, publicString W.H (W.header t).σ, (W.drawn t).2.2.2)

def challenge (t : Fin U × Fin c) : Option (Ciphertext × SharedKey) :=
  (compressedBody (W.M t.1) (W.message t) (W.ρ t)).map (W.header t).attach

/-- The ciphertext has been handed over as a challenge for the key `ν`. -/
def Received (ν : Fin U) (ct : Ciphertext) (history : List Query) : Prop :=
  ∃ (t : Fin c) (key : SharedKey), .challenge ν t ∈ history ∧ W.challenge (ν, t) = some (ct, key)

def setup : Setup U c := ⟨W.h, W.M, W.challenge⟩

/-- The law of the attacker's queries. -/
def run (A : Attacker U) : Law (List Query) := (A W.pk).queries (simulatedAnswer W.H W.setup)

abbrev books (history : List Query) : Books := booksAfter W.H W.setup.matrixOf history

def outcome (history : List Query) : Outcome U c := ⟨W.h, fun t => (W.header t).salt, W.books history⟩

/-- **The event Ask** -/
def Ask (history : List Query) : Prop := ∃ t, (W.outcome history).Asks t (W.message t)

/-- (c) A decapsulation query has the salt of a challenge that has not been handed over. -/
def Premature (history : List Query) : Prop :=
  ∃ t : Fin U × Fin c,
    Before (· = .challenge t.1 t.2) (fun _ q => ∃ ν ct, q = .decaps ν ct ∧ ct.1 = (W.header t).salt) history

/-- (e) A decapsulation query has the τ and the r₀ of a message input, although the attacker has not seen the end of
one of its chains. -/
def Forged (history : List Query) : Prop :=
  ∃ (ν : Fin U) (ct : Ciphertext) (m : Message) (i : Fin 9),
    Before (IsStep W.H (messageInput (W.h ν) ct.1 m, i) (lastStep i)) (fun _ q => q = .decaps ν ct) history ∧
    tag W.H (messageInput (W.h ν) ct.1 m) = ct.2.1 ∧ (slowParts W.H (messageInput (W.h ν) ct.1 m)).1 = ct.2.2.1

/-- The tag of this input is also that of a challenge, or of another message with the same h and salt. -/
def SharesTag (h : Str 256) (salt : Salt) (m : Message) : Prop :=
  (∃ t, tag W.H (messageInput h salt m) = (W.header t).τ) ∨
    ∃ m', m' ≠ m ∧ tag W.H (messageInput h salt m) = tag W.H (messageInput h salt m')

/-- (f) The attacker computes such a tag. -/
def TagCollision (history : List Query) : Prop :=
  ∃ h salt m, Asked W.H (messageInput h salt m, 8) (lastStep 8) history ∧ W.SharesTag h salt m

/-- The encryption of this input under the key `ν` is a failure. -/
def FailsAt (ν : Fin U) (m : Message) (s : SlowParts) : Prop := Fails (W.x ν) (W.M ν) m (randomness W.H s.1 s.2.2.1)

/-- (g) The attacker computes Slow for such an input. -/
def Failure (history : List Query) : Prop :=
  ∃ ν salt m, (∀ i : Fin 8, Asked W.H (messageInput (W.h ν) salt m, i.castSucc) (lastStep i.castSucc) history) ∧
    W.FailsAt ν m (slowParts W.H (messageInput (W.h ν) salt m))

/-- **The bad events**, under the paper's letters. Those that concern the secret keys come in `Guesses.lean`. -/
inductive Bad (history : List Query) : Prop
  /-- (a) Two keys have the same hash. -/
  | sameHash (h : ¬ Function.Injective W.h)
  | premature (h : W.Premature history)
  | forged (h : W.Forged history)
  | tagCollision (h : W.TagCollision history)
  | failure (h : W.Failure history)
  /-- (h) The attacker makes an early query. -/
  | early (h : Early W.H history)

variable {W} in
theorem Bad.later {earlier history : List Query} (suffix : earlier <:+ history) : W.Bad earlier → W.Bad history
  | .sameHash h => .sameHash h
  | .premature ⟨t, h⟩ => .premature ⟨t, Happens.later h suffix⟩
  | .forged ⟨ν, ct, m, i, h, lucky⟩ => .forged ⟨ν, ct, m, i, Happens.later h suffix, lucky⟩
  | .tagCollision ⟨h, salt, m, asked, lucky⟩ => .tagCollision ⟨h, salt, m, asked.later suffix, lucky⟩
  | .failure ⟨ν, salt, m, asked, lucky⟩ => .failure ⟨ν, salt, m, fun i => (asked i).later suffix, lucky⟩
  | .early h => .early (h.later suffix)

/-- The same choices with another oracle. -/
abbrev withOracle (H : Hash) : World U c := ⟨H, W.x, W.seedA, W.drawn⟩

end World

/-- The uses from which the public values come. -/
def Use.IsPublic : Use → Prop
  | .row .. | .key .. | .code .. | .band .. | .offset .. => True
  | _ => False

/-- The keys and the challenges depend on the oracle only through these uses. -/
theorem World.public_eq (W : World U c) {H : Hash} {S : Use → Prop} (differs : H.DiffersOnly W.H S)
    (no : ∀ u : Use, u.IsPublic → ¬ S u) : (W.withOracle H).pk = W.pk ∧ (W.withOracle H).setup = W.setup := by
  have rows (seedA) := differs.matrixA (seedA := seedA) fun _ => no _ trivial
  have hash (pk) := differs.keyHash (pk := pk) (no _ trivial)
  have code (r₀) := differs.innerCode (r₀ := r₀) fun _ _ => no _ trivial
  have string (σ) := differs.publicString (σ := σ) (fun _ => no _ trivial) fun _ => no _ trivial
  unfold setup challenge ρ h pk M idealKey idealMatrix header message
  simp only [rows, hash, code, string, and_self]

/-! ## Probabilities -/

/-- The probability of an event in the intermediate game, given the secret sets. -/
def eventChance (A : Attacker U) (μ : Law Hash) (x : Fin U → SecretSets) (E : World U c → List Query → Prop) : ℝ :=
  (worlds c μ x).ex fun W => (W.run A).pr (E W)

/-- The probability of an event in the intermediate game. -/
def intermediateChance (A : Attacker U) (c : ℕ) (μ : Law Hash) (E : World U c → List Query → Prop) : ℝ :=
  (uniformSets.iid (Fin U)).ex fun x => eventChance A μ x E

variable {A : Attacker U} {μ : Law Hash} {x : Fin U → SecretSets} {E F : World U c → List Query → Prop} {a b : ℝ}

theorem eventChance_mono (h : ∀ W history, E W history → F W history) : eventChance A μ x E ≤ eventChance A μ x F :=
  Law.ex_mono _ fun W => Law.pr_mono _ (h W)

theorem eventChance_or (hE : eventChance A μ x E ≤ a) (hF : eventChance A μ x F ≤ b) :
    eventChance A μ x (fun W history => E W history ∨ F W history) ≤ a + b := by
  refine le_trans ?_ (add_le_add hE hF)
  rw [eventChance, eventChance, eventChance, ← Law.ex_add]
  exact Law.ex_mono _ fun W => Law.pr_or_le _ _ _

/-- It is enough to bound the probability when everything but the oracle is fixed. -/
theorem eventChance_le (h : ∀ W : World U c, W.x = x → (μ.ex fun H => ((W.withOracle H).run A).pr (E (W.withOracle H))) ≤ a) :
    eventChance A μ x E ≤ a := by
  simp only [eventChance, worlds, Law.ex_bind, Law.ex_map]
  exact Law.ex_le_const _ fun seedA => Law.ex_le_const _ fun drawn => h ⟨0, x, seedA, drawn⟩ rfl

end ConstantNoise
