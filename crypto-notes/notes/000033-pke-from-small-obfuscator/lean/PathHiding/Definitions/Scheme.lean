import PathHiding.Definitions.Trees
import Shared.Cryptography.Definitions.Encryption
import Shared.Cryptography.Definitions.Pseudorandomness

/-!
# The encryption scheme (Constructions 3.1, 9.1 and 9.2, and Section 9.2)

Keys and blocks have `N` bits, and there are `3 N` steps.

In the paper each tag is one block shorter than the one before. Here a tag at step `i` is padded in front with `i` blocks
of zeros, so that all tags have one type. The sender keeps the `i` blocks that he has obtained in that space. So he works
in a single register, which starts as the first tag and ends as the ciphertext and the session key.
-/

noncomputable section
set_option synthInstance.maxSize 4096
namespace PathHiding
open Complexity Cryptography

/-! ## Words and tags -/

/-- The sender's secret `x`. -/
abbrev Secret (N : ℕ) : Type := Str (3 * N)

/-- The ciphertext `y` of the encapsulation has a block for each bit of the secret. -/
abbrev Blocks (N : ℕ) : Type := Fin (3 * N) → Str N

/-- A session key is a mask for one bit, and an authenticator for each value of the masked bit. -/
abbrev SessionKey (N : ℕ) : Type := F2 × (F2 → Str N)

abbrev Tag (N : ℕ) : Type := Blocks N × SessionKey N

/-- Key number `i` gives the tags and blocks of the words that a sender can hold after `i` steps. -/
abbrev Keys (N : ℕ) : Type := Fin (3 * N + 1) → Str N

/-- The string `v` in Start. Under its mask there is room for `2 N` zeros, all the keys, and a target. -/
abbrev Trigger (N : ℕ) : Type := Str (2 * N) × Keys N × Tag N

variable {N : ℕ}

/-- The first `i` blocks of `y`, one after another. -/
def concat (y : Blocks N) (i : ℕ) : List F2 := ((List.ofFn y).take i).flatMap List.ofFn

/-- The sender's word after `i` steps. It has lost `i` bits of `x` and gained `i` blocks of `y`. -/
def word (x : Secret N) (y : Blocks N) (i : ℕ) : List F2 := (List.ofFn x).drop i ++ concat y i

/-- A word of length `d`, as a leaf of a tree of depth `d`. -/
def toLeaf (d : ℕ) (p : List F2) : Str d := fun i => p.getD i 0

/-- The length of the part of the word that stays in step `i`. -/
def stepDepth (N i : ℕ) : ℕ := 3 * N - (i + 1) + i * N

/-- The part of the word that stays in step `i`. It is the input of that step's program. -/
def overlap (x : Secret N) (y : Blocks N) (i : ℕ) : Str (stepDepth N i) := toLeaf _ (word x y i).tail

/-! ## The programs -/

/-- Three pseudorandom generators. The paper obtains them all by stretching one. -/
structure Generators (N : ℕ) where
  /-- The two children of a key in the tree of Goldreich, Goldwasser and Micali. -/
  children : Str N → F2 → Str N
  /-- The tag and the block that belong to the key at a leaf. -/
  leaf : Str N → Tag N × Str N
  /-- The mask on the string `v`. -/
  mask : Str N → Trigger N

/-- At the word `p`, Step holds the old keys at `0p` and `1p`, and the new key at `p`. -/
abbrev StepState (N : ℕ) : Type := (F2 → Str N) × Str N

/-- At the word `p`, Start holds `p` and the key at `p`. The rest serves its hidden branch: another key `q` at `p`, a
matrix `H` and the string `v`. -/
abbrev StartState (N : ℕ) : Type := Secret N × Str N × Str N × (Fin N → Secret N) × Trigger N

namespace Generators
variable (G : Generators N)

/-- The pseudorandom function that gives each word a tag and a block. -/
def tree : TreeProgram (Str N) (Tag N × Str N) := ⟨G.children, G.leaf⟩

/-- The tag at step `i` of the word whose key is `a`. -/
def tag (i : ℕ) (a : Str N) : Tag N := (fun j => if j < i then 0 else (G.leaf a).1.1 j, (G.leaf a).1.2)

/-- The block of the word whose key is `a`. -/
def block (a : Str N) : Str N := (G.leaf a).2

/-- The new block and the new tag, masked by the old tag. Here `a` is the old key at the old word, and `a'` is the new key
at the part of it that stays. -/
def link (i : Fin (3 * N)) (a a' : Str N) : Tag N :=
  G.tag i a + (Pi.single i (G.block a), 0) + G.tag (i + 1) (G.tree.walk a' (List.ofFn (G.block a)))

/-- **The program Step** number `i`. It has an output for each value of the bit that is shifted out. -/
def step (i : Fin (3 * N)) : TreeProgram (StepState N) (F2 → Tag N) where
  next a b := (fun c => G.children (a.1 c) b, G.children a.2 b)
  out a c := G.link i (a.1 c) a.2

def stepRoot (k : Keys N) (i : Fin (3 * N)) : StepState N := (G.children (k i.castSucc), k i.succ)

/-- The first tag that steers a sender with the secret `x` to the ciphertext and session key `target`. -/
def firstTag (k : Keys N) (target : Tag N) (x : Secret N) : Tag N :=
  target + ∑ i, (G.step i).value (G.stepRoot k i) (overlap x target.1 i) (x i)

/-- **The program Start** returns the tag of its input. The exception is its hidden branch, which is taken if unmasking
`v` reveals `2 N` zeros. -/
def start : TreeProgram (StartState N) (Tag N) where
  next := fun (p, a, q, H, v) b => (shiftIn p b, G.children a b, G.children q b, H, v)
  out := fun (x, a, q, H, v) =>
    let (flag, k, target) := v + G.mask (q + fun j => H j ⬝ᵥ x)
    if flag = 0 then G.firstTag k target x else G.tag 0 a

end Generators

/-! ## The key encapsulation -/

/-- The scheme is built from the generators and from an encoding for each program. -/
structure Scheme (N : ℕ) extends Generators N where
  startEncoding : Encoding (Punctured (StartState N) (Tag N) (3 * N)) (Tag N) (3 * N)
  stepEncoding (i : Fin (3 * N)) :
    Encoding (Punctured (StepState N) (F2 → Tag N) (stepDepth N i)) (F2 → Tag N) (stepDepth N i)

namespace Scheme
variable (K : Scheme N)

abbrev PublicKey : Type := Str K.startEncoding.length × ∀ i, Str (K.stepEncoding i).length

/-- An encoding of Start, with uniform `q`, `H` and `v`. -/
def publishStart (k : Keys N) : Law (Str K.startEncoding.length) :=
  (unif (Str N × (Fin N → Secret N) × Trigger N)).bind fun qHv => law (K.startEncoding.enc (whole (0, k 0, qHv)))

/-- An encoding of each Step. -/
def publishSteps (k : Keys N) : Law (∀ i, Str (K.stepEncoding i).length) :=
  Law.pi fun i => law ((K.stepEncoding i).enc (whole (K.stepRoot k i)))

/-- The public key is the chain of encoded programs. The receiver keeps the last of the keys. -/
def keyGen : Law (K.PublicKey × Str N) :=
  (unif (Keys N)).bind fun k => ((K.publishStart k).prod (K.publishSteps k)).map fun pk => (pk, k (Fin.last _))

/-- The sender runs Start on his secret `x`, and then adds the output of each Step to his register. -/
def encapsulate (pk : K.PublicKey) (x : Secret N) : Blocks N × SessionKey N :=
  Fin.foldl (3 * N) (fun t i => t + (K.stepEncoding i).read (pk.2 i) (overlap x t.1 i) (x i))
    (K.startEncoding.read pk.1 x)

/-- A ciphertext, as a leaf of the tree of the receiver's key. -/
def lastWord (y : Blocks N) : Str (3 * N * N) := toLeaf _ (concat y (3 * N))

/-- The receiver computes the tag of the ciphertext directly. -/
def decapsulate (sk : Str N) (y : Blocks N) : SessionKey N := (K.tree.value sk (lastWord y)).1.2

/-- What the attacker is shown: the public key, a ciphertext and session key drawn by `draw`, and the receiver's key
punctured at that ciphertext. -/
def view (draw : K.PublicKey → Law (Blocks N × SessionKey N)) :
    Law (K.PublicKey × (Blocks N × SessionKey N) × (Fin (3 * N * N) → Str N)) :=
  K.keyGen.bind fun k => (draw k.1).map fun t => (k.1, t, K.tree.coPath k.2 (lastWord t.1))

/-! ## Encryption of a bit -/

/-- The session key masks the bit and authenticates the result. -/
def encryption : Encryption K.PublicKey (Str N) F2 (Blocks N × F2 × Str N) where
  gen := K.keyGen
  enc pk m := (law (K.encapsulate pk)).map fun (y, mask, authenticator) => (y, m + mask, authenticator (m + mask))
  dec := fun sk (y, e, θ) =>
    let (mask, authenticator) := K.decapsulate sk y
    if θ = authenticator e then some (e + mask) else none

/-! ## What is asked of the parts -/

structure PartsHaveSize (B : ℕ) : Prop where
  children : HasCirc K.children B
  leaf : HasCirc K.leaf B
  mask : HasCirc K.mask B
  start : K.startEncoding.HasSize B
  step : ∀ i, (K.stepEncoding i).HasSize B

structure PartsAreCorrect : Prop where
  start : K.startEncoding.Correct (K.start.punctured _)
  step : ∀ i, (K.stepEncoding i).Correct ((K.step i).punctured _)

structure PartsAreSecure (S : ℕ) (ε : ℝ) : Prop where
  children : Pseudorandom (law K.children) S ε
  leaf : Pseudorandom (law K.leaf) S ε
  mask : Pseudorandom (law K.mask) S ε
  start : K.startEncoding.HidesPath (K.start.punctured _) S ε
  step : ∀ i, (K.stepEncoding i).HidesPath ((K.step i).punctured _) S ε

end Scheme
end PathHiding
