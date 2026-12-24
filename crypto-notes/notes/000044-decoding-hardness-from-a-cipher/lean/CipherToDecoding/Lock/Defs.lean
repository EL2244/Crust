import CipherToDecoding.Definitions
import CipherToDecoding.Programs.Defs
import CipherToDecoding.Scale.Alike

/-!
# What a lock is
-/

namespace CipherToDecoding
open Complexity Filter

/-- **Encryption under the bits of the key** (Section 12). A table has two vectors of weight at most `W` for each name,
one for each value of the key bit at the name's position. The vector for the true value is *active*. The text hides the
other one even from someone who knows the key.

The key is uniform. Under a law `good` that is dense in the true law of the key and the text, a small
program decrypts the active vectors, and the key is hard to find from the text. -/
structure Lock {n : ℕ → ℕ} [∀ s, NeZero (n s)] {Name : ℕ → Type} (position : ∀ s, Name s → ZMod (n s)) (F : ℕ → Type)
    [∀ s, Fintype (F s)] (W : ℕ → ℕ) where
  Text : ℕ → Type
  [bits : ∀ s, Bits (Text s)]
  [short : Short Text]
  enc : ∀ s, Block (n s) → (Name s × F2 → F s → F2) → Law (Text s)
  hides : ∀ (k : ∀ s, Block (n s)) (table table' : ∀ s, Name s × F2 → F s → F2),
    (∀ s name, table s (name, k s (position s name)) = table' s (name, k s (position s name))) →
      (fun s => enc s (k s) (table s)) ≋ fun s => enc s (k s) (table' s)
  good : ∀ s, (Name s × F2 → F s → F2) → Law (Block (n s) × Text s)
  dense : ∃ C, Feasible C ∧ ∀ᶠ s in atTop, ∀ table (φ : Block (n s) × Text s → ℝ), (∀ z, 0 ≤ φ z) →
    (good s table).ex φ ≤ C s * (unif (Block (n s))).ex fun k => (enc s k table).ex fun c => φ (k, c)
  dec : ∀ s, Block (n s) × Text s → Name s × F s → F2
  program : SmallProgram dec
  correct : ∀ᶠ s in atTop, ∀ table, (∀ q, hammingNorm (table q) ≤ W s) → ∀ z ∈ (good s table).support, ∀ name,
    (fun i => dec s z (name, i)) = table (name, z.1 (position s name))
  hard : ∀ table : ∀ s, Name s × F2 → F s → F2, Hard fun s => (good s (table s)).map fun z => (z.2, z.1)

attribute [instance] Lock.bits Lock.short

/-- The true law of the key and the text. -/
noncomputable def Lock.real {n W : ℕ → ℕ} [∀ s, NeZero (n s)] {Name F : ℕ → Type} [∀ s, Fintype (F s)]
    {position : ∀ s, Name s → ZMod (n s)} (lock : Lock position F W) (s : ℕ) (table : Name s × F2 → F s → F2) :
    Law (Block (n s) × lock.Text s) :=
  (unif _).bind fun k => (lock.enc s k table).map (k, ·)

end CipherToDecoding
