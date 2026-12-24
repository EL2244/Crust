import PerfectCorrectness.Background.Strings
import PerfectCorrectness.Parameters
import Shared.Cryptography.OneWay.Generator
import Shared.Cryptography.Pseudorandom.Functions

/-!
# A public table, masked by a pseudorandom function

Both constructions use the table of `F_k ⊕ G`, where `G` is public and `k` is one secret key. They rely on two facts that
pull in opposite directions: without the key the table looks random, and with the key wired in `F_k` is a small circuit.
-/

noncomputable section
namespace PerfectCorrectness
open Complexity Cryptography Filter Shared

section OneLength
variable {d l S : ℕ} {ε : ℝ} {Y : Type} [AddCommGroup Y]

/-- The table of `F_k ⊕ G`, with its `2 ^ d` entries in order. An index is padded with zeros to make an input of `F_k`. -/
def maskedTable (F : Str l → Str l → Y) (G : Str d → Y) (k : Str l) (i : Fin (2 ^ d)) : Y :=
  F k (resize d l (bin d i)) + G (bin d i)

/-- If `F_k` is replaced by a random function, then the table is uniform, whatever `G` is. -/
theorem pseudorandom_maskedTable [Bits Y] [LinearBits Y] [Finite Y] {F : Str l → Str l → Y}
    (hF : PRF F (S + (1 + 2 ^ d * len Y)) ε) (le : d ≤ l) (G : Str d → Y) : Pseudorandom (law (maskedTable F G)) S ε := by
  have values := hF.pseudorandom (S' := S + 1) ((resize_injective le).comp (binEquiv d).injective) (by simp [add_assoc])
  have masked := Indist.add_const values fun i => G (bin d i)
  rwa [← law, law_add_right] at masked

end OneLength

/-- The table looks random to all circuits of size `poly(n)`, although the key has only `λ` bits. -/
theorem Parameters.pseudorandom_maskedTable {L : Level} {b : ℕ} (p : Parameters L b) {Y : ℕ → Type} [∀ l, AddCommGroup (Y l)]
    [∀ l, Bits (Y l)] [∀ l, LinearBits (Y l)] [∀ l, Finite (Y l)] {F : ∀ l, Str l → Str l → Y l} {d : ℕ → ℕ}
    (hF : L fun l => PRF (F l)) (hY : PolyBounded fun l => len (Y l)) (hd : PolyBounded fun n => 2 ^ d n)
    (le : ∀ n, d n ≤ p.keyLength n) (G : ∀ n, Str (d n) → Y (p.keyLength n)) :
    Indistinguishable (fun n => law (maskedTable (F (p.keyLength n)) (G n))) fun _ => unif _ :=
  (p.secure hF (by monotonic)).of_reduces <|
    .linear (by monotonic) (by monotonic) (.const 1)
      (.add (.const 1) (hd.mul (hY.comp p.polyBounded_keyLength))) (.const 1) <|
    .of_forall fun n S ε _ secure => PerfectCorrectness.pseudorandom_maskedTable (by simpa using secure) (le n) (G n)

/-- Once `b` is large, the hard function is beyond any given polynomial in the key length. -/
theorem Parameters.eventually_hard {L : Level} {t : ℕ → ℕ} (ht : PolyBounded t) :
    ∀ᶠ b in atTop, ∀ (p : Parameters L b) n, ¬HasCirc (p.h n) (t (p.keyLength n)) := by
  obtain ⟨c, le⟩ := ht.exists_le_pow
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop c] with b two large p n circuit
  have long := two.trans (p.le_keyLength n)
  exact p.hard n (circuit.mono ((le _ long).trans (Nat.pow_le_pow_right (by omega) large)))

end PerfectCorrectness
