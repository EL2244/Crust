import KeysThatCompose.Background.Groups

/-!
# The classical ciphers obey the law (Section 1)

In the transposition cipher a key shuffles the bits of a block. In the substitution cipher a block is a single letter,
and a key replaces it by another. If a letter is written as a string with a single 1, then the second cipher is a part
of the first.
-/

noncomputable section
namespace KeysThatCompose
open Complexity Cryptography

/-- The key `g` moves bit `i` to place `g i`. The blocks may be any set of strings that this preserves. -/
def shufflingBits {n : ℕ} (blocks : Set (Str n)) (closed : ∀ g : Key n, ∀ x ∈ blocks, x ∘ g ∈ blocks) :
    Cipher (Key n) where
  length := n
  blocks := blocks
  action := { smul g x := ⟨x.1 ∘ ⇑g⁻¹, closed _ _ x.2⟩, one_smul _ := rfl, mul_smul _ _ _ := rfl }

theorem isEfficient_shufflingBits (blocks : ∀ n, Set (Str n))
    (closed : ∀ n (g : Key n), ∀ x ∈ blocks n, x ∘ g ∈ blocks n) :
    Cipher.IsEfficient fun n => shufflingBits (blocks n) (closed n) where
  length := PTime.self.polyTime
  encrypt := efficient_iff.2 <|
    show PTime (ext enc fun n => Key n × {x : Str n // x ∈ blocks n}) fun p i => p.2.2.1 (p.2.1⁻¹ i) by ptime

/-- The transposition cipher. -/
def transposition (n : ℕ) : Cipher (Key n) := shufflingBits .univ fun _ _ _ => trivial

theorem isEfficient_transposition : Cipher.IsEfficient transposition := isEfficient_shufflingBits ..

/-- The substitution cipher. Besides the letters it has a blank, so that there is a block even when `n = 0`. -/
def substitution (n : ℕ) : Cipher (Key n) :=
  shufflingBits {x | ∀ i j, x i = 1 → x j = 1 → i = j} fun g _ single _ _ hi hj => g.injective (single _ _ hi hj)

theorem isEfficient_substitution : Cipher.IsEfficient substitution := isEfficient_shufflingBits ..

namespace Substitution
variable {n : ℕ}

/-- The letter `y` is the string with a single 1, in place `y`. -/
def letter (n y : ℕ) : (substitution n).Block :=
  ⟨fun i => if i.val = y then 1 else 0, fun i j hi hj => Fin.ext (by simp_all)⟩

theorem smul_letter (g : Key n) (y : Fin n) : g • letter n y = letter n (g y) :=
  Subtype.ext <| funext fun _ : Fin n =>
    if_congr (Fin.val_inj.trans (Equiv.Perm.inv_eq_iff_eq.trans Fin.val_inj.symm)) rfl rfl

theorem letter_injective : Function.Injective fun y : Fin n => letter n y := fun y z same => by
  have bit : (if y.val = y then (1 : F2) else 0) = if y.val = z then 1 else 0 := congrFun (congrArg Subtype.val same) y
  exact Fin.ext (by simpa using bit.symm)

end Substitution
end KeysThatCompose
