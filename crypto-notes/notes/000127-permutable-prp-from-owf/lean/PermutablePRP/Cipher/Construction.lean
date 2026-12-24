import PermutablePRP.Definitions
import PermutablePRP.Puncturing.Tree
import PermutablePRP.Tables.Hypergeometric
import PermutablePRP.Tables.Locality
import Shared.Complexity.PolyTime.Circuit.Netlist

/-!
# The cipher (Construction 8.3)

The cipher draws the table of each rectangle with coins that the function `F_k` gives to the rectangle's name. A permuted key
has two parts. The patch lists the tables of the few rectangles that `Γ` touches, as they are either before or after the
rearrangement. Underneath is the key of `F_k`, punctured at the same rectangles.
-/

noncomputable section
namespace PermutablePRP
open Complexity Cryptography Equiv Finset

variable {lam N : ℕ}

/-- The name of a rectangle: its two strings, each padded to `n` bits. -/
def name (N : ℕ) (r : Rect) : Str (width N + width N) :=
  Fin.append (pad (width N) (r.1.map F2.ofBool)) (pad (width N) (r.2.map F2.ofBool))

theorem name_injective : Set.InjOn (name N) (rects N) := fun r hr r' hr' h => by
  have injective {u v : Word} (hu : u.length < width N) (hv : v.length < width N)
      (h : pad (width N) (u.map F2.ofBool) = pad (width N) (v.map F2.ofBool)) : u = v :=
    List.map_injective_iff.2 (by decide : ∀ a b, F2.ofBool a = F2.ofBool b → a = b) (pad_injective (by simpa) (by simpa) h)
  rw [mem_coe, mem_rects] at hr hr'
  have ⟨rows, columns⟩ := Prod.mk.inj (congrArg (Fin.appendEquiv (width N) (width N)).symm h)
  simp only [name, Fin.append_left, Fin.append_right] at rows columns
  exact Prod.ext (injective hr.1 hr'.1 rows) (injective hr.2 hr'.2 columns)

/-- The rows whose dots are moved: the paper's set `A`. -/
def movedRows (side : Side) (Γ π : Perm (Fin N)) : Finset (Fin N) :=
  match side with
  | .inputs => Γ.support
  | .outputs => Γ.support.image π.symm

/-- The rectangles that meet both these rows and their columns: the paper's set `W`. -/
def affected (side : Side) (Γ π : Perm (Fin N)) : Finset Rect := touched (movedRows side Γ π) ((movedRows side Γ π).image π)

/-- A list of rectangles, each with the top left entry of its table. The margins give the other entries. -/
abbrev Patch : Type := List (Rect × Binary ℕ)

/-- The tables of `π` on `W`, in a fixed order. -/
def patch (π : Perm (Fin N)) (W : Finset Rect) : Patch := (sorted W).map fun r => (r, ⟨(tableAt (count π) r).t₀₀⟩)

/-- A patch overrides the choices that it lists. -/
def Rule.patched (rule : Rule) (patch : Patch) : Rule := fun r m => ((patch.lookup r).getD ⟨rule r m⟩).val

abbrev PermutedKey (lam : ℕ) : Type := Patch × Punctured lam

/-- A permuted key as a string: its code, padded with zeros. -/
def PermutedKey.write (m : ℕ) (key : PermutedKey lam) : Str m := fun i => F2.ofBool ((encode key).getD i false)

/-- The permuted key whose code begins the string. -/
def PermutedKey.read (lam : ℕ) (s : List F2) : PermutedKey lam := (ofPrefix _ (s.map F2.toBool)).getD ([], [])

namespace Sampler
variable (sampler : Sampler) (G : Str lam → Str lam × Str lam)

/-- The number of coins for one table, at the precision `κ = λ + 2n`. -/
abbrev leaves (lam N : ℕ) : ℕ := sampler.coins (width N) (lam + 2 * width N)

/-- The paper's `ρ`, which gives each name a seed for each of its coins. -/
abbrev Coins (lam N : ℕ) : Type := Values lam (width N + width N) (sampler.leaves lam N)

/-- Each table is drawn by the sampler. A coin is the first bit of its seed. -/
def rule (N : ℕ) (ρ : sampler.Coins lam N) : Rule := fun r m =>
  sampler.draw (width N) (lam + 2 * width N) m fun j => orZero (ρ (name N r) j) 0

/-- The paper's `π_ρ`. The cipher with the key `k` is `π_ρ` for `ρ = F_k`. -/
def perm (N : ℕ) (ρ : sampler.Coins lam N) : Perm (Fin N) := (sampler.rule N ρ).perm N

/-- The algorithm Permute, where `tree` has the seeds that grow from the key. -/
def permute (tree : Seeds lam) (side : Side) (Γ : Perm (Fin N)) (c : Bool) : PermutedKey lam :=
  let π := sampler.perm N (values tree)
  let W := affected side Γ π
  (patch (permuted side Γ c π) W, puncture tree (W.image (name N)))

/-- The permutation that a permuted key computes. A table that the patch does not list is drawn with its coins. -/
def eval (N : ℕ) (key : PermutedKey lam) : Perm (Fin N) := ((sampler.rule N (values (regrow G key.2))).patched key.1).perm N

/-- **Construction 8.3.** The permuted keys for `q` moved points are padded to a common length, a polynomial of degree `e`. -/
def cipher (e N : ℕ) : Cipher lam N where
  perm k := sampler.perm N (values (ggm G k))
  keyLength q := (lam + width N + q + 2) ^ e
  permute side k Γ c := (sampler.permute (ggm G k) side Γ c).write _
  eval s := sampler.eval G N (.read lam s)
  evalInv s := (sampler.eval G N (.read lam s)).symm

end Sampler
end PermutablePRP
