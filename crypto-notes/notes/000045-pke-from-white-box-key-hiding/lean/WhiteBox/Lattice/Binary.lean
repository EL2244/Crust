import WhiteBox.Definitions.Lattice
import WhiteBox.Lattice.Words

/-!
# LWE in binary

The adversaries of the assumption read and write residues in binary. This file gives any solver that form.
-/

noncomputable section
namespace WhiteBox.Lattice
open Complexity Cryptography

variable {q m t d : ℕ} [NeZero q]

@[simp] theorem residue_digits (x : ZMod q) : residue q (digits x) = x := residue_toWord (Nat.le_pow_clog one_lt_two q) x

@[ptime] theorem ptime_digits {α : Type} {e : α → Tree} {q : α → ℕ} [∀ a, NeZero (q a)] {x : ∀ a, ZMod (q a)}
    (hq : BTime e q) (hx : BTime e x) : PTime e fun a => digits (x a) := ptime_toWord ((BTime.const 2).clog hq) hx

/-- An instance `(A, y)` with `m` samples and `t` unknowns. -/
abbrev Samples (q m t : ℕ) : Type := Matrix (Fin m) (Fin t) (ZMod q) × (Fin m → ZMod q)

/-- The same, in binary. -/
abbrev BinarySamples (q m t : ℕ) : Type := (Fin m → Fin t → Str (Nat.clog 2 q)) × (Fin m → Str (Nat.clog 2 q))

/-- Writes an instance and its solution in binary. -/
def inBinary : Samples q m t × (Fin t → ZMod q) → BinarySamples q m t × (Fin t → Str (Nat.clog 2 q))
  | ((A, y), z) => ((fun i j => digits (A i j), fun i => digits (y i)), fun j => digits (z j))

/-- A solver for `d` unknowns, used on binary instances with `t` unknowns. We have `d = t` except at `t = 0`. -/
def onDigits (le : t ≤ d) (solve : Samples q m d → Law (Fin d → ZMod q)) (x : BinarySamples q m t) :
    Law (Fin t → Str (Nat.clog 2 q)) :=
  (solve (fun i j => if h : j.val < t then residue q (x.1 i ⟨j, h⟩) else 0, fun i => residue q (x.2 i))).map
    fun z j => digits (z (j.castLE le))

theorem success_le_onDigits (le : t ≤ d) (same : d = t) (solve) (χ : Law (ZMod q)) :
    success solve (lwe q d m χ).planted ≤ success (onDigits le solve) ((lwe q t m χ).planted.map inBinary) := by
  subst same
  refine Law.ex_mono _ fun ((A, y), z) => ?_
  simp only [onDigits, inBinary, residue_digits, Fin.is_lt, dite_eq_left, Law.ex_pure, Law.pr_map]
  exact Law.pr_mono _ fun _ found => found ▸ rfl

end WhiteBox.Lattice
