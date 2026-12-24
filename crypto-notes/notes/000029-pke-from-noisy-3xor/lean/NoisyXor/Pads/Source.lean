import NoisyXor.Pads.Simple
import LpnObfuscation.Lpn.LooksUniform
import Shared.Probability.Triangular

/-! # Pseudorandom matrices with three parts

This is the invariant of the rounds. A matrix is made of *slabs*, which are independent given a public string. A slab has a
row for each value `y` of the blocks, and a column for each address. It is the sum of rare errors, a part that is simple in
the blocks, and a part whose rows are combinations of a few public vectors.

A uniform matrix has this form, with one public vector for each address. Each round makes the addresses longer without using
more vectors. -/

noncomputable section
namespace NoisyXor.Pads
open Complexity Cryptography
open LpnObfuscation (LooksUniform)

variable {P A A' : Type} [Fintype P] {f c c' r L L' : ℕ} {δ δ' : ℝ}

/-- The three parts of one slab, for blocks of `f` bits indexed by `P` and for the addresses `A`. -/
structure Slab (P : Type) [Fintype P] (f : ℕ) (A : Type) (c r : ℕ) where
  error : (P → Str f) → A → F2
  simple : (P → Str f) → A → F2
  isSimple : ∀ a, IsSimple c (simple · a)
  /-- The coefficients of the `r` public vectors in each row. -/
  weight : (P → Str f) → Fin r → F2

/-- The sum of the three parts. -/
def Slab.entry (s : Slab P f A c r) (vector : (P → Str f) → Fin r → A → F2) (y : P → Str f) (a : A) : F2 :=
  s.error y a + s.simple y a + ∑ j, vector y j a * s.weight y j

/-- A public string determines the public vectors and the law of a slab. -/
structure Source (P : Type) [Fintype P] (f : ℕ) (A : Type) (c r : ℕ) where
  Public : Type
  pub : Law Public
  vector : Public → (P → Str f) → Fin r → A → F2
  slab : Public → Law (Slab P f A c r)

/-- The matrix with one slab for each element of `O`. -/
def Source.matrix (S : Source P f A c r) (O : Type) [Finite O] : Law (O × (P → Str f) → A → F2) :=
  S.pub.bind fun w => ((S.slab w).iid O).map fun s row => (s row.1).entry (S.vector w) row.2

/-- Up to `2 ^ L` slabs are pseudorandom at level `L`, and each entry errs with probability at most `δ`. -/
structure Source.Secure [Finite A] (G : GateSet) (S : Source P f A c r) (L : ℕ) (δ : ℝ) : Prop where
  pseudorandom (O : Type) [Fintype O] (few : Fintype.card O ≤ 2 ^ L) : LooksUniform G L (S.matrix O)
  rare_error (w y a) : ((S.slab w).pr fun s => s.error y a ≠ 0) ≤ δ

/-- There is a pseudorandom matrix with `c` simple products, `r` public vectors and the error `δ`. -/
def HasThreeParts (G : GateSet) (P : Type) [Fintype P] (f : ℕ) (A : Type) [Finite A] (c r : ℕ) (δ : ℝ) (L : ℕ) : Prop :=
  ∃ S : Source P f A c r, S.Secure G L δ

variable {G : GateSet} [Finite A] [Finite A']

/-- Addresses may be dropped, and all bounds may be weakened. -/
theorem HasThreeParts.mono (h : HasThreeParts G P f A c r δ L) (e : A' ↪ A) (hc : c ≤ c') (hδ : δ ≤ δ') (hL : L' ≤ L) :
    HasThreeParts G P f A' c' r δ' L' := by
  obtain ⟨S, secure⟩ := h
  let restrict (s : Slab P f A c r) : Slab P f A' c' r :=
    ⟨fun y a => s.error y (e a), fun y a => s.simple y (e a), fun a => (s.isSimple (e a)).mono hc, s.weight⟩
  refine ⟨⟨S.Public, S.pub, fun w y j a => S.vector w y j (e a), fun w => (S.slab w).map restrict⟩, fun O _ few => ?_,
    fun w y a => (secure.rare_error w y (e a)).trans hδ⟩
  simp only [Source.matrix, Law.iid, Law.pi_map]
  refine ((secure.pseudorandom O (few.trans (Nat.pow_le_pow_right two_pos hL))).mono hL).map
    (f := fun M row a => M row (e a)) (by fun_prop) ?_
  rw [law_pi_eq_pi fun _ (v : A → F2) a => v (e a), law_restrict e.injective, ← unif_pi]

/-- A uniform matrix, with the unit vectors as public vectors. -/
theorem hasThreeParts_uniform : HasThreeParts G P f (Fin r) 0 r 0 L := by
  let slab (M : (P → Str f) → Fin r → F2) : Slab P f (Fin r) 0 r := ⟨0, 0, fun _ => .zero, M⟩
  let unit (_ : P → Str f) (j a : Fin r) : F2 := if a = j then 1 else 0
  have entry (M) : (slab M).entry unit = M := by funext y a; simp [Slab.entry, slab, unit]
  refine ⟨⟨Unit, .pure (), fun _ => unit, fun _ => (unif _).map slab⟩, fun O _ _ => ?_, fun _ y a => ?_⟩
  · refine (IndistWith.of_eq ?_).mono le_rfl (by positivity)
    simp only [Source.matrix, Law.iid, Law.pi_map, Law.pure_bind, Law.map_map, entry]
    rw [← unif_pi]
    exact law_bijective (Equiv.curry O (P → Str f) (Fin r → F2)).symm.bijective
  · exact (Law.pr_eq_zero (unif _) (E := fun M => (slab M).error y a ≠ 0) fun _ h => h rfl).le

end NoisyXor.Pads
