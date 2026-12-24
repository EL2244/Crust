import ReversibleCircuits.Gates
import Shared.Algebra.Fields.Defs
/-!
# The ring and its moves (Section 2.1)

A move adds to each wire of a target block a random combination of some functions of a source block. In the ring these
functions are the constant 1, the bits of the source block, and for one block also the bits of its cube in `𝔽₆₄`.
-/
noncomputable section
namespace ReversibleCircuits
open Equiv Function Finset Matrix

variable {n m t : ℕ} {S : Finset (Fin n)} {u : Fin n}

/-! ## Blocks of wires -/

/-- `pad d` is the string with the bits `d` on the wires `S`, and zeros elsewhere. -/
def pad : (S → ZMod 2) →+ Str n := ExtendByZero.hom _ Subtype.val

theorem pad_of_mem (h : u ∈ S) (d : S → ZMod 2) : pad d u = d ⟨u, h⟩ := Subtype.val_injective.extend_apply d 0 ⟨u, h⟩

theorem pad_of_notMem (h : u ∉ S) (d : S → ZMod 2) : pad d u = 0 := extend_apply' d (0 : Str n) u (by simpa)

/-! ## Moves -/

/-- A move adds to each wire of `target` a linear combination of the functions `terms`, which read only `source`. -/
structure Move (n : ℕ) where
  source : Finset (Fin n)
  target : Finset (Fin n)
  terms : Finset (Str n → ZMod 2)
  disjoint : Disjoint source target
  reads : ∀ φ ∈ terms, DependsOn φ source

namespace Move
variable (M : Move n)

/-- The random choice in a move: a coefficient for each term and each target wire. -/
abbrev Coeffs := M.terms → M.target → ZMod 2

/-- What the move adds to the target block of `x`. -/
def shift (A : M.Coeffs) (x : Str n) : M.target → ZMod 2 := ∑ φ : M.terms, φ.1 x • A φ

theorem dependsOn_shift (A : M.Coeffs) : DependsOn (M.shift A) M.source := fun _ _ same =>
  sum_congr rfl fun φ _ => by rw [M.reads φ φ.2 same]

theorem shift_add_of_unread {d : Str n} (h : ∀ u ∈ M.source, d u = 0) (A : M.Coeffs) (x : Str n) :
    M.shift A (x + d) = M.shift A x :=
  M.dependsOn_shift A fun u hu => by simp [h u hu]

theorem shift_add_pad (h : Disjoint M.source S) (A : M.Coeffs) (x : Str n) (d : S → ZMod 2) :
    M.shift A (x + pad d) = M.shift A x :=
  M.shift_add_of_unread (fun _ hu => pad_of_notMem (disjoint_left.1 h hu) d) A x

/-- The permutation that the move applies. -/
def perm (A : M.Coeffs) : Perm (Str n) :=
  Involutive.toPerm (fun x => x + pad (M.shift A x)) fun x => by
    simp only [M.shift_add_pad M.disjoint, add_assoc, ZModModule.add_self, add_zero]

theorem perm_apply (A : M.Coeffs) (x : Str n) : M.perm A x = x + pad (M.shift A x) := rfl

theorem restrict_perm (A : M.Coeffs) (x : Str n) : M.target.restrict (M.perm A x) = M.target.restrict x + M.shift A x :=
  funext fun u => by simp [perm_apply, pad_of_mem]

/-- Composing two of these permutations adds their coefficients. -/
def hom : Multiplicative M.Coeffs →* Perm (Str n) :=
  .mk' (fun A => M.perm A.toAdd) fun A B => Equiv.ext fun x => by
    rw [Perm.mul_apply, perm_apply, perm_apply, perm_apply, M.shift_add_pad M.disjoint, add_right_comm, add_assoc, ← map_add]
    simp only [shift, toAdd_mul, Pi.add_apply, smul_add, sum_add_distrib]

/-- The group of the permutations that the move can apply. -/
def group : Subgroup (Perm (Str n)) := M.hom.range

theorem average_mulVec (f : Tuple n t → ℝ) (x : Tuple n t) :
    (average M.group t *ᵥ f) x = (unif M.Coeffs).ex fun A => f (M.perm A • x) := by
  rw [ReversibleCircuits.average_mulVec, group, ← law_hom]
  rfl

theorem group_le_actingOn : M.group ≤ actingOn (M.source ∪ M.target) := by
  rintro _ ⟨A, rfl⟩
  change M.perm A.toAdd ∈ _
  refine ⟨fun x u hu => ?_, fun x d hd => ?_⟩
  · simp [perm_apply, pad_of_notMem fun h => hu (mem_union_right _ h)]
  · rw [perm_apply, perm_apply, M.shift_add_of_unread fun u hu => hd u (mem_union_left _ hu), add_right_comm]

/-- A move can add any one term to any one target wire, ... -/
theorem canAdd (hu : u ∈ M.target) {φ : Str n → ZMod 2} (hφ : φ ∈ M.terms) : CanAdd M.group u φ := by
  let A : M.Coeffs := fun ψ v => if ψ = ⟨φ, hφ⟩ then if v.1 = u then 1 else 0 else 0
  refine ⟨M.perm A, ⟨.ofAdd A, rfl⟩, fun x => congrArg (x + ·) (funext fun v => ?_)⟩
  by_cases hv : v ∈ M.target
  · simp [pad_of_mem hv, shift, A, Pi.single_apply]
  · simp [pad_of_notMem hv, (ne_of_mem_of_not_mem hu hv).symm]

/-- ... and these maps generate its group. -/
theorem group_le {K : Subgroup (Perm (Str n))} (h : ∀ u ∈ M.target, ∀ φ ∈ M.terms, CanAdd K u φ) : M.group ≤ K := by
  rintro _ ⟨A, rfl⟩
  obtain ⟨π, mem, hπ⟩ := CanAdd.at_once (K := K) (S := M.target) (g := fun u x => pad (M.shift A.toAdd x) u)
    (fun u hu => (CanAdd.sum (s := univ) fun (φ : M.terms) _ => (h u hu φ φ.2).mul_const (A.toAdd φ ⟨u, hu⟩)).congr fun x => by
      simp [pad_of_mem hu, shift])
    fun u v hv x y same => congrArg (pad · u) (M.dependsOn_shift _ fun s hs => same s (M.disjoint.forall_ne_finset hs hv))
  convert mem
  ext x u
  change M.perm A.toAdd x u = _
  by_cases hu : u ∈ M.target <;> simp [perm_apply, hπ, Pi.single_apply, hu, pad_of_notMem]

end Move

/-! ## The ring -/

/-- The field with 64 elements. -/
abbrev F64 := GaloisField 2 6

/-- A partition of the wires into `m` blocks `yᵢ`, with indices modulo `m`. Each has at least four wires. The block `y₂` has six,
and its values are identified linearly with `𝔽₆₄`. -/
structure WireRing (n m : ℕ) where
  three_le : 3 ≤ m
  block : ZMod m → Finset (Fin n)
  partition : ∀ u, ∃! i, u ∈ block i
  four_le : ∀ i, 4 ≤ #(block i)
  field : (block 2 → ZMod 2) ≃ₗ[ZMod 2] F64

namespace WireRing
variable (R : WireRing n m) {i j : ZMod m}

theorem disjoint (h : i ≠ j) : Disjoint (R.block i) (R.block j) :=
  disjoint_left.2 fun u hi hj => h ((R.partition u).unique hi hj)

/-- Three consecutive blocks are distinct. -/
theorem add_ne (R : WireRing n m) (i : ZMod m) (k : ℕ) (hk : k = 1 ∨ k = 2) : i + k ≠ i :=
  fun e => Nat.not_dvd_of_pos_of_lt (by omega) (by have := R.three_le; omega)
    ((ZMod.natCast_eq_zero_iff k m).1 (add_eq_left.1 e))

theorem card_block_two : #(R.block 2) = 6 := by
  simpa [GaloisField.finrank] using R.field.finrank_eq

/-- The bits of `y₂³`. -/
def cube (x : Str n) : R.block 2 → ZMod 2 := R.field.symm (R.field ((R.block 2).restrict x) ^ 3)

/-- The functions of the block `yᵢ` that a move may add: 1, the bits of `yᵢ`, and if `i = 2` the bits of its cube. -/
inductive IsTerm : ZMod m → (Str n → ZMod 2) → Prop
  | one (i : ZMod m) : IsTerm i fun _ => 1
  | bit {i : ZMod m} (v : R.block i) : IsTerm i (· v)
  | cube (v : R.block 2) : IsTerm 2 (R.cube · v)

open Classical in
/-- The move `yᵢ ↦ yᵢ + φ (yᵢ₊₁)`. The paper's group `Xᵢ` is `(R.move i).group`. -/
def move (i : ZMod m) : Move n where
  source := R.block (i + 1)
  target := R.block i
  terms := {φ | R.IsTerm (i + 1) φ}
  disjoint := by simpa using R.disjoint (R.add_ne i 1 (.inl rfl))
  reads φ hφ x y h := by
    generalize i + 1 = j at *
    cases (mem_filter.1 hφ).2 with
    | one => rfl
    | bit v => exact h v v.2
    | cube v => simp only [cube, dependsOn_restrict _ h]

theorem mem_terms {φ : Str n → ZMod 2} : φ ∈ (R.move i).terms ↔ R.IsTerm (i + 1) φ := by simp [move]

end WireRing
end ReversibleCircuits
