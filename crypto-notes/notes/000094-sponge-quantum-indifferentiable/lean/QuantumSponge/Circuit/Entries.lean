import QuantumSponge.Circuit.Lists
import QuantumSponge.Circuit.FreeValues
import Shared.Quantum.Permutation.Oracles

/-! # The private database

Its entries are listed twice, once by input and once by output. -/

noncomputable section
namespace QuantumSponge.Circuit
open Complexity Finset Shared.Quantum IdealOracle

abbrev Entry (b : ℕ) : Type := Word b × Word b

/-- The input of an entry for `false`, and its output for `true`. -/
def side {b : ℕ} (d : Bool) (k : Entry b) : ℕ := num (bif d then k.2 else k.1)

section
variable {b : ℕ} {U : Finset (Entry b)} {z : Bool × Word b} {a : Word b} {k : Entry b}

theorem side_injOn (h : (permutation (Word b)).IsDatabase U) (d : Bool) : Set.InjOn (side d) (U : Set (Entry b)) := fun k hk k' hk' eq => by
  have both := isDatabase_permutation.1 h k hk k' hk'
  cases d
  exacts [Prod.ext (num_injective eq) (both.1 (num_injective eq)), Prod.ext (both.2 (num_injective eq)) (num_injective eq)]

theorem eq_entry_iff : k = (permutation (Word b)).entry z a ↔ side z.1 k = num z.2 ∧ side (!z.1) k = num a := by
  obtain ⟨_ | _, x⟩ := z <;> simp [side, num_injective.eq_iff, Prod.ext_iff, and_comm]

theorem exists_entry_iff : (∃ a, k = (permutation (Word b)).entry z a) ↔ side z.1 k = num z.2 :=
  ⟨fun ⟨_, h⟩ => (eq_entry_iff.1 h).1, fun h => ⟨_, eq_entry_iff.2 ⟨h, rfl⟩⟩⟩

end

variable {P : Type} [Scale P] {X α : P → Type} [∀ p, Bits (α p)] {b : P → ℕ}

/-- Both lists are cheap. -/
structure KnowsEntries (e : ∀ p, X p → α p) (U : ∀ p, X p → Finset (Entry (b p))) : Prop where
  isDatabase : ∀ p x, (permutation (Word (b p))).IsDatabase (U p x)
  listed : ∀ d, Listed e (fun p => side (b := b p) d) U
  sides : ∀ d d', Held e (inOrder (fun p => side (b := b p) d) U) fun _ _ k => side d' k

variable {e : ∀ p, X p → α p}

namespace KnowsEntries
variable {U U' : ∀ p, X p → Finset (Entry (b p))} {z : ∀ p, X p → Bool × Word (b p)} {s : ∀ p, X p → ℕ} (K : KnowsEntries e U)
  (inverse : Test e fun p x => (z p x).1 = true)
include K inverse

theorem freeBelow (hs : Scalar e s) : Scalar e fun p x => freeBelow (side !(z p x).1) (U p x) (s p x) :=
  inverse.choice (s := fun d p x => Circuit.freeBelow (side !d) (U p x) (s p x)) fun d =>
    (hs.sub ((K.listed !d).sum ((K.sides (!d) !d).lt hs.spread).held)).congr fun _ _ _ => congrArg _ (sum_flag _ _)

theorem nthFree (hs : Scalar e s) : Scalar e fun p x => nthFree (side !(z p x).1) (U p x) (s p x) :=
  inverse.choice (s := fun d p x => Circuit.nthFree (side !d) (U p x) (s p x)) fun d =>
    (hs.add ((K.listed !d).sum (((K.sides (!d) !d).sub held_rank).le hs.spread).held)).congr fun _ _ _ => congrArg _ (sum_flag _ _)

variable (point : Scalar e fun p x => num (z p x).2)
include point

/-- The answer at `z`, plus one, or zero if there is none. -/
theorem read : Scalar e fun p x => ((permutation (Word (b p))).lookup (z p x) (U p x)).elim 0 (num · + 1) := by
  refine (inverse.choice fun d =>
    (K.listed d).sum (((K.sides d d).eq point.spread).ite ((K.sides d !d).add (.numeral 1)) (.numeral 0))).congr fun p x _ => ?_
  beta_reduce
  cases h : (permutation (Word (b p))).lookup (z p x) (U p x) with
  | none =>
    refine sum_eq_zero fun k hk => ite_eq_right fun eq => lookup_eq_none.1 h ?_
    obtain ⟨a, rfl⟩ := (exists_entry_iff (z := z p x)).2 eq
    exact ⟨a, hk⟩
  | some a =>
    have mem := entry_mem_of_lookup h
    obtain ⟨near, far⟩ := (eq_entry_iff (z := z p x) (a := a)).1 rfl
    rw [sum_eq_single_of_mem _ mem fun k hk ne => ite_eq_right fun eq => ne (side_injOn (K.isDatabase p x) _ hk mem (eq.trans near.symm)),
      ite_eq_left near, far]
    rfl

theorem has {a : ∀ p, X p → Word (b p)} (answer : Scalar e fun p x => num (a p x)) :
    Test e fun p x => (permutation (Word (b p))).entry (z p x) (a p x) ∈ U p x :=
  ((K.read inverse point).eq (answer.add (.numeral 1))).congr fun p x _ => by
    simp only [← (K.isDatabase p x).lookup_eq_some]
    cases (permutation (Word (b p))).lookup (z p x) (U p x) <;> simp [num_injective.eq_iff]

/-- Adding or removing the entry that answers `z` by `a`. -/
theorem write {a : ∀ p, X p → Word (b p)} (answer : Scalar e fun p x => num (a p x))
    (same : ∀ p x k, k ≠ (permutation (Word (b p))).entry (z p x) (a p x) → (k ∈ U p x ↔ k ∈ U' p x))
    (isDatabase : ∀ p x, (permutation (Word (b p))).IsDatabase (U' p x)) (small : ∀ p x, #(U' p x) ≤ rows p)
    (will : Test e fun p x => (permutation (Word (b p))).entry (z p x) (a p x) ∈ U' p x) : KnowsEntries e U' := by
  have new (d) : Scalar e fun p x => side d ((permutation (Word (b p))).entry (z p x) (a p x)) :=
    inverse.choice (s := fun v p x => side d ((permutation (Word (b p))).entry (v, (z p x).2) (a p x))) fun v => by
      cases d <;> cases v
      exacts [point, answer, answer, point]
  have change (d) := (K.listed d).change same (fun p x => side_injOn (isDatabase p x) d) small
    ((K.listed d).rankOf ((K.sides d d).lt (new d).spread))
    ((K.listed d).mem ((((K.sides d false).eq (new false).spread).and ((K.sides d true).eq (new true).spread)).congr fun _ _ _ =>
      (and_congr num_injective.eq_iff num_injective.eq_iff).trans Prod.ext_iff.symm)) will
  exact ⟨isDatabase, fun d => (change d).1, fun d d' => (change d).2 (K.sides d d') (new d') fun _ _ _ _ _ => rfl⟩

end KnowsEntries

end QuantumSponge.Circuit
