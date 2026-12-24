import QuantumSponge.Iteration
import QuantumSponge.Definitions.Constructions

/-! # Hash functions from an iterated construction (Section 10.1)

Block `j` of the hash of a message is the beginning of the state of one path. In the ideal world these bits come from the random
oracle, and the simulator supplies all the other bits of the states itself. -/

noncomputable section
namespace QuantumSponge
open Shared.Quantum

/-- `F` is an additive map plus a constant. -/
def Affine {A B : Type} [AddCommGroup A] [AddCommGroup B] (F : A → B) : Prop := ∀ x y z, F (x + y - z) = F x + F y - F z

theorem affine_id {A : Type} [AddCommGroup A] : Affine (id : A → A) := fun _ _ _ => rfl

theorem affine_const {A B : Type} [AddCommGroup A] [AddCommGroup B] (v : B) : Affine fun _ : A => v :=
  fun _ _ _ => (add_sub_cancel_right _ _).symm

theorem Affine.comp {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] {F : B → C} {F' : A → B} (h : Affine F)
    (h' : Affine F') : Affine fun x => F (F' x) := fun x y z => (congrArg F (h' x y z)).trans (h _ _ _)

/-- An iterated construction with states of `b` bits, and the places in it from which hashes are read. -/
structure Scheme (Φ Z M Ω G Msg : Type) (b : ℕ) : Type extends Iteration M Ω (Word b) G where
  prim : Primitive Φ Z Ω (Word b)
  of_inverse : ∀ {z w}, prim.point z = .inr w → (∀ p, ¬Terminal p) ∧ Nat.card M * Nat.card G ≤ Nat.card (Word b)
  /-- The number of bits in the hash of a message, and in each of its blocks. -/
  length : Msg → ℕ∞
  rate : Msg → ℕ
  rate_pos : ∀ m, 0 < length m → 0 < rate m
  rate_le : ∀ m, rate m ≤ b
  /-- The path from which block `j` is read. The paper writes ι(M, j). -/
  path : Msg → ℕ → List M
  path_ne_nil : ∀ m j, path m j ≠ []
  path_prefix : ∀ m {j j'}, j ≤ j' → path m j <+: path m j'
  path_injective : ∀ {m m' : Msg} {j j' : ℕ}, (j * rate m : ℕ) < length m → (j' * rate m' : ℕ) < length m' →
    path m j = path m' j' → m = m' ∧ j = j'
  not_terminal : ∀ {m j p a}, p ++ [a] <+: path m j → ¬Terminal p
  /-- Only a terminal path shows its inner part. -/
  outer : ∀ {m j} {i : Fin b}, ¬Terminal (path m j) → i < rate m → ∀ s g, setInner s g i = s i
  /-- Answers are affine in the bits of the hash, so that one hash query gives an answer. -/
  affine_setInner : ∀ g, Affine fun s => setInner s g
  affine_input : ∀ a, Affine fun s => prim.back (input s a)

namespace Scheme
variable {Φ Z M Ω G Msg : Type} {b : ℕ} (C : Scheme Φ Z M Ω G Msg b)

/-- The hash function. -/
@[reducible] def mode : Mode Φ Msg where
  hash φ x := (C.walk (C.prim.eval φ) (C.path x.1 (x.2 / C.rate x.1))).bit (x.2 % C.rate x.1)
  length := C.length
  evaluations x := (C.path x.1 ((x.2 - 1) / C.rate x.1)).length

open Classical in
/-- The message and the number of the block that is read from the path `p`, if any. -/
def owner (p : List M) : Option (Msg × ℕ) :=
  if h : ∃ x : Msg × ℕ, (x.2 * C.rate x.1 : ℕ) < C.length x.1 ∧ C.path x.1 x.2 = p then some h.choose else none

theorem owner_eq_some {p : List M} {x : Msg × ℕ} :
    C.owner p = some x ↔ (x.2 * C.rate x.1 : ℕ) < C.length x.1 ∧ C.path x.1 x.2 = p := by
  unfold owner
  split_ifs with h
  · refine ⟨fun e => Option.some.inj e ▸ h.choose_spec, fun hx => congrArg some ?_⟩
    exact Prod.ext_iff.2 (C.path_injective h.choose_spec.1 hx.1 (h.choose_spec.2.trans hx.2.symm))
  · exact ⟨nofun, fun hx => (h ⟨x, hx⟩).elim⟩

open Classical in
/-- The bit of a hash that is read from position `i` of the state of `p`, if any. -/
def hashBit (p : List M) (i : Fin b) : Option (Msg × ℕ) :=
  (C.owner p).bind fun x =>
    if i < C.rate x.1 ∧ (x.2 * C.rate x.1 + i : ℕ) < C.length x.1 then some (x.1, x.2 * C.rate x.1 + i) else none

/-- The value f(p) of the ideal world: the bits of `H` where there are any, and those of the simulator's `y` elsewhere. -/
def value (H : Hash Msg) (p : List M) (y : Word b) : Word b := fun i => (C.hashBit p i).elim (y i) H

/-- A finite tree of paths, without its root. -/
structure IsTree (T : Finset (List M)) : Prop where
  nil_notMem : [] ∉ T
  parent_mem : ∀ {p a}, p ++ [a] ∈ T → p = [] ∨ p ∈ T
  parent_not_terminal : ∀ {p a}, p ++ [a] ∈ T → ¬C.Terminal p

variable [Finite M]

/-- All nonempty paths of at most `L` blocks that do not extend a terminal path. -/
def pathsUpTo (L : ℕ) : Finset (List M) :=
  ((List.finite_length_le M L).sep fun p => p ≠ [] ∧ ∀ p' a, p' ++ [a] <+: p → ¬C.Terminal p').toFinset

theorem mem_pathsUpTo {L : ℕ} {p : List M} :
    p ∈ C.pathsUpTo L ↔ p.length ≤ L ∧ p ≠ [] ∧ ∀ p' a, p' ++ [a] <+: p → ¬C.Terminal p' := Set.Finite.mem_toFinset _

/-- The construction on these paths. -/
@[reducible] def upTo (L : ℕ) : Setting Φ Z M Ω (Word b) G where
  toIteration := C.toIteration
  prim := C.prim
  paths := C.pathsUpTo L
  nil_notMem h := (C.mem_pathsUpTo.1 h).2.1 rfl
  parent_mem {p a} h := by
    obtain ⟨short, -, inside⟩ := C.mem_pathsUpTo.1 h
    have pre := List.prefix_append p [a]
    exact or_iff_not_imp_left.2 fun ne => C.mem_pathsUpTo.2 ⟨pre.length_le.trans short, ne, fun _ _ h => inside _ _ (h.trans pre)⟩
  parent_not_terminal h := (C.mem_pathsUpTo.1 h).2.2 _ _ (List.prefix_refl _)
  of_inverse := C.of_inverse

variable {C} {T : Finset (List M)} {p p' : List M}

omit [Finite M] in
theorem IsTree.prefix_mem (hT : C.IsTree T) (hp : p ∈ T) (pre : p' <+: p) (ne : p' ≠ []) : p' ∈ T := by
  obtain ⟨rest, rfl⟩ := pre
  induction rest generalizing p' with
  | nil => simpa using hp
  | cons a rest ih => exact (hT.parent_mem (ih (p' := p' ++ [a]) (by simp) (by simpa using hp))).resolve_left ne

/-- A small tree has only short paths. -/
theorem IsTree.mem_pathsUpTo (hT : C.IsTree T) (hp : p ∈ T) {L : ℕ} (small : T.card ≤ L) : p ∈ C.pathsUpTo L := by
  refine C.mem_pathsUpTo.2 ⟨le_trans ?_ small, fun e => hT.nil_notMem (e ▸ hp),
    fun _ _ pre => hT.parent_not_terminal (hT.prefix_mem hp pre (by simp))⟩
  have length (i) (hi : i ∈ Finset.range p.length) : (p.take (i + 1)).length = i + 1 :=
    List.length_take_of_le (Finset.mem_range.1 hi)
  refine (Finset.card_range _).ge.trans (Finset.card_le_card_of_injOn (fun i => p.take (i + 1)) (fun i hi => ?_) fun i hi j hj e => ?_)
  · exact hT.prefix_mem hp (List.take_prefix _ _) (List.ne_nil_of_length_eq_add_one (length i hi))
  · exact Nat.succ.inj ((length i hi).symm.trans ((congrArg List.length e).trans (length j hj)))

end Scheme

end QuantumSponge
