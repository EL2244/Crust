import QuantumSponge.Circuit.HashGate
import QuantumSponge.Circuit.Parameters

/-! # The value of a path, with one query to each hash function

The value f(p) consists of some bits of a hash and, in the other positions, of the simulator's own bits. Undoing the padding shows
which message to ask for and which block of its hash to keep. This is the only place where the padding matters. -/

noncomputable section
namespace QuantumSponge.Circuit
open Matrix Shared.Quantum Complexity
variable [Family]

namespace Parameters
variable (p : Parameters)

/-- The path `q` is the message `m`, padded for `g`, followed by `j` blocks of zeros. If it has no such form, then `j` is too large. -/
def Unpadded (g : Member) (q : List (Word p.r)) (m : Word ((p.t + 2) * p.r + 1)) (j : ℕ) : Prop :=
  ∀ M k, p.padOf g M ++ List.replicate k 0 = q ↔ unpad (List.ofFn m) = M ∧ j = k ∧ j < p.t + 2

/-- Block `j` of a hash of `g` shows bit `i` of the state. -/
def Shows (g : Member) (j i : ℕ) : Prop := j < p.t + 2 ∧ i < p.rate g ∧ (j * p.rate g + i : ℕ) < p.d g

open Classical in
/-- What has to be added to `y` so that it begins with block `j` of the hash `h`. -/
def patch {w : ℕ} (g : Member) (j : ℕ) (h : Word w) (y : Word (p.r + p.c)) : Word (p.r + p.c) :=
  fun i => if p.Shows g j i then y i + h.bit (j * p.rate g + i) else 0

section
variable {p} {q : List (Word p.r)} {m : Member → Word ((p.t + 2) * p.r + 1)} {j : Member → ℕ} (h : ∀ g, p.Unpadded g q (m g) (j g))
include h

theorem hashBit_eq_some {i : Fin (p.r + p.c)} {x : Message × ℕ} : p.scheme.hashBit q i = some x ↔
    ∃ g, p.Shows g (j g) i ∧ (Family.message.symm (g, unpad (List.ofFn (m g))), j g * p.rate g + i) = x := by
  simp only [Scheme.hashBit, Option.bind_eq_some_iff, Scheme.owner_eq_some, Option.ite_none_right_eq_some, Option.some.injEq]
  constructor
  · rintro ⟨⟨message, k⟩, ⟨-, path⟩, inside, rfl⟩
    obtain ⟨⟨g, M⟩, rfl⟩ := Family.message.symm.surjective message
    obtain ⟨rfl, rfl, short⟩ := (h g M k).1 path
    simp only [Equiv.apply_symm_apply] at inside ⊢
    exact ⟨g, ⟨short, inside⟩, rfl⟩
  · rintro ⟨g, ⟨short, inside⟩, rfl⟩
    refine ⟨(Family.message.symm (g, unpad (List.ofFn (m g))), j g), ?_⟩
    simp only [Equiv.apply_symm_apply, and_true]
    exact ⟨⟨lt_of_le_of_lt (Nat.cast_le.2 (Nat.le_add_right _ _)) inside.2, (h g _ _).2 ⟨rfl, rfl, short⟩⟩, inside⟩

/-- At most one member has anything to add to a path. -/
theorem value_eq (H : Hash Message) (y : Word (p.r + p.c)) :
    p.scheme.value H q y = y + ∑ g, p.patch g (j g) (hashWord (p.d g) (Family.oracle H g) (m g)) y := by
  funext i
  have shown {g} (yes : p.Shows g (j g) i) := (hashBit_eq_some h).2 ⟨g, yes, rfl⟩
  rw [Scheme.value, Pi.add_apply, Finset.sum_apply]
  unfold patch
  cases bit : p.scheme.hashBit q i with
  | none =>
    rw [Finset.sum_eq_zero fun g _ => ite_eq_right fun yes => Option.some_ne_none _ ((shown yes).symm.trans bit)]
    exact (add_zero _).symm
  | some x =>
    obtain ⟨g, yes, rfl⟩ := (hashBit_eq_some h).1 bit
    have alone {g'} (yes' : p.Shows g' (j g') i) : g' = g :=
      congrArg Prod.fst (Family.message.symm.injective (congrArg Prod.fst (Option.some.inj ((shown yes').symm.trans bit))))
    have inside : j g * p.rate g + i < (p.t + 2) * p.r :=
      lt_of_lt_of_le (by rw [Nat.succ_mul]; exact Nat.add_lt_add_left yes.2.1 _) (Nat.mul_le_mul yes.1 (p.rate_mem g).2)
    rw [Finset.sum_eq_single g (fun _ _ ne => ite_eq_right (mt alone ne)) (by simp), ite_eq_left yes, Word.bit_of_lt _ inside, hashWord,
      ite_eq_left yes.2.2]
    exact (CharTwo.add_cancel_left _ _).symm

end

theorem patch_add {w : ℕ} (g : Member) (j : ℕ) (h h' : Word w) : p.patch g j (h + h') 0 = p.patch g j h 0 + p.patch g j h' 0 := by
  funext i
  simp only [patch, Pi.add_apply, Word.bit]
  split_ifs <;> simp

/-- The value is the oracle's part plus the simulator's own. -/
theorem value_eq_add (H : Hash Message) (q : List (Word p.r)) (y : Word (p.r + p.c)) :
    p.scheme.value H q y = p.scheme.value H q 0 + p.scheme.value 0 q y := by
  funext i
  simp only [Scheme.value, Pi.add_apply]
  cases p.scheme.hashBit q i <;> simp

end Parameters

variable {X α : Parameters → Type} [∀ p, Bits (α p)]

/-- The path `q x` has been written out. -/
structure Spelled (e : ∀ p, X p → α p) (q : ∀ p : Parameters, X p → List (Word p.r)) : Prop where
  blocks : Held e byIndex fun p x i => num ((q p x).getD i 0)
  length : Scalar e fun p x => (q p x).length
  short : ∀ p x, (q p x).length < p.t + 3

variable {e : ∀ p, X p → α p} {q : ∀ p : Parameters, X p → List (Word p.r)}

theorem cheap_patch (g : Member) {j : ∀ p, X p → ℕ} (hj : Scalar e j) (le : ∀ p x, j p x ≤ rows p)
    {h : ∀ p : Parameters, X p → Word ((p.t + 2) * p.r)} {y : ∀ p : Parameters, X p → Word (p.r + p.c)} (hh : Cheap e h) (hy : Cheap e y) :
    Cheap e fun p x => p.patch g (j p x) (h p x) (y p x) := by
  classical
  have part {β : Parameters → Type} [∀ p, Bits (β p)] {v : ∀ p, X p → β p} (hv : Cheap e v) (u : ∀ p, β p → ℕ → ℕ → Bit)
      (hu : ∀ p j i, IsProj (u p · j i)) :=
    Cheap.lookup (f := fun (p : Parameters) x j (i : Fin (p.r + p.c)) => if p.Shows g j i then u p (v p x) j i else 0)
      (hv.wire (fun p v (j : Fin (rows p + 1)) (i : Fin (p.r + p.c)) => if p.Shows g j i then u p v j i else 0)
        fun p => .pi fun _ => .pi fun _ => .ite _ (hu p _ _) (.const _)) narrow_state hj le
  refine ((part hy (fun _ y _ i => y.bit i) fun _ _ => isProj_bit).add narrow_state.affordable
    (part hh (fun p h j i => h.bit (j * p.rate g + i)) fun _ _ _ => isProj_bit _)).congr fun p x => funext fun i => ?_
  by_cases yes : p.Shows g (j p x) i <;> simp [Parameters.patch, yes]

namespace Spelled
variable (S : Spelled e q)
include S

/-- Fill the path up with blocks of zeros, run the given circuit, and take those blocks off its count. -/
theorem exists_unpadded (g : Member) : ∃ (m : ∀ p : Parameters, X p → Word ((p.t + 2) * p.r + 1)) (j : ∀ p, X p → ℕ),
    Cheap e m ∧ Scalar e j ∧ (∀ p x, j p x ≤ rows p) ∧ ∀ (p : Parameters) x, p.Unpadded g (q p x) (m p x) (j p x) := by
  obtain ⟨out, result, undoes⟩ : ∃ out : ∀ p : Parameters, X p → Word ((p.t + 2) * p.r + 1) × Word (p.t + 2), Cheap e out ∧
      ∀ (p : Parameters) x M k, p.padOf g M ++ List.replicate k 0 = q p x ++ List.replicate (p.t + 2 - (q p x).length) 0 ↔
        unpad (List.ofFn (out p x).1) = M ∧ (out p x).2.bit k = 1 := by
    choose f circuit undoes using fun p : Parameters => p.unpads g
    have filled : Cheap e fun p x (i : Fin (p.t + 2)) => (q p x).getD i 0 :=
      ((S.blocks.arr.words fun p => p.r).wire (fun p y (i : Fin (p.t + 2)) => y i.castSucc.castSucc) fun _ => .pi fun _ => .apply _).congr
        fun _ _ => funext fun _ => bin_num _
    refine ⟨_, filled.map circuit affordable_extra, fun p x M k => ?_⟩
    rw [← ofFn_getD (Nat.le_of_lt_succ (S.short p x))]
    rcases lt_or_ge k (p.t + 2) with lt | ge
    · rw [Word.bit_of_lt _ lt]; exact undoes p _ M ⟨k, lt⟩
    · refine iff_of_false (fun eq => p.compliant.ne_nil _ (List.eq_nil_of_length_eq_zero (l := p.padOf g M) ?_))
        (by simp [Word.bit_of_le _ ge])
      have := congrArg List.length eq
      rw [List.length_append, List.length_replicate, List.length_ofFn] at this
      omega
  have flags := result.snd.testBits (fun _ => Word.bit) fun _ => isProj_bit
  obtain ⟨z, hz, le, finds⟩ := flags.find fun p x i j hi hj =>
    (p.compliant.injective (((undoes p x _ i).2 ⟨rfl, hi⟩).trans ((undoes p x _ j).2 ⟨rfl, hj⟩).symm)).2
  have added : Scalar e fun p x => p.t + 2 - (q p x).length :=
    (Held.lastRow.sub (S.length.add (.numeral 1))).congr fun _ _ _ => Nat.add_sub_add_right _ 1 _
  have count : Scalar e fun p x => if (out p x).2.bit (z p x) = 1 ∧ p.t + 2 - (q p x).length ≤ z p x
      then z p x - (p.t + 2 - (q p x).length) else rows p := ((flags.lookup hz le).and (added.le hz)).ite (hz.sub added) .lastRow
  refine ⟨_, _, result.fst, count, fun p x => ?_, fun p x M k => ?_⟩
  · have := le p x
    split_ifs <;> omega
  have inside {k} (h : (out p x).2.bit k = 1) : k < p.t + 2 := not_le.1 fun ge => by simp [Word.bit_of_le _ ge] at h
  have last : rows p = p.t + 3 := rfl
  rw [← List.append_left_inj (List.replicate (p.t + 2 - (q p x).length) 0), List.append_assoc, List.replicate_append_replicate, undoes]
  refine and_congr_right fun _ => ⟨fun set => ?_, fun h => ?_⟩
  · have := inside set
    rw [finds p x _ (by omega) set, ite_eq_left ⟨set, by omega⟩]
    omega
  · split_ifs at h with found
    exacts [(congrArg _ (by omega)).trans found.1, by omega]

/-- The simulator's own part of the value is cheap. -/
theorem ownBits {Y β : Parameters → Type} [∀ p, Bits (β p)] {e' : ∀ p, Y p → β p} (u : ∀ p, Y p → X p)
    (hu : Cheap e' fun p y => e p (u p y)) {y : ∀ p : Parameters, Y p → Word (p.r + p.c)} (hy : Cheap e' y) :
    Cheap e' fun p x => p.scheme.value 0 (q p (u p x)) (y p x) := by
  choose m j _ hj le unpadded using S.exists_unpadded
  have each (g) := cheap_patch g ((hj g).via u hu) (fun p _ => le g p _) (.const fun _ => 0) hy
  refine (hy.add narrow_state.affordable (.sum narrow_state.affordable each .univ)).congr fun p x => ?_
  rw [Parameters.value_eq (unpadded · p _)]
  exact congrArg (y p x + ·) (Finset.sum_congr rfl fun g _ => congrArg (p.patch g _ · _) (funext fun _ => (ite_self _).symm))

/-- The oracle's part is added to a register by one query to each hash function. -/
theorem addHash [Short α] : Local Family.size e fun p H x => basisMap (· + p.scheme.value H (q p x) 0) := by
  choose m j hm hj le unpadded using S.exists_unpadded
  have block (g) := cheap_patch g ((hj g).via (fun p (x : X p × Word ((p.t + 2) * p.r)) => x.1) cheap_context) (fun p _ => le g p _)
    cheap_register (.const fun _ => 0)
  have each (g) := Local.addHash g affordable_path narrow_state.affordable (hm g) (f := fun p x h => p.patch g (j g p x) h 0)
    (fun p _ => p.patch_add g _) (block g)
  exact (Local.addSum narrow_state.affordable each .univ).congr fun p H x => by
    rw [Parameters.value_eq (unpadded · p x), zero_add]; rfl

end Spelled

end QuantumSponge.Circuit
