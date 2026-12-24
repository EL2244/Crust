import QuantumSponge.Circuit.Lists
import QuantumSponge.Definitions.Circuits
import QuantumSponge.Hashing.Padding
import QuantumSponge.Hashing.SpongeScheme

/-! # The usual padding rules are undone by Õ(ℓ r) gates

The bits of the message stay in their places, so only its length has to be found. Row `m` tests whether the path goes on after `m` bits
as the padding would. The padding has at most ten ones, so it is enough to look at ten bits and to count the ones from there on. -/

noncomputable section
namespace QuantumSponge.Circuit
open Complexity Finset
variable {r : ℕ}

/-! ## A path as a string of bits -/

/-- Bit `n` of a path that is continued by zeros. -/
def flat (p : List (Word r)) (n : ℕ) : Bit := pathBit p (n / r) (n % r)

section
variable {p q : List (Word r)} {n j : ℕ} (pos : 0 < r)
include pos

theorem flat_of_le (le : p.length * r ≤ n) : flat p n = 0 := by simp [flat, pathBit, Word.bit, (Nat.le_div_iff_mul_le pos).2 le]

theorem flat_append_left (lt : n < p.length * r) : flat (p ++ q) n = flat p n := by
  simp only [flat, pathBit, List.getD_append _ _ _ _ ((Nat.div_lt_iff_lt_mul pos).2 lt)]

theorem flat_append_blocks (s : List Bit) : flat (p ++ blocks r s) (p.length * r + n) = s.getD n 0 := by
  rw [← pathBit_blocks_div_mod pos, flat, Nat.add_comm, Nat.add_mul_div_right _ _ pos, Nat.add_mul_mod_self_right]
  simp only [pathBit, List.getD_append_right _ _ _ _ (Nat.le_add_left _ _), Nat.add_sub_cancel]

theorem append_zeros_eq_iff : p ++ List.replicate j 0 = q ↔ p.length + j = q.length ∧ ∀ n, flat q n = flat p n := by
  refine ⟨by rintro rfl; simp [flat, pathBit_append_zeros], fun ⟨length, bits⟩ => List.ext_getElem (by simpa) fun k h h' => ?_⟩
  have same : (p ++ List.replicate j 0).getD k 0 = q.getD k 0 := funext fun i => by
    have := (bits (i + r * k)).symm
    rwa [flat, flat, Nat.add_mul_div_left _ _ pos, Nat.add_mul_mod_self_left, Nat.div_eq_of_lt i.2, Nat.mod_eq_of_lt i.2, Nat.zero_add,
      pathBit, pathBit, Word.bit, Word.bit, dite_eq_left i.2, dite_eq_left i.2, ← getD_append_replicate p j] at this
  rwa [List.getD_eq_getElem _ _ h, List.getD_eq_getElem _ _ h'] at same

end

theorem isProj_flat {ℓ : ℕ} (n : ℕ) : IsProj fun x : Fin ℓ → Word r => flat (List.ofFn x) n := by
  refine (isProj_bit _).comp ?_
  by_cases h : n / r < ℓ
  · simpa [h] using IsProj.apply (δ := fun _ : Fin ℓ => Word r) ⟨_, h⟩
  · simpa [h] using IsProj.const (α := Fin ℓ → Word r) (0 : Word r)

theorem unpad_append_zeros (s : List Bit) (k : ℕ) : unpad (s ++ List.replicate k 0) = unpad s := by simp [unpad, List.rdropWhile]

theorem unpad_marked {M : List Bit} {w : ℕ} (short : M.length ≤ w) :
    unpad (List.ofFn fun i : Fin (w + 1) => (M ++ [1]).getD i 0) = M := by
  rw [ofFn_getD (by simpa), unpad_append_zeros]
  simp [unpad]

/-- A string has exactly the ones `S` after its first `m` bits if it has these, and no more than their number. -/
theorem ones_eq_iff {f : ℕ → Bit} {S : Finset ℕ} {m n : ℕ} (le : m ≤ n) (zero : ∀ i, n ≤ i → f i = 0) :
    (∀ i, f (m + i) = 1 ↔ i ∈ S) ↔
      (∀ i ∈ S, f (m + i) = 1) ∧ ∑ i ∈ range n, flag (f i = 1) ≤ ∑ i ∈ range m, flag (f i = 1) + #S := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  have mem (i) : f (m + i) = 1 ↔ i ∈ (range k).filter fun i => f (m + i) = 1 := by
    rw [mem_filter, mem_range]
    exact (and_iff_right_of_imp fun one => not_le.1 fun ge => by simp [zero _ (Nat.add_le_add_left ge m)] at one).symm
  rw [sum_range_add, Nat.add_le_add_iff_left, sum_flag]
  generalize ((range k).filter fun i => f (m + i) = 1) = A at mem
  simp only [mem]
  rw [← Finset.ext_iff]
  exact ⟨by rintro rfl; simp, fun h => (eq_of_subset_of_card_le h.1 h.2).symm⟩

/-! ## Finding the end of the message -/

/-- A padding rule that puts `start` before a message of `m` bits and `tail m` after it, and the length `ℓ` of the paths. -/
structure Rule : Type where
  (r ℓ : ℕ)
  pos : 0 < r
  long : 0 < ℓ
  start : List (Word r)
  tail : ℕ → List Bit
  sparse : ∀ m i, (tail m).getD i 0 = 1 → i = (tail m).length - 1 ∨ i < 9
  compliant : SpongeCompliant fun M => start ++ blocks r (M ++ tail M.length)

/-- There is one row for each bit. -/
@[reducible] instance : Scale Rule where
  rows p := p.ℓ * p.r
  width _ := 1
  rows_pos p := Nat.mul_pos p.long p.pos
  width_pos _ := Nat.one_pos

namespace Rule
variable (p : Rule) (x : Fin p.ℓ → Word p.r)

def pad (M : List Bit) : List (Word p.r) := p.start ++ blocks p.r (M ++ p.tail M.length)

/-- The number of blocks of a padded message of `m` bits. -/
def size (m : ℕ) : ℕ := p.start.length + (m + (p.tail m).length + p.r - 1) / p.r

/-- The places of the ones in `tail m`. -/
def ones (m : ℕ) : Finset ℕ := (insert ((p.tail m).length - 1) (range 9)).filter ((p.tail m).getD · 0 = 1)

/-- The bits of the path `x` after its fixed blocks. -/
def body (i : ℕ) : Bit := flat (List.ofFn x) (p.start.length * p.r + i)

def message (m : ℕ) : List Bit := (List.range m).map (p.body x)

/-- Outside the first `m` bits of its body, the path is what the padding of `m` bits would make it. -/
def EndsAt (m : ℕ) : Prop :=
  p.size m ≤ p.ℓ ∧ (∀ i < p.start.length * p.r, flat (List.ofFn x) i = flat p.start i) ∧ ∀ i, p.body x (m + i) = (p.tail m).getD i 0

variable {p x} {m m' j : ℕ} {M : List Bit}

theorem length_message : (p.message x m).length = m := by simp [message]

theorem le_of_size_le (h : p.size m ≤ p.ℓ) : p.start.length * p.r + m ≤ p.ℓ * p.r := by
  have := Nat.lt_div_mul_add (a := m + (p.tail m).length + p.r - 1) p.pos
  refine le_trans ?_ (Nat.mul_le_mul_right _ h)
  rw [size, Nat.add_mul]
  omega

theorem pad_eq_iff : p.pad M ++ List.replicate j 0 = List.ofFn x ↔
    p.message x M.length = M ∧ p.EndsAt x M.length ∧ j = p.ℓ - p.size M.length := by
  have length : (p.pad M).length = p.size M.length := by simp [pad, size, length_blocks]
  have halves : (∀ n, flat (List.ofFn x) n = flat (p.pad M) n) ↔
      (∀ i < p.start.length * p.r, flat (List.ofFn x) i = flat p.start i) ∧ ∀ i, p.body x i = (M ++ p.tail M.length).getD i 0 := by
    refine ⟨fun h => ⟨fun i lt => (h i).trans (flat_append_left p.pos lt), fun i => (h _).trans (flat_append_blocks p.pos _)⟩,
      fun h n => ?_⟩
    obtain lt | ⟨i, rfl⟩ := (lt_or_ge n (p.start.length * p.r)).imp_right Nat.exists_eq_add_of_le
    exacts [(h.1 n lt).trans (flat_append_left p.pos lt).symm, (h.2 i).trans (flat_append_blocks p.pos _).symm]
  have parts (f : ℕ → Bit) (t : List Bit) :
      (∀ i, f i = (M ++ t).getD i 0) ↔ (List.range M.length).map f = M ∧ ∀ i, f (M.length + i) = t.getD i 0 := by
    refine ⟨fun h => ⟨List.ext_getElem (by simp) fun i _ lt => ?_, fun i => ?_⟩, fun h n => ?_⟩
    · simp [h, List.getElem?_append_left lt, lt]
    · simp [h, List.getElem?_append_right]
    obtain lt | ⟨i, rfl⟩ := (lt_or_ge n M.length).imp_right Nat.exists_eq_add_of_le
    · simpa [List.getElem?_append_left lt, lt] using congrArg (·.getD n 0) h.1
    · simp [h.2, List.getElem?_append_right]
  rw [append_zeros_eq_iff p.pos, length, List.length_ofFn, halves, parts]
  exact ⟨fun ⟨_, head, body, tail⟩ => ⟨body, ⟨by omega, head, tail⟩, by omega⟩,
    fun ⟨body, ⟨_, head, tail⟩, _⟩ => ⟨by omega, head, body, tail⟩⟩

/-- Since the rule is sponge-compliant, only one length is possible. -/
theorem EndsAt.unique (h : p.EndsAt x m) (h' : p.EndsAt x m') : m = m' := by
  have padded {m} (h : p.EndsAt x m) : p.pad (p.message x m) ++ List.replicate (p.ℓ - p.size m) 0 = List.ofFn x :=
    pad_eq_iff.2 (by rw [length_message]; exact ⟨rfl, h, rfl⟩)
  simpa only [length_message] using congrArg List.length (p.compliant.injective ((padded h).trans (padded h').symm)).1

/-- The input of the circuit. -/
abbrev input (p : Rule) (x : Fin p.ℓ → Word p.r) : Fin p.ℓ → Word p.r := x

theorem tested_flat (place : Rule → ℕ → ℕ) : Tested input byIndex fun p x i => flat (List.ofFn x) (place p i) = 1 :=
  Cheap.refl.testBits (fun p x i => flat (List.ofFn x) (place p i)) fun _ _ => isProj_flat _

theorem tested_body (place : Rule → ℕ → ℕ) : Tested input byIndex fun p x i => p.body x (place p i) = 1 :=
  tested_flat fun p i => p.start.length * p.r + place p i

/-- All lengths are tested at once, with one pass that counts the ones. -/
theorem tested_endsAt : Tested input byIndex EndsAt := by
  have same : ∀ a b : Bit, a = b ↔ (a = 1 ↔ b = 1) := by decide
  have expected := Tested.table (e := input) fun p i => flat p.start i = 1
  have head := ((Tested.table fun (p : Rule) i => i < p.start.length * p.r).imp
    (((tested_flat fun _ i => i).imp expected).and (expected.imp (tested_flat fun _ i => i)))).allRows
  have one (place : Rule → ℕ → ℕ) := (Tested.table fun (p : Rule) m => (p.tail m).getD (place p m) 0 = 1).imp
    (tested_body fun p m => m + place p m)
  have present : Tested input byIndex fun p x m => ∀ i ∈ p.ones m, p.body x (m + i) = 1 :=
    ((one fun p m => (p.tail m).length - 1).and (.all (fun i => one fun _ _ => i) 9)).congr fun _ _ _ => by
      simp only [ones, mem_filter, and_imp, forall_mem_insert, mem_range]
  have number := (Arr.const (e := input) (fun p m => #(p.ones m)) (narrow_const 4) fun _ _ _ =>
    ((card_filter_le _ _).trans (card_insert_le _ _)).trans_lt (by simp)).held
  have bits := (tested_body fun _ i => i).held
  refine ((Tested.table fun (p : Rule) m => p.size m ≤ p.ℓ).and
    (head.spread.and (present.and (bits.total.spread.le (bits.prefixSums.add number))))).congr fun p x m => and_congr_right fun fits => ?_
  have inside : p.start.length * p.r + m ≤ rows p := le_of_size_le fits
  refine and_congr (forall_congr' fun i => ?_)
    ((ones_eq_iff (by omega) fun i ge => flat_of_le p.pos ?_).symm.trans (forall_congr' fun i => ?_))
  · rw [same (flat _ i) (flat _ i), iff_def (a := flat _ i = 1)]
    exact ⟨fun h lt => h (by omega) lt, fun h _ => h⟩
  · rw [List.length_ofFn]
    show rows p ≤ _
    omega
  · rw [same _ (List.getD ..), ones, mem_filter, mem_insert, mem_range, and_iff_right_of_imp (p.sparse m i)]
    rfl

/-- Find the length that passes, cut the body there, and set the flag that goes with that length. -/
theorem unpads : ∃ s, Affordable s ∧ ∀ p : Rule, Unpads p.pad p.ℓ (s p) := by
  classical
  obtain ⟨m, hm, le, finds⟩ := tested_endsAt.find fun _ _ _ _ => EndsAt.unique
  have marked := ((Arr.index.held.eq hm.spread).or ((Arr.index.held.lt hm.spread).and (tested_body fun _ i => i))).bits.congr
    (f' := fun (p : Rule) x (i : Fin (rows p + 1)) => (p.message x (m p x) ++ [1]).getD i 0) fun p x => funext fun i => by
      rcases lt_trichotomy i.val (m p x) with lt | eq | gt
      · simpa [message, List.getElem?_append, lt, lt.ne] using (by decide : ∀ a : Bit, (if a = 1 then 1 else 0) = a) (p.body x i)
      · simp [message, eq]
      · have past : (p.message x (m p x) ++ [1]).length ≤ i.val := by rwa [List.length_append, length_message]
        simp [gt.ne', gt.not_gt, List.getElem?_eq_none past]
  have zeros := (Arr.const (e := input) (fun p m => p.ℓ - p.size m) narrow_log fun p _ _ =>
    ((Nat.sub_le _ _).trans (Nat.le_mul_of_pos_right _ p.pos)).trans_lt (rows_lt_two_pow p)).held.lookup hm le
  have flags := ((tested_endsAt.lookup hm le).spread.and (Arr.index.held.eq zeros.spread)).bits.wire
    (fun p y (j : Fin p.ℓ) => y (j.castLE (Nat.le_succ_of_le (Nat.le_mul_of_pos_right _ p.pos)))) fun _ => .pi fun _ => .apply _
  obtain ⟨s, hs, circuits⟩ := marked.pair flags
  refine ⟨s, hs, fun p => (circuits p).imp fun f h => ⟨h.1, fun x M j => ?_⟩⟩
  rw [pad_eq_iff, h.2 x]
  dsimp only
  rw [unpad_marked (length_message.trans_le (le p x))]
  simp only [Fin.val_castLE, ite_eq_left_iff, zero_ne_one, imp_false, not_not]
  refine ⟨fun h => ?_, by rintro ⟨rfl, h⟩; rwa [length_message, and_iff_right rfl]⟩
  rwa [finds p x _ (Nat.le_of_add_left_le (le_of_size_le h.2.1.1)) h.2.1]

end Rule

end Circuit

variable {r : ℕ} {pad : List Bit → List (Word r)}

theorem UsualPadding.spongeCompliant (usual : UsualPadding pad) (pos : 0 < r) : SpongeCompliant pad := by
  obtain ⟨start, suffix, -, rule, mem, rfl⟩ := usual
  have compliant : SpongeCompliant rule := by
    obtain rfl | rfl : rule = pad10 r ∨ rule = pad101 r := by simpa using mem
    exacts [spongeCompliant_pad10 pos, spongeCompliant_pad101 pos]
  exact ⟨fun _ => List.append_ne_nil_of_right_ne_nil _ (compliant.ne_nil _), fun _ _ j eq =>
    List.append_cancel_right (compliant.eq_of_append _ _ j (List.append_cancel_left (eq.trans (List.append_assoc ..))))⟩

open Circuit in
/-- On paths of `ℓ` blocks, the usual padding rules are undone by Õ(ℓ r) gates. -/
theorem unpads_usualPadding : ∃ k : ℕ, ∀ (r ℓ : ℕ) (pad : List Bit → List (Word r)), 0 < r → UsualPadding pad →
    Unpads pad ℓ (ℓ * r * (Nat.log 2 (ℓ * r) + 2) ^ k) := by
  obtain ⟨s, hs, unpads⟩ := Rule.unpads
  obtain ⟨k, K, few⟩ := hs.exists_le
  refine ⟨k, fun r ℓ pad pos usual => ?_⟩
  rcases ℓ.eq_zero_or_pos with rfl | long
  · exact ⟨fun _ => 0, (Complexity.IsProj.const _).hasCirc, fun _ _ j => j.elim0⟩
  have compliant := usual.spongeCompliant pos
  obtain ⟨start, tail, sparse, rfl⟩ : ∃ (start : List (Word r)) (tail : ℕ → List Bit),
      (∀ m i, (tail m).getD i 0 = 1 → i = (tail m).length - 1 ∨ i < 9) ∧ pad = fun M => start ++ blocks r (M ++ tail M.length) := by
    have ne : (0 : Bit) ≠ 1 := by decide
    obtain ⟨start, suffix, short, rule, mem, rfl⟩ := usual
    obtain rfl | rfl : rule = pad10 r ∨ rule = pad101 r := by simpa using mem
    · exact ⟨start, fun _ => suffix ++ [1], by grind, by simp [pad10]⟩
    · refine ⟨start, fun m => suffix ++ [1] ++ List.replicate ((r - (m + suffix.length + 2) % r) % r) 0 ++ [1],
        fun m => ?_, by simp [pad101]⟩
      beta_reduce
      generalize (r - (m + suffix.length + 2) % r) % r = fill
      grind
  let p : Rule := ⟨r, ℓ, pos, long, start, tail, sparse, compliant⟩
  refine (unpads p).imp fun f h => ⟨h.1.mono ((few p).trans_eq ?_), h.2⟩
  show ℓ * r * 1 * (Nat.log 2 (ℓ * r * 1) + 2) ^ k = _
  rw [Nat.mul_one]

end QuantumSponge
