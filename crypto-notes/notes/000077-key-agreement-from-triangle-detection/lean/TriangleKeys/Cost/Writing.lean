import TriangleKeys.Definitions.Algorithms
import Shared.Complexity.Math.F2

/-! # Where the bits of numbers, pairs and tables are -/

noncomputable section
namespace TriangleKeys
open Finset Function

variable {I J X Y : Type} [Written I] [Written J] [Written X] [Written Y] {k N : ℕ}

/-- Bit number `k` of `x`, or 0 beyond the end. -/
def bit (x : X) (k : ℕ) : F2 := (write x).getD k 0

theorem bit_of_le (x : X) (le : length X ≤ k) : bit x k = 0 := List.getD_eq_default _ _ (by simpa using le)

theorem write_eq_ofFn (x : X) : write x = List.ofFn fun k : Fin (length X) => bit x k :=
  List.ext_getElem (by simp) fun k lt _ => by simp [bit, List.getElem?_eq_getElem lt]

theorem getD_write_append (x : X) (rest : List F2) (k : ℕ) :
    (write x ++ rest).getD k 0 = if k < length X then bit x k else rest.getD (k - length X) 0 := by
  simp only [bit, List.getD_eq_getElem?_getD, List.getElem?_append, length_write]
  split_ifs <;> rfl

theorem length_pair : length (X × Y) = length X + length Y := rfl
theorem write_pair (x : X) (y : Y) : write (x, y) = write x ++ write y := rfl

theorem bit_pair (x : X) (y : Y) (k : ℕ) : bit (x, y) k = if k < length X then bit x k else bit y (k - length X) :=
  getD_write_append ..

/-! ## Binary numbers -/

theorem length_words (x : X) : (words x).length = length X := by simp [words]

theorem getD_words (x : X) (k : ℕ) : (words x).getD k 0 = (bit x k).val := List.getD_map (write x) 0 ZMod.val

theorem words_lt_two (x : X) : ∀ d ∈ words x, d < 2 := List.forall_mem_map.2 fun b _ => b.val_lt

theorem number_lt (x : X) : number x < 2 ^ length X :=
  length_words x ▸ Nat.ofDigits_lt_base_pow_length one_lt_two (words_lt_two x)

theorem bit_eq_digit (x : X) (k : ℕ) : bit x k = (number x / 2 ^ k : ℕ) := by
  rw [number, Nat.ofDigits_div_pow_eq_ofDigits_drop k two_pos _ (words_lt_two x), ← ZMod.natCast_mod, Nat.ofDigits_mod_eq_head!,
    ZMod.natCast_mod, List.head!_eq_head?_getD, List.head?_drop, words, List.getElem?_map, bit, List.getD_eq_getElem?_getD]
  cases (write x)[k]? <;> simp

private theorem sum_digits (v w : ℕ) : ∑ k ∈ range w, ((v / 2 ^ k : ℕ) : F2).val * 2 ^ k = v % 2 ^ w := by
  induction w with
  | zero => simp [Nat.mod_one]
  | succ w ih => rw [sum_range_succ, ih, Nat.mod_pow_succ, ZMod.val_natCast, mul_comm]

theorem number_eq_sum (x : X) : number x = ∑ k ∈ range (length X), (bit x k).val * 2 ^ k := by
  simp only [bit_eq_digit, sum_digits, Nat.mod_eq_of_lt (number_lt x)]

@[simp] theorem number_fin (i : Fin N) : number i = i.val := by
  rw [number_eq_sum, ← Nat.mod_eq_of_lt (i.2.trans_le (Nat.le_pow_clog one_lt_two N)), ← sum_digits]
  refine sum_congr rfl fun k hk => ?_
  have lt : k < Nat.clog 2 N := mem_range.1 hk
  simp [bit, write, lt]

theorem number_pair (x : X) (y : Y) : number (x, y) = number x + 2 ^ length X * number y := by
  simp [number, words, write_pair, Nat.ofDigits_append]

/-! ## Tables -/

section
variable [Finite I]

theorem inOrder_perm [Fintype I] : (inOrder I).Perm univ.toList := by
  rw [inOrder, Subsingleton.elim (Fintype.ofFinite I) ‹_›]
  exact List.perm_insertionSort ..

theorem mem_inOrder (i : I) : i ∈ inOrder I := by simp [inOrder]

theorem nodup_inOrder : (inOrder I).Nodup :=
  have := Fintype.ofFinite I
  inOrder_perm.nodup_iff.2 (nodup_toList _)

theorem length_inOrder : (inOrder I).length = Nat.card I := by
  have := Fintype.ofFinite I
  simp [inOrder_perm.length_eq, Nat.card_eq_fintype_card]

open Classical in
/-- The indices of a table, in the order in which its entries are written. -/
def enumerate (I : Type) [Finite I] [Written I] : Fin (Nat.card I) ≃ I :=
  (finCongr length_inOrder.symm).trans (nodup_inOrder.getEquivOfForallMemList _ mem_inOrder)

/-- The number of entries that are written before the one at `i`. -/
def rank (i : I) : ℕ := ((enumerate I).symm i).val

theorem rank_lt (i : I) : rank i < Nat.card I := Fin.is_lt _
theorem rank_injective : Injective (rank : I → ℕ) := Fin.val_injective.comp (Equiv.injective _)
@[simp] theorem rank_enumerate (k : Fin (Nat.card I)) : rank (enumerate I k) = k.val := by simp [rank]

theorem inOrder_eq_ofFn : inOrder I = List.ofFn (enumerate I) :=
  List.ext_getElem (by simp [length_inOrder]) fun _ _ _ => by rw [List.getElem_ofFn]; rfl

theorem length_tuple [Fintype I] {X : I → Type} [∀ i, Written (X i)] : length (∀ i, X i) = ∑ i, length (X i) :=
  (inOrder_perm.map _).sum_eq.trans (sum_map_toList ..)

theorem length_table : length (I → X) = Nat.card I * length X := by
  have := Fintype.ofFinite I
  simp [length_tuple, Nat.card_eq_fintype_card]

theorem write_tuple {X : I → Type} [∀ i, Written (X i)] (x : ∀ i, X i) :
    write x = (inOrder I).flatMap fun i => write (x i) := rfl

theorem bit_table (x : I → X) (i : I) (lt : k < length X) : bit x (rank i * length X + k) = bit (x i) k := by
  obtain ⟨j, rfl⟩ := (enumerate I).surjective i
  rw [rank_enumerate, bit, write_tuple, inOrder_eq_ofFn]
  generalize ⇑(enumerate I) = e
  generalize Nat.card I = N at j e
  induction N with
  | zero => exact j.elim0
  | succ N ih =>
    rw [List.ofFn_succ, List.flatMap_cons, getD_write_append]
    induction j using Fin.cases with
    | zero => simp [lt]
    | succ j =>
      rw [Fin.val_succ, Nat.add_one_mul, ite_eq_right (by omega), ← ih j fun j => e j.succ]
      congr 1
      omega

end

/-! ## Writings that lose nothing, and writings that waste nothing -/

/-- Different elements are written differently. -/
class Faithful (X : Type) [Written X] : Prop where
  injective : Injective (write : X → List F2)

/-- Moreover, every string of the right length is written. -/
class Full (X : Type) [Written X] : Prop extends Faithful X where
  card : Nat.card X = 2 ^ length X

theorem ext_bit [Faithful X] {x y : X} (eq : ∀ k : Fin (length X), bit x k = bit y k) : x = y :=
  Faithful.injective (by simp only [write_eq_ofFn, eq])

theorem number_injective [Faithful X] : Injective (number : X → ℕ) :=
  fun _ _ eq => ext_bit fun _ => by rw [bit_eq_digit, bit_eq_digit, eq]

/-- The elements correspond to the strings of bits. -/
def Full.bits (X : Type) [Written X] [Finite X] [Full X] : X ≃ Str (length X) :=
  .ofBijective (fun x k => bit x k) <| (Nat.bijective_iff_injective_and_card _).2
    ⟨fun _ _ eq => ext_bit (congrFun eq), by rw [Full.card]; simp⟩

theorem Full.via {Z : Type} [Full X] {φ : Z → X} (bijective : Bijective φ) : @Full Z (.via φ) :=
  letI := Written.via φ
  { injective := (Faithful.injective (X := X)).comp bijective.1
    card := (Nat.card_congr (.ofBijective φ bijective)).trans (Full.card (X := X)) }

instance : Faithful (Fin N) := ⟨fun i j eq => Fin.ext (by simp only [← number_fin, number, words, eq])⟩

instance [Faithful X] [Faithful Y] : Faithful (X × Y) := ⟨fun _ _ eq =>
  have parts := List.append_inj eq (by simp)
  Prod.ext (Faithful.injective parts.1) (Faithful.injective parts.2)⟩

instance [Finite I] {X : I → Type} [∀ i, Written (X i)] [∀ i, Faithful (X i)] : Faithful (∀ i, X i) := ⟨fun x y eq => by
  suffices ∀ i ∈ inOrder I, x i = y i from funext fun i => this i (mem_inOrder i)
  rw [write_tuple, write_tuple] at eq
  generalize inOrder I = l at eq
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.flatMap_cons, List.flatMap_cons] at eq
    have parts := List.append_inj eq (by simp)
    exact List.forall_mem_cons.2 ⟨Faithful.injective parts.1, ih parts.2⟩⟩

instance : Full F2 where
  injective _ _ eq := List.head_eq_of_cons_eq eq
  card := Nat.card_zmod 2

instance [Full X] [Full Y] : Full (X × Y) where
  card := by rw [Nat.card_prod, Full.card, Full.card, length_pair, pow_add]

instance [Finite I] {X : I → Type} [∀ i, Written (X i)] [∀ i, Full (X i)] : Full (∀ i, X i) where
  card := by
    have := Fintype.ofFinite I
    simp only [Nat.card_pi, Full.card, prod_pow_eq_pow_sum, length_tuple]

instance [Finite I] [Finite J] [Full X] : Full (Matrix I J X) := .via (X := I → J → X) bijective_id

/-! ## Ranks -/

section
variable [Finite I] [Finite J]

theorem strictMono_number [Faithful I] : StrictMono fun k => number (enumerate I k) := by
  have : Std.Total fun i j : I => number i ≤ number j := ⟨fun _ _ => le_total ..⟩
  have : IsTrans I fun i j => number i ≤ number j := ⟨fun _ _ _ => le_trans⟩
  have sorted : (inOrder I).Pairwise (number · ≤ number ·) := List.pairwise_insertionSort ..
  rw [inOrder_eq_ofFn, List.pairwise_ofFn] at sorted
  exact fun _ _ lt => (sorted lt).lt_of_ne ((number_injective.comp (Equiv.injective _)).ne lt.ne)

theorem rank_lt_rank [Faithful I] {i j : I} : rank i < rank j ↔ number i < number j := by
  simpa [rank] using (strictMono_number.lt_iff_lt (a := (enumerate I).symm i) (b := (enumerate I).symm j)).symm

/-- There is only one increasing way to number the elements from 0. -/
theorem rank_eq [Faithful I] (r : I → ℕ) (lt : ∀ i, r i < Nat.card I) (mono : ∀ i j, number i < number j → r i < r j) (i : I) :
    rank i = r i := by
  obtain ⟨k, rfl⟩ := (enumerate I).surjective i
  have up : StrictMono fun k => (⟨r (enumerate I k), lt _⟩ : Fin (Nat.card I)) := fun _ _ h => mono _ _ (strictMono_number h)
  rw [rank_enumerate]
  exact congrArg Fin.val (up.apply_eq (x := k)).symm

@[simp] theorem rank_fin (i : Fin N) : rank i = i.val := rank_eq Fin.val (by simp) (by simp) i

theorem rank_full [Full I] (i : I) : rank i = number i :=
  rank_eq number (fun i => (number_lt i).trans_eq Full.card.symm) (fun _ _ => id) i

theorem rank_pair [Faithful I] [Faithful J] (p : I × J) : rank p = rank p.1 + Nat.card I * rank p.2 := by
  have lex {x y x' y' B : ℕ} (hx : x < B) (lt : y < y') : x + B * y < x' + B * y' := by
    have := Nat.mul_le_mul_left B lt
    rw [Nat.mul_succ] at this
    omega
  refine rank_eq (fun p : I × J => rank p.1 + Nat.card I * rank p.2) (fun p => ?_) (fun ⟨i, j⟩ ⟨i', j'⟩ lt => ?_) p
  · simpa [Nat.card_prod] using lex (x' := 0) (rank_lt p.1) (rank_lt p.2)
  rw [number_pair, number_pair] at lt
  rcases lt_trichotomy (number j) (number j') with less | same | more
  · exact lex (rank_lt i) (rank_lt_rank.2 less)
  · obtain rfl := number_injective same
    exact Nat.add_lt_add_right (rank_lt_rank.2 (Nat.lt_of_add_lt_add_right lt)) _
  · exact absurd (lex (number_lt i') more) lt.not_gt

end

theorem inOrder_fin : inOrder (Fin N) = List.finRange N := by
  rw [inOrder_eq_ofFn]
  exact List.ext_getElem (by simp) fun k _ _ => Fin.ext (by rw [List.getElem_ofFn, ← rank_fin, rank_enumerate]; simp)

@[simp] theorem length_array : length (Fin N → X) = N * length X := by simp [length_table]
@[simp] theorem length_bit : length F2 = 1 := rfl

theorem write_array (x : Fin N → X) : write x = (List.ofFn fun i => write (x i)).flatten := by
  rw [write_tuple, inOrder_fin, List.flatMap_def, List.ofFn_eq_map]

theorem write_str (x : Str N) : write x = List.ofFn x := by
  rw [write_tuple, inOrder_fin, List.ofFn_eq_map, List.map_eq_flatMap]
  rfl

/-! ## Addition -/

/-- Addition is the exclusive or of the written bits. -/
class Linear (X : Type) [Written X] [AddCommMonoid X] : Prop where
  bit_add : ∀ (x y : X) k, bit (x + y) k = bit x k + bit y k

export Linear (bit_add)

theorem bit_zero [AddCommMonoid X] [Linear X] (k : ℕ) : bit (0 : X) k = 0 := by simpa using bit_add (0 : X) 0 k

theorem bit_sum {ι : Type} [AddCommMonoid X] [Linear X] (s : Finset ι) (x : ι → X) (k : ℕ) :
    bit (∑ i ∈ s, x i) k = ∑ i ∈ s, bit (x i) k :=
  map_sum (⟨⟨(bit · k), bit_zero k⟩, fun _ _ => bit_add ..⟩ : X →+ F2) x s

instance : Linear F2 := ⟨fun _ _ k => by cases k <;> simp [bit, write]⟩

instance [AddCommMonoid X] [AddCommMonoid Y] [Linear X] [Linear Y] : Linear (X × Y) := ⟨fun (_, _) (_, _) _ => by
  simp only [Prod.mk_add_mk, bit_pair, bit_add]
  split_ifs <;> rfl⟩

instance [Finite I] {X : I → Type} [∀ i, Written (X i)] [∀ i, AddCommMonoid (X i)] [∀ i, Linear (X i)] : Linear (∀ i, X i) :=
  ⟨fun x y k => by
    simp only [bit, write_tuple]
    induction inOrder I generalizing k with
    | nil => simp
    | cons i l ih =>
      simp only [List.flatMap_cons, getD_write_append]
      split_ifs
      exacts [bit_add .., ih _]⟩

end TriangleKeys
