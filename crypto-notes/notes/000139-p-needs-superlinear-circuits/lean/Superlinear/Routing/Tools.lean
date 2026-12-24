import Superlinear.Oracles.Computes
import Superlinear.Routing.Letters
import Superlinear.Routing.Ranks

/-! # The two tools: permuting and multiprefix sums (Section 17.2)

The recursion builds two tools for longer and longer arrays, and each helps to build the other. A claim about a tool
names
* the oracle `O` that its program may call, and the number `N` of copies that must run side by side;
* the address length `b`, so that an array has `2 ^ b` words;
* the cost `κ` for each bit of the array;
* the least word length `w`. Shorter words cost as much as words of `w` bits.

The paper has two multiprefix operations, the count and ordered send-receive. We have one, the multiprefix *sum*, which
does the work of both (`Multiprefix.number`, `Multiprefix.deliver`). As in the paper, a *pass* is one use of it in each
cell. -/

noncomputable section
namespace Superlinear.Recursion
open Complexity Finset
set_option synthInstance.maxSize 4096
variable {O : Oracle} {ι ι' K ω : Type} [Fintype ι] [Fintype ι'] [DecidableEq K] {N b κ κ' w w' v : ℕ}

/-! ## Permuting -/

/-- Arrays of `2 ^ b` words of `v ≥ w` bits can be permuted at a cost of `κ` for each bit. The input is an array of
labels and an array of words. Labels that are not a permutation are rejected. -/
def Permutes (O : Oracle) (N b κ w : ℕ) : Prop :=
  ∀ (A ω : Type) [Strings A] [Finite A] [Strings ω] (v : ℕ), len A = b → w ≤ v → len ω ≤ v →
    Runs O N (fun (x : (A → A) × (A → ω)) Y => moves x.1 x.2 Y) (κ * 2 ^ b * v)

theorem Permutes.mono (h : Permutes O N b κ w) (cost : κ ≤ κ') (words : w ≤ w') : Permutes O N b κ' w' :=
  fun A ω _ _ _ v length wide fits => (h A ω v length (words.trans wide) fits).le (by gcongr)

/-- It is enough to permute with one type of addresses, since wires turn it into any other. -/
theorem Permutes.of_addresses (A₀ : Type) [Strings A₀] [Finite A₀] (length : len A₀ = b)
    (h : ∀ (ω : Type) [Strings ω] (v : ℕ), w ≤ v → len ω ≤ v →
      Runs O N (fun (x : (A₀ → A₀) × (A₀ → ω)) Y => moves x.1 x.2 Y) (κ * 2 ^ b * v)) : Permutes O N b κ w := by
  intro A ω _ _ _ v length' wide fits
  have := Fintype.ofFinite A₀
  let rename : A₀ ≃ A := recodeEquiv (length.trans length'.symm)
  have input : HasCirc (fun x : (A → A) × (A → ω) =>
    (fun i : A₀ => recode A₀ (x.1 (recode A i)), fun i : A₀ => x.2 (recode A i))) 0 := by gates
  have output : HasCirc (fun (Y : A → ω) (i : A₀) => Y (recode A i)) 0 := by gates
  exact ((h ω v wide fits).substitute input output rename.surjective.injective_comp_right).finish
    (fun x Y => moves_conj rename (fun i => (rename.apply_symm_apply _).symm) _ _) le_rfl

/-- If the labels are a permutation, the program computes the permuted array. -/
theorem Permutes.move [Strings ω] (h : Permutes O N b κ w) (wide : w ≤ v) (fits : len ω ≤ v) :
    ComputesOn O N (fun x : (Word b → Word b) × (Word b → ω) => Function.Bijective x.1)
      (fun x p => x.2 (origin x.1 p)) (κ * 2 ^ b * v) :=
  ⟨_, h (Word b) ω v (len_word b) wide fits, fun x hx Y => (moves_eq _ _ _).trans (by rw [ind_pos hx, one_mul])⟩

/-! ## Multiprefix sums -/

/-- Each item has a key and a word. It receives the sum, modulo `2 ^ v`, of the words of the items with the same key
that come before it in the order `pos`. -/
def prefixSums (pos : ι → ℕ) (x : ι → K × Word v) (i : ι) : Word v :=
  bin v (∑ j, if pos j < pos i ∧ (x j).1 = (x i).1 then num (x j).2 else 0)

/-- The prefix sums of `2 ^ b` items, with keys of `2 * b` bits and words of `v ≥ w` bits, cost `κ` for each bit. -/
structure Multiprefix (O : Oracle) (N b κ w : ℕ) : Prop where
  pos : 0 < κ
  wide : 2 * b < w
  computes : ∀ v ≥ w, Computes O N (prefixSums (ι := Word b) (K := Word (2 * b)) (v := v) num) (κ * 2 ^ b * v)

namespace Multiprefix
variable (M : Multiprefix O N b κ w)
include M

/-- Why the gates between two passes over `n` items change only the constants: a pass costs at least one gate for each
bit of the words, and a word has at least one bit. -/
theorem units (wide : w ≤ v) (n : ℕ) : n * v ≤ κ * (n * v) ∧ n ≤ n * v :=
  ⟨Nat.le_mul_of_pos_left _ M.pos, Nat.le_mul_of_pos_right n (Nat.zero_lt_of_lt (M.wide.trans_le wide))⟩

theorem mono (cost : κ ≤ κ') (words : w ≤ w') : Multiprefix O N b κ' w' :=
  ⟨M.pos.trans_le cost, M.wide.trans_le words, fun v wide => (M.computes v (words.trans wide)).le (by gcongr)⟩

variable [Strings K]

/-- The tool also serves for fewer items and shorter keys. -/
theorem padded {pos : ι → ℕ} (distinct : Function.Injective pos) (below : ∀ i, pos i < 2 ^ b) (keys : len K ≤ 2 * b)
    (wide : w ≤ v) : Computes O N (prefixSums (K := K) (v := v) pos) (6 * (κ * 2 ^ b * v)) := by
  -- The item `i` goes to the address `pos i`, and the other addresses get the word 0.
  have addresses : Function.Injective fun i => bin b (pos i) :=
    fun i j same => distinct (bin_injOn (below i) (below j) same)
  have longKeys : HasCirc (fun (x : ι → K × Word v) i => (recode (Word (2 * b)) (x i).1, (x i).2)) 0 := by gates
  have fullArray := (IsProj.extend (fun i => bin b (pos i)) IsProj.id
    (IsProj.const fun _ => (bin (2 * b) 0, bin v 0))).comp_circ longKeys
  have program := ((M.computes v wide).on (fun _ => True) _ (circuit := fullArray)).map
    fun (_, sums) i => sums (bin b (pos i))
  refine program.finish (fun x _ => funext fun i => congrArg (bin v) ?value) ?cost
  case value =>
    refine Fintype.sum_of_injective _ addresses _ _ (fun p outside => ?_) fun j => ?_
    · rw [Function.extend_apply' _ _ p outside]
      simp
    · have sameKeys : Function.Injective (recode (Word (2 * b)) : K → _) := recode_injective (by simpa using keys)
      simp only [addresses.extend_apply _ _ j, addresses.extend_apply _ _ i, num_bin (below _), sameKeys.eq_iff]
  case cost =>
    have few : Fintype.card ι ≤ 2 ^ b := by simpa using Fintype.card_le_of_injective _ addresses
    lengths
    linarith [M.units wide (2 ^ b), Nat.mul_le_mul_right v few, Nat.two_pow_pos b]

/-- **The multiprefix count** is the multiprefix sum of ones. -/
theorem number {pos : ι → ℕ} (distinct : Function.Injective pos) (below : ∀ i, pos i < 2 ^ b) (keys : len K ≤ 2 * b)
    (wide : w ≤ v) : Computes O N (fun (key : ι → K) i => bin v (numberOf pos key i)) (6 * (κ * 2 ^ b * v)) := by
  have one : num (bin v 1) = 1 := num_bin (Nat.one_lt_two_pow (by have := M.wide; omega))
  have program := (M.padded distinct below keys wide).on (fun _ => True) fun (key : ι → K) i => (key i, bin v 1)
  refine program.finish (fun key _ => funext fun i => congrArg (bin v) ?_) le_rfl
  simp only [numberOf, rankIn, filter_filter, card_filter, one, and_comm]

/-- **Send-receive.** The senders `ι` hold letters. Each of the receivers `ι'` names a destination and obtains its
inbox. -/
theorem deliver (room : Fintype.card ι + Fintype.card ι' ≤ 2 ^ b := by lengths; omega)
    (keys : len K ≤ 2 * b := by lengths; omega) (wide : w ≤ v) :
    Computes O N (fun (x : (ι → Letter K v) × (ι' → K)) j => bin v (inbox x.1 (x.2 j))) (11 * (κ * 2 ^ b * v)) := by
  -- The senders come first. Dummies and receivers have the word 0.
  let pos : ι ⊕ ι' → ℕ := Sum.elim placeOf fun j => Fintype.card ι + placeOf j
  have first (i : ι) (j : ι') : pos (.inl i) < pos (.inr j) := Nat.lt_add_right _ (placeOf_lt i)
  have distinct : Function.Injective pos :=
    placeOf_injective.sumElim (fun _ _ same => placeOf_injective (Nat.add_left_cancel same)) fun i j => (first i j).ne
  have below : ∀ i, pos i < 2 ^ b
    | .inl i => (placeOf_lt i).trans_le (by omega)
    | .inr j => (Nat.add_lt_add_left (placeOf_lt j) _).trans_le room
  have sums := (M.padded distinct below keys wide).on (fun _ => True)
    fun ((letters, wanted) : (ι → Letter K v) × (ι' → K)) =>
      Sum.elim (fun i => ((letters i).2.1, if (letters i).1 then (letters i).2.2 else bin v 0))
        fun j => (wanted j, bin v 0)
  refine (sums.map fun (_, sums) j => sums (.inr j)).finish (fun x _ => funext fun j => congrArg (bin v) ?value) ?cost
  case value =>
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, first, true_and, num_bin_zero, ite_self,
      sum_const_zero, add_zero]
    exact sum_congr rfl fun i _ => by split_ifs <;> simp_all
  case cost =>
    lengths
    linarith [M.units wide (2 ^ b), Nat.mul_le_mul_right v room, Nat.two_pow_pos b]

end Multiprefix

end Superlinear.Recursion
