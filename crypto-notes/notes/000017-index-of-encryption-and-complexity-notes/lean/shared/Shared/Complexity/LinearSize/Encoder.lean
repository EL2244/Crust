import Shared.Complexity.LinearSize.XorProgram
import Shared.Algebra.Hamming

/-!
# Spielman's encoder

Suppose that `n / 2` sparse parities of `n` bits have at least the weight of the string, whenever the string is light. To encode a
string, append these parities, encode them recursively, and append the parities of the result. The codeword has `4n` bits. If
the string is light, its parities are not all zero, so their codeword has half of the weight that we want. If that codeword is
still light, its own parities supply the other half.

The encoder works in place, on a tape that is blank after the string. The codewords of all levels have the same center `c`.
-/

noncomputable section
namespace Complexity.Spielman
open Finset XorProgram

/-- Each row lists the places that are added up. -/
def parities {ι κ : Type} (rows : κ → List ι) (x : ι → F2) : κ → F2 := fun r => ((rows r).map x).sum

/-- The parities of a string of weight at most `t` have at least its weight. -/
def KeepsWeight {m n : ℕ} (rows : Fin m → List (Fin n)) (t : ℕ) : Prop :=
  ∀ x, hammingNorm x ≤ t → hammingNorm x ≤ hammingNorm (parities rows x)

/-! ## The tape -/

/-- The number of ones among the `n` bits from place `o` on. -/
def weight (x : ℕ → F2) (o n : ℕ) : ℕ := hammingNorm fun j : Fin n => x (o + j)

theorem weight_add (x : ℕ → F2) (o m n : ℕ) : weight x o (m + n) = weight x o m + weight x (o + m) n := by
  simp only [weight, hammingNorm_eq_sum, Fin.sum_univ_add, Fin.val_castAdd, Fin.val_natAdd, add_assoc]

def BlankFrom (x : ℕ → F2) (p : ℕ) : Prop := ∀ j, p ≤ j → x j = 0

def SameBelow (x y : ℕ → F2) (p : ℕ) : Prop := ∀ j < p, y j = x j

variable {x y z : ℕ → F2} {o m n p q : ℕ}

theorem BlankFrom.mono (h : BlankFrom x p) (le : p ≤ q) : BlankFrom x q := fun j hj => h j (le.trans hj)

theorem SameBelow.trans (h : SameBelow x y p) (h' : SameBelow y z q) (le : p ≤ q) : SameBelow x z p :=
  fun j hj => (h' j (hj.trans_le le)).trans (h j hj)

theorem SameBelow.weight_eq (h : SameBelow x y p) (le : o + n ≤ p) : weight y o n = weight x o n :=
  congrArg hammingNorm (funext fun j => h _ (by omega))

/-! ## Appending parities -/

/-- Writes the parities of the `n` bits from place `o` on directly after these bits. -/
def appendParities (rows : Fin m → List (Fin n)) (o : ℕ) : XorProgram ℕ :=
  (List.finRange m).flatMap fun r => (rows r).map fun j => (o + j.val, o + n + r.val)

variable {rows : Fin m → List (Fin n)}

theorem mem_appendParities {op : ℕ × ℕ} (mem : op ∈ appendParities rows o) :
    op.1 < o + n ∧ o + n ≤ op.2 ∧ op.2 < o + n + m := by
  obtain ⟨r, -, mem⟩ := List.mem_flatMap.1 mem
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 mem
  dsimp only
  omega

theorem length_appendParities {d : ℕ} (sparse : ∀ r, (rows r).length ≤ d) (o : ℕ) :
    (appendParities rows o).length ≤ m * d := by
  rw [appendParities, List.length_flatMap, ← Fin.sum_univ_def]
  exact (sum_le_sum (g := fun _ => d) fun r _ => by simpa using sparse r).trans_eq (by simp)

theorem run_appendParities_apply (x : ℕ → F2) (j : ℕ) :
    run (appendParities rows o) x j =
      x j + ∑ r : Fin m, if o + n + r.val = j then parities rows (fun i => x (o + i.val)) r else 0 := by
  rw [run_of_separated (· < o + n) fun op mem => by have := mem_appendParities mem; omega, Fin.sum_univ_def, appendParities]
  congr 1
  induction List.finRange m with
  | nil => rfl
  | cons r rest ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]
    by_cases here : o + n + r.val = j <;> simp [here, parities, Function.comp_def]

theorem run_appendParities {t : ℕ} (keeps : KeepsWeight rows t) (o : ℕ) (blank : BlankFrom x (o + n)) :
    ∃ y, run (appendParities rows o) x = y ∧ SameBelow x y (o + n) ∧ BlankFrom y (o + n + m) ∧
      (weight x o n ≤ t → weight x o n ≤ weight y (o + n) m) := by
  refine ⟨_, rfl, fun j below => ?_, fun j beyond => ?_, fun light => (keeps _ light).trans_eq ?_⟩
  · rw [run_appendParities_apply, sum_eq_zero fun r _ => ite_eq_right (by omega), add_zero]
  · rw [run_appendParities_apply, sum_eq_zero fun r _ => ite_eq_right (by omega), add_zero, blank j (by omega)]
  · refine congrArg hammingNorm (funext fun r => ?_)
    rw [run_appendParities_apply, blank _ (Nat.le_add_right _ _), zero_add]
    simp [Fin.val_inj]

/-! ## The recursion

At the scale `v` there are `b v` parities of `2 b v` bits, and a string is light if its weight is at most `2 v`. -/

/-- The scales `2ⁱ⁻¹, …, 2, 1`. -/
def scales (i : ℕ) : List ℕ := (List.ofFn fun j : Fin i => 2 ^ j.val).reverse

theorem scales_succ (i : ℕ) : scales (i + 1) = 2 ^ i :: scales i := by
  rw [scales, List.ofFn_succ_last, List.reverse_append]
  rfl

variable {b : ℕ} (checks : ∀ v, Fin (b * v) → List (Fin (2 * (b * v)))) (c : ℕ)

/-- The encoder for strings of `b 2ⁱ` bits: down through the scales, and up again. -/
def encoder (i : ℕ) : XorProgram ℕ :=
  ((scales i).flatMap fun v => appendParities (checks v) (c - 4 * (b * v))) ++
    (scales i).reverse.flatMap fun v => appendParities (checks (2 * v)) (c - 2 * (b * v))

theorem encoder_zero : encoder checks c 0 = [] := by simp [encoder, scales]

theorem encoder_succ (i : ℕ) : encoder checks c (i + 1) =
    appendParities (checks (2 ^ i)) (c - 4 * (b * 2 ^ i)) ++ encoder checks c i ++
      appendParities (checks (2 * 2 ^ i)) (c - 2 * (b * 2 ^ i)) := by
  simp [encoder, scales_succ]

theorem length_encoder {d : ℕ} (sparse : ∀ v r, (checks v r).length ≤ d) :
    ∀ i, (encoder checks c i).length ≤ 3 * d * (b * 2 ^ i)
  | 0 => by simp [encoder_zero]
  | i + 1 => by
    rw [encoder_succ, List.length_append, List.length_append]
    refine (Nat.add_le_add (Nat.add_le_add (length_appendParities (sparse _) _) (length_encoder sparse i))
      (length_appendParities (sparse _) _)).trans_eq (by ring)

/-- The encoder stays within the codeword. -/
theorem mem_encoder {op : ℕ × ℕ} : ∀ i, 2 * (b * 2 ^ i) ≤ c → op ∈ encoder checks c i → op.1 < 2 * c ∧ op.2 < 2 * c
  | 0, _, mem => by simp [encoder_zero] at mem
  | i + 1, fits, mem => by
    have double : b * (2 * 2 ^ i) = 2 * (b * 2 ^ i) := by ring
    rw [pow_succ'] at fits
    rw [encoder_succ, List.mem_append, List.mem_append] at mem
    obtain (down | inner) | up := mem
    · have := mem_appendParities down
      omega
    · exact mem_encoder i (by omega) inner
    · have := mem_appendParities up
      omega

/-- **The codeword of a nonzero string of `n = b 2ⁱ` bits has `4n` bits, and weight at least `2ⁱ`.** -/
theorem run_encoder (keeps : ∀ v, KeepsWeight (checks v) (2 * v)) (i : ℕ) (size : n = b * 2 ^ i) (center : o + 2 * n = c)
    (blank : BlankFrom x (o + n)) :
    ∃ y, run (encoder checks c i) x = y ∧ SameBelow x y (o + n) ∧ BlankFrom y (o + 4 * n) ∧
      (0 < weight x o n → 2 ^ i ≤ weight y o (4 * n)) := by
  induction i generalizing x o n with
  | zero =>
    refine ⟨x, by rw [encoder_zero, run_nil], fun _ _ => rfl, blank.mono (by omega), fun nonzero => ?_⟩
    rw [show 4 * n = n + 3 * n by omega, weight_add]
    omega
  | succ i ih =>
    have double : b * (2 * 2 ^ i) = n := by rw [size, pow_succ']
    have half : 2 * (b * 2 ^ i) = n := by rw [size]; ring
    rw [encoder_succ, run_append, run_append, show c - 4 * (b * 2 ^ i) = o by omega, show c - 2 * (b * 2 ^ i) = o + n by omega]
    obtain ⟨y₁, run₁, same₁, blank₁, first⟩ := run_appendParities (keeps (2 ^ i)) o (blank.mono (by omega))
    obtain ⟨y₂, run₂, same₂, blank₂, inner⟩ := ih (o := o + n) rfl (by omega) (blank₁.mono (by omega))
    obtain ⟨y₃, run₃, same₃, blank₃, last⟩ := run_appendParities (keeps (2 * 2 ^ i)) (o + n) (blank₂.mono (by omega))
    rw [half] at same₁ first
    rw [double] at same₃ blank₃ last
    rw [show 4 * (b * 2 ^ i) = 2 * n by omega] at inner
    have same : SameBelow x y₃ (o + n) := (same₁.trans same₂ (by omega)).trans same₃ (by omega)
    refine ⟨y₃, by rw [run₁, run₂, run₃], same, blank₃.mono (by omega), fun nonzero => ?_⟩
    rw [show 4 * n = n + (2 * n + n) by omega, weight_add, weight_add, same.weight_eq le_rfl, same₃.weight_eq le_rfl, pow_succ']
    omega

end Complexity.Spielman
