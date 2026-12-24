import MerklePuzzles.Graphs.Cuts.Scaling
import MerklePuzzles.Models.Reading

/-!
# Reading an instance with long weights

A weight `z` is written as the bits of `z + 2 ^ e`. Taken as they stand, these bits are an instance with nonnegative
terms, in which the weight of every assignment is larger by the same amount.
-/

noncomputable section
namespace MerklePuzzles.Cuts
open Finset

section
variable {e m : ℕ}

/-- The bits with which a weight is written. -/
def numeral (z : Spelled (Bounded (2 ^ e))) : Numeral (e + 2) 1 :=
  fun l => ⟨(bitAt (wires z.val) l).toNat, Bool.toNat_lt _⟩

/-- The number `K * 2 ^ e`. -/
def offset (e K : ℕ) : Numeral (e + 2) K := fun l => ⟨if l.val = e then K else 0, by split_ifs <;> omega⟩

/-- Addition without carrying. -/
def addDigits {h K K' : ℕ} (d : Numeral h K) (d' : Numeral h K') : Numeral h (K + K') :=
  fun l => ⟨(d l).val + (d' l).val, by omega⟩

theorem length_long (e : ℕ) : Written.length (Bounded (2 ^ e)) = e + 2 :=
  (log_two_mul_eq_size _).symm.trans (by rw [← pow_succ', ← pow_succ', Nat.log_pow one_lt_two])

theorem value_numeral (z : Spelled (Bounded (2 ^ e))) : (value (numeral z) : ℤ) = z.val + (2 ^ e : ℕ) := by
  have bits (l : Fin (e + 2)) : (numeral z l).val = (z.val.val + (2 ^ e : ℕ)).toNat / 2 ^ l.val % 2 := by
    rw [← Nat.toNat_testBit]
    exact congrArg Bool.toNat ((bitAt_of_lt _ (l.2.trans_eq (length_long e).symm)).trans (wires_bounded ..))
  have := abs_le.1 z.val.2
  have := Nat.two_pow_pos e
  simp only [value, bits]
  rw [sum_digits, pow_add, Nat.mod_eq_of_lt] <;> omega

theorem value_offset (e K : ℕ) : value (offset e K) = K * 2 ^ e := by
  rw [value, Fintype.sum_eq_single (⟨e, by omega⟩ : Fin (e + 2)) fun l ne => by simp [offset, Fin.val_ne_of_ne ne]]
  simp [offset]

theorem value_addDigits {h K K' : ℕ} (d : Numeral h K) (d' : Numeral h K') :
    value (addDigits d d') = value d + value d' := by
  simp only [value, addDigits, add_mul, sum_add_distrib]

/-- A term that is left out has the weight zero, and so is the offset alone. -/
theorem total_shifted (p : Terms m Prop) [∀ u v a b, Decidable (p u v a b)] (f : Terms m (Spelled (Bounded (2 ^ e))))
    (x : Fin m → Fin 2) :
    (total (values fun u v a b => if p u v a b then numeral (f u v a b) else offset e 1) x : ℤ) =
      (∑ u, ∑ v, if p u v (x u) (x v) then (f u v (x u) (x v)).val.val else 0) + (m * m * 2 ^ e : ℕ) := by
  have term (u v a b) : (value (if p u v a b then numeral (f u v a b) else offset e 1) : ℤ) =
      (if p u v a b then (f u v a b).val.val else 0) + (2 ^ e : ℕ) := by
    split_ifs
    exacts [value_numeral _, by rw [value_offset, one_mul, zero_add]]
  simp only [total, values, Nat.cast_sum, term, sum_add_distrib]
  simp [mul_assoc]

theorem pairSum_le {g : Fin m → Fin m → ℤ} {B : ℕ} (le : ∀ u v, g u v ≤ B) : pairSum g ≤ (m * m * B : ℕ) :=
  (sum_le_sum fun u _ => sum_le_sum fun v _ => show _ ≤ (B : ℤ) by split_ifs; exacts [le u v, B.cast_nonneg]).trans
    (by simp [mul_assoc])

/-- An entry of an array, as it is written in the input. -/
def entry {X : Type} (x : Spelled (Fin m → X)) (i : Fin m) : Spelled X := ⟨x.val i⟩

end

/-! ## Finding the weights in the input -/

variable [Scale] [Model] {X Y : ℕ → Type} [∀ N, Written (X N)] [∀ N, Written (Y N)] {c : ℕ}

/-- An element of `X` is written with `n ^ o(1)` bits. -/
abbrev Brief (X : ℕ → Type) [∀ N, Written (X N)] : Prop := KnownLength (fun N => Written.length (X N)) 0

theorem Brief.prod (hX : Brief X) (hY : Brief Y) : Brief fun N => X N × Y N := by
  have := hX.param
  have := hX.grows
  have := hY.param
  have := hY.grows
  exact KnownLength.infer (m := fun N => Written.length (X N) + Written.length (Y N))

theorem Brief.array (h : Brief X) (m : ℕ → ℕ) [Param m] [Small m] : Brief fun N => Fin (m N) → X N := by
  have := h.param
  have := h.grows
  exact KnownLength.infer (m := fun N => m N * Written.length (X N))

theorem Brief.local_entry (h : Brief X) (m : ℕ → ℕ) [Param m] [Small m] :
    Local fun N (p : Spelled (Fin (m N) → X N) × Fin (m N)) => entry p.1 p.2 := by
  have := h.param
  have := (h.array m).param
  have := Local.spelling (X := fun N => Fin (m N) → X N)
  have bits : Local fun N (p : Spelled (Fin (m N) → X N) × Fin (m N)) (i : Fin (Written.length (X N))) =>
      bitAt (wires p.1.val) (Written.length (X N) * p.2.val + i.val) := by locality
  exact bits.recode fun N p => congrArg word (funext (bitAt_entry p.1.val p.2))

theorem Brief.local_parts (hX : Brief X) (hY : Brief Y) :
    Local fun N (p : Spelled (X N × Y N)) => (Spelled.mk p.val.1, Spelled.mk p.val.2) := by
  have := hX.param
  have := hY.param
  have := (hX.prod hY).param
  have := Local.spelling (X := fun N => X N × Y N)
  have bits : Local fun N (p : Spelled (X N × Y N)) =>
      (fun i : Fin (Written.length (X N)) => bitAt (wires p.val) i.val,
        fun i : Fin (Written.length (Y N)) => bitAt (wires p.val) (Written.length (X N) + i.val)) := by locality
  exact (bits.of_eq (g := fun N p => (wires p.val.1, wires p.val.2)) (by simp [bitAt_prod])).recode fun _ _ => rfl

/-! ## The two kinds of instance -/

/-- An instance is short, and can be read as a 2-CSP whose weights are larger by a fixed amount. -/
structure IsCSP (c : ℕ) (weight : ∀ N, X N → (Fin N → Fin 2) → ℤ) : Prop where
  brief : Brief X
  le : ∀ N f x, weight N f x ≤ (N * N * 2 ^ N ^ c : ℕ)
  terms : ∃ g : ∀ N, Spelled (X N) → Terms N (Numeral (N ^ c + 2) 1), Local g ∧
    ∀ N f x, (total (values (g N f)) x : ℤ) = weight N f.val x + (N * N * 2 ^ N ^ c : ℕ)

variable [Small fun N => N]

theorem brief_long (c : ℕ) : Brief fun N => Long c N := by
  simp only [Brief, length_long]
  exact .infer

theorem local_numeral (c : ℕ) : Local fun N (z : Spelled (Long c N)) => numeral z := by
  have := (brief_long c).param
  have := Local.spelling (X := fun N => Long c N)
  locality

theorem isCSP_cspWeight (c : ℕ) : IsCSP c (cspWeight c) := by
  have long := brief_long c
  have half := long.array fun _ => 2
  have term := half.array fun _ => 2
  have row := term.array fun N => N
  have := local_numeral c
  have := long.local_entry fun _ => 2
  have := half.local_entry fun _ => 2
  have := term.local_entry fun N => N
  have := row.local_entry fun N => N
  exact ⟨row.array fun N => N, fun N f x => pairSum_le fun u v => (abs_le.1 (f u v _ _).2).2,
    fun N f u v a b => if u < v then numeral (entry (entry (entry (entry f u) v) a) b) else offset (N ^ c) 1,
    by locality, fun N f x => total_shifted (fun u v _ _ => u < v) _ x⟩

/-- An edge is a term that counts when its two ends have different values. -/
theorem isCSP_cutWeight (c : ℕ) : IsCSP c (cutWeight c) := by
  have long := brief_long c
  have row := long.array fun N => N
  have := local_numeral c
  have := long.local_entry fun N => N
  have := row.local_entry fun N => N
  exact ⟨row.array fun N => N,
    fun N w x => pairSum_le fun u v => by split_ifs; exacts [(abs_le.1 (w u v).2).2, Nat.cast_nonneg _],
    fun N w u v a b => if u < v ∧ a ≠ b then numeral (entry (entry w u) v) else offset (N ^ c) 1,
    by locality, fun N w x => (total_shifted (fun u v a b => u < v ∧ a ≠ b) _ x).trans
      (by simp only [ite_and, cutWeight, pairSum, entry])⟩

end MerklePuzzles.Cuts
