import TriangleKeys.Cost.Tactic

/-!
# Local maps: sums, quantifiers and strings

A sum or a quantifier over `Õ(n ^ c)` indices uses up `c` of the exponent that the formula is allowed.
-/

noncomputable section
namespace TriangleKeys
open Finset

variable {X Y I : ℕ → Type} [∀ n, Written (X n)] [∀ n, Written (Y n)] [∀ n, Written (I n)] {a b c d : ℝ} {M N : ℕ → ℕ}
  {f g : ∀ n, X n → Y n} {u : ∀ n, X n → ℕ}

@[locality] protected theorem Local.bit (hf : Local b f) (hu : LocalNat b u) : Local b fun n x => bit (f n x) (u n x) :=
  (natCast (.bit hf hu)).congr fun _ _ => (ZMod.natCast_zmod_val _).symm

/-! ## Sums and quantifiers over indices -/

section
variable [∀ n, Fintype (I n)] [hX : Sized X a] [hI : Index I c] {p : ∀ n, X n → I n → Prop}
include hX

@[locality] theorem LocalNat.sum {v : ∀ n, X n → I n → ℕ} (le : c ≤ b)
    (h : LocalNat (b - c) fun n (z : X n × I n) => v n z.1 z.2) : LocalNat b fun n x => ∑ i, v n x i :=
  (sum_fin (v := fun n x k => v n x (enumerate (I n) k)) hI.card le (by locality)).congr fun _ _ => (Equiv.sum_comp ..).symm

@[locality] theorem Local.sum [∀ n, AddCommMonoid (Y n)] [∀ n, Linear (Y n)] [Sized Y d] {t : ∀ n, X n → I n → Y n} (le : c ≤ b)
    (h : Local (b - c) fun n (z : X n × I n) => t n z.1 z.2) : Local b fun n x => ∑ i, t n x i :=
  of_bits <| .congr (u := fun n z => ((∑ i, (bit (t n z.1 i) z.2).val : ℕ) : F2).val) (by locality) fun _ _ => by
    simp only [bit_sum, Nat.cast_sum, ZMod.natCast_zmod_val]

@[locality] theorem LocalNat.card {_ : ∀ n x, DecidablePred (p n x)} (le : c ≤ b)
    (h : Local (b - c) fun n (z : X n × I n) => p n z.1 z.2) : LocalNat b fun n x => #{i | p n x i} := by
  simp only [card_filter]
  locality

@[locality] protected theorem Local.exists (le : c ≤ b) (h : Local (b - c) fun n (z : X n × I n) => p n z.1 z.2) :
    Local b fun n x => ∃ i, p n x i := by
  classical
  exact of_pos (u := fun n x => #{i | p n x i}) (.card le h) (by simp [Finset.Nonempty])

@[locality] protected theorem Local.forall (le : c ≤ b) (h : Local (b - c) fun n (z : X n × I n) => p n z.1 z.2) :
    Local b fun n x => ∀ i, p n x i :=
  (Local.exists (p := fun n x i => ¬p n x i) le h.not).not.of_iff (by simp)

end

namespace Local

/-! ## Sums and quantifiers over a fixed finite type -/

@[locality] theorem sum_fixed {ι : Type} {s : Finset ι} [∀ n, AddCommMonoid (Y n)] [∀ n, Linear (Y n)] {t : ∀ n, X n → ι → Y n}
    (h : ∀ i, Local b fun n x => t n x i) : Local b fun n x => ∑ i ∈ s, t n x i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact zero
  | insert i s new ih => exact ((h i).add ih).congr fun _ _ => sum_insert new

@[locality] theorem forall_fixed {ι : Type} [Finite ι] {p : ∀ n, X n → ι → Prop} (h : ∀ i, Local b fun n x => p n x i) :
    Local b fun n x => ∀ i, p n x i := by
  classical
  have := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, Local b fun n x => ∀ i ∈ s, p n x i by simpa using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact (const True).of_iff (by simp)
  | insert i s _ ih => exact ((h i).and ih).of_iff (by simp)

/-! ## Equality and order -/

@[locality] protected theorem eq [Sized X a] [Sized Y d] [∀ n, Faithful (Y n)] (le : d ≤ b) (hf : Local (b - d) f)
    (hg : Local (b - d) g) : Local b fun n x => f n x = g n x :=
  of_iff (p := fun n x => ∀ k : Fin (length (Y n)), (bit (f n x) k).val = (bit (g n x) k).val) (by locality)
    fun _ _ => ⟨fun eq _ => by rw [eq], fun eq => ext_bit fun k => ZMod.val_injective 2 (eq k)⟩

@[locality] theorem eq_index [∀ n, Finite (I n)] [Index I c] {i j : ∀ n, X n → I n} (hi : Local b i) (hj : Local b j) :
    Local b fun n x => i n x = j n x :=
  (eq_nat (.rank hi) (.rank hj)).of_iff fun _ _ => rank_injective.eq_iff.symm

@[locality] theorem eq_bit {f g : ∀ n, X n → F2} (hf : Local b f) (hg : Local b g) : Local b fun n x => f n x = g n x :=
  (eq_nat (.bitVal hf) (.bitVal hg)).of_iff fun _ _ => (ZMod.val_injective 2).eq_iff.symm

@[locality] theorem lt_fin [Param N a] {i j : ∀ n, X n → Fin (N n)} (hi : Local b i) (hj : Local b j) :
    Local b fun n x => i n x < j n x :=
  lt (.finVal hi) (.finVal hj)

/-! ## Strings -/

/-- Reading an object from its bits. -/
@[locality] theorem ofBits [∀ n, Finite (Y n)] [∀ n, Full (Y n)] {f : ∀ n, X n → Str (length (Y n))} (h : Local b f) :
    Local b fun n x => (Full.bits (Y n)).symm (f n x) :=
  h.of_write fun n x => by
    rw [write_str, write_eq_ofFn]
    exact congrArg List.ofFn ((Full.bits (Y n)).apply_symm_apply (f n x))

@[locality] theorem append [Param M a] {f : ∀ n, X n → Str (M n)} {g : ∀ n, X n → Str (N n)} (hf : Local b f) (hg : Local b g) :
    Local b fun n x => Fin.append (f n x) (g n x) :=
  (hf.pair hg).of_write fun _ _ => by simp only [write_pair, write_str, List.ofFn_fin_append]

@[locality] protected theorem dotProduct [Sized X a] [Param N c] {f g : ∀ n, X n → Str (N n)} (le : c ≤ b)
    (hf : Local (b - c) f) (hg : Local (b - c) g) : Local b fun n x => f n x ⬝ᵥ g n x := by
  unfold dotProduct
  locality

end Local

/-! ## Padding -/

/-- The entries of a table in their order, followed by zeros. -/
def padded {I Y : Type} [Finite I] [Written I] [Zero Y] (t : I → Y) (k : ℕ) : Y :=
  if h : k < Nat.card I then t (enumerate I ⟨k, h⟩) else 0

@[simp] theorem padded_rank {I Y : Type} [Finite I] [Written I] [Zero Y] (t : I → Y) (i : I) : padded t (rank i) = t i :=
  (dite_eq_left (rank_lt i)).trans (congrArg t (Equiv.apply_symm_apply ..))

@[locality] protected theorem Local.padded [∀ n, Finite (I n)] [∀ n, AddCommMonoid (Y n)] [∀ n, Linear (Y n)] [hY : Sized Y d]
    {t : ∀ n, X n → I n → Y n} (ht : Local b t) (hu : LocalNat b u) : Local b fun n x => padded (t n x) (u n x) := by
  refine of_known (ht.known.call (.op .add (.op .mul hu.known (.param hY.param)) .arg)) fun n x k lt => ?_
  rw [TriangleKeys.padded]
  split_ifs with inside
  · rw [← bit_table _ _ lt, rank_enumerate]
  · rw [bit_zero, bit_of_le]
    exact length_table.trans_le ((Nat.mul_le_mul_right _ (not_lt.1 inside)).trans (Nat.le_add_right ..))

end TriangleKeys
