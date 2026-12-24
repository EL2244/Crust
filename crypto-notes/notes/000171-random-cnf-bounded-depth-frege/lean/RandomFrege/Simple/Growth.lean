import RandomFrege.Stacks.Moves
/-!
# Rates of growth, with uniform constants

The paper's terms "polylog", "simple" and "small" hide constants, which must be the same for all CNFs and all gates. So
here they are properties of *families*: there is a CNF `Φ i` and an object for each `i` in an arbitrary type `ι`, and
one constant serves for all `i`. To be uniform in a gate or a clause as well, make it part of the index. At the end, `ι`
is the type `Challenge` of all CNFs with a circuit and a search.
-/
namespace RandomFrege
open Finset
variable {κ : Constants} {ι ι' : Type*}

/-- `w ≤ k ^ O(1)`, which is `polylog n`. -/
def Polylog (Φ : ι → SparseCNF κ) (w : ι → ℕ) : Prop := ∃ c, ∀ i, w i ≤ (Φ i).k ^ c

/-- `N ≤ 2 ^ polylog n`. -/
def Quasipoly (Φ : ι → SparseCNF κ) (N : ι → ℕ) : Prop := ∃ c, ∀ i, N i ≤ 2 ^ (Φ i).k ^ c

theorem SparseCNF.pow_mono (Φ : SparseCNF κ) {c c' : ℕ} (le : c ≤ c') : Φ.k ^ c ≤ Φ.k ^ c' :=
  Nat.pow_le_pow_right (by have := Φ.two_le_k; omega) le

variable {Φ : ι → SparseCNF κ} {w w' N N' : ι → ℕ}

namespace Polylog

theorem mono (h : Polylog Φ w) (le : ∀ i, w' i ≤ w i) : Polylog Φ w' := h.imp fun _ h i => (le i).trans (h i)

theorem reindex (h : Polylog Φ w) (f : ι' → ι) : Polylog (fun j => Φ (f j)) fun j => w (f j) := h.imp fun _ h j => h (f j)

theorem width : Polylog Φ fun i => (Φ i).k := ⟨1, by simp⟩

theorem const (n : ℕ) : Polylog Φ fun _ => n := ⟨n, fun i => (Nat.lt_pow_self (Φ i).two_le_k).le⟩

theorem mul (h : Polylog Φ w) (h' : Polylog Φ w') : Polylog Φ fun i => w i * w' i :=
  let ⟨c, h⟩ := h
  let ⟨c', h'⟩ := h'
  ⟨c + c', fun i => (Nat.mul_le_mul (h i) (h' i)).trans (pow_add ..).ge⟩

theorem add (h : Polylog Φ w) (h' : Polylog Φ w') : Polylog Φ fun i => w i + w' i := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  refine ((const 2).mul ⟨max c c', fun _ => le_rfl⟩).mono fun i => ?_
  rw [two_mul]
  exact Nat.add_le_add ((h i).trans ((Φ i).pow_mono (le_max_left ..))) ((h' i).trans ((Φ i).pow_mono (le_max_right ..)))

theorem pow (h : Polylog Φ w) (n : ℕ) : Polylog Φ fun i => w i ^ n :=
  let ⟨c, h⟩ := h
  ⟨c * n, fun i => (Nat.pow_le_pow_left (h i) n).trans (pow_mul ..).ge⟩

theorem two_pow (h : Polylog Φ w) : Quasipoly Φ fun i => 2 ^ w i := h.imp fun _ h i => Nat.pow_le_pow_right two_pos (h i)

theorem quasipoly (h : Polylog Φ w) : Quasipoly Φ w := h.imp fun _ h i => (h i).trans Nat.lt_two_pow_self.le

end Polylog

namespace Quasipoly

theorem mono (h : Quasipoly Φ N) (le : ∀ i, N' i ≤ N i) : Quasipoly Φ N' := h.imp fun _ h i => (le i).trans (h i)

theorem reindex (h : Quasipoly Φ N) (f : ι' → ι) : Quasipoly (fun j => Φ (f j)) fun j => N (f j) :=
  h.imp fun _ h j => h (f j)

theorem exponent (h : Quasipoly Φ N) : ∃ w, Polylog Φ w ∧ ∀ i, N i ≤ 2 ^ w i :=
  let ⟨c, h⟩ := h
  ⟨_, Polylog.width.pow c, h⟩

theorem const (n : ℕ) : Quasipoly Φ fun _ => n := (Polylog.const n).quasipoly

theorem mul (h : Quasipoly Φ N) (h' : Quasipoly Φ N') : Quasipoly Φ fun i => N i * N' i :=
  let ⟨_, hw, h⟩ := h.exponent
  let ⟨_, hw', h'⟩ := h'.exponent
  (hw.add hw').two_pow.mono fun i => (Nat.mul_le_mul (h i) (h' i)).trans (pow_add ..).ge

theorem add (h : Quasipoly Φ N) (h' : Quasipoly Φ N') : Quasipoly Φ fun i => N i + N' i := by
  obtain ⟨w, hw, h⟩ := h.exponent
  obtain ⟨w', hw', h'⟩ := h'.exponent
  refine ((const 2).mul (hw.add hw').two_pow).mono fun i => ?_
  rw [two_mul]
  exact Nat.add_le_add ((h i).trans (Nat.pow_le_pow_right two_pos (by omega)))
    ((h' i).trans (Nat.pow_le_pow_right two_pos (by omega)))

theorem pow (h : Quasipoly Φ N) (hw : Polylog Φ w) : Quasipoly Φ fun i => N i ^ w i :=
  let ⟨_, hw', h⟩ := h.exponent
  (hw'.mul hw).two_pow.mono fun i => (Nat.pow_le_pow_left (h i) _).trans (pow_mul ..).ge

theorem subsets {A : ι → Type} [∀ i, Fintype (A i)] (h : Quasipoly Φ fun i => Fintype.card (A i)) (hw : Polylog Φ w) :
    Quasipoly Φ fun i => #(subsetsUpTo (w i) (univ : Finset (A i))) :=
  ((h.add (const 1)).pow hw).mono fun _ => card_subsetsUpTo_le ..

theorem vars : Quasipoly Φ fun i => Fintype.card (Φ i).Var :=
  ((Polylog.const κ.c).mul .width).two_pow.mono fun i => (Φ i).logarithmic

theorem clauses : Quasipoly Φ fun i => Fintype.card (Φ i).Clause := by
  refine (vars.mul (Polylog.width.two_pow.mul (Polylog.width.pow κ.c).quasipoly)).mono fun i => ?_
  refine (card_le_card fun C _ => ?_).trans (card_biUnion_le_card_mul univ _ _ fun v _ => (Φ i).degree v)
  obtain ⟨v, hv⟩ := card_pos.1 (show 0 < #((Φ i).vars C) by have := (Φ i).two_le_k; rw [(Φ i).card_vars]; omega)
  exact mem_biUnion.2 ⟨v, mem_univ v, mem_filter.2 ⟨mem_univ C, hv⟩⟩

theorem moves : Quasipoly Φ fun i => Fintype.card (Move (Φ i)) :=
  ((const 1).add (vars.add ((vars.mul (const 2)).add clauses))).mono fun i => by simp [← Fintype.card_congr Move.kinds]

theorem fanIn : Quasipoly Φ fun i => (Φ i).fanIn :=
  ((Polylog.width.mono fun _ => Nat.div_le_self _ 4).add (.const 1)).two_pow.mono fun _ => (fanInFor_lt_two_pow _).le

end Quasipoly
end RandomFrege
