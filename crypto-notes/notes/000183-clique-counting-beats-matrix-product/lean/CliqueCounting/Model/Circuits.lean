import CliqueCounting.Background.Programs
import CliqueCounting.Model.Products

/-! # The first model: counting arithmetic operations -/

namespace CliqueCounting.Model

open Complexity Complexity.WordRAM Set
open Fintype (card)

variable {α τ : ℝ} {price : ℕ → ℕ} {R ι I : ℕ → Type} [∀ n, CommRing (R n)] {S : ∀ n, Set (R n)} {f : ∀ n, I n → R n}

/-- From `S n`, a program of cost `O(n ^ α)` prepares elements from which each entry of `f n` takes `O(1)` operations. -/
def Prepared (α : ℝ) (price : ℕ → ℕ) (S : ∀ n, Set (R n)) (f : ∀ n, I n → R n) : Prop :=
  ∃ (T : ∀ n, Set (R n)) (s : ℕ → ℕ) (c : ℕ), IsBigOPow (fun n => s n) α ∧
    ∀ n, Reaches price (S n) (s n) (T n) ∧ ∀ i, Reaches price (T n) c {f n i}

theorem Prepared.of_reaches {T : ∀ n, Set (R n)} {s : ℕ → ℕ} (cost : IsBigOPow (fun n => s n) α)
    (h : ∀ n, Reaches price (S n) (s n) (T n)) (mem : ∀ n i, f n i ∈ T n) : Prepared α price S f :=
  ⟨T, s, 0, cost, fun n => ⟨h n, fun i => .of_mem (mem n i)⟩⟩

/-- A table whose size is within the budget can be written out. -/
theorem Prepared.reaches [∀ n, Fintype (I n)] (h : Prepared α price S f) (size : IsBigOPow (fun n => card (I n)) α) :
    ∃ s : ℕ → ℕ, IsBigOPow (fun n => s n) α ∧ ∀ n, Reaches price (S n) (s n) (range (f n)) :=
  let ⟨_, _, c, cost, h⟩ := h
  ⟨_, cost.add (size.const_mul c), fun n => (h n).1.trans
    ((Reaches.iUnion (h n).2).mono (mul_comm ..).le (range_subset_iff.2 fun i => mem_iUnion.2 ⟨i, rfl⟩))⟩

variable (F : Type) [CommRing F] [∀ n, Algebra F (R n)] (hα : 0 ≤ α) (price) (x : ∀ n, ι n → R n)

/-- Straight-line programs with the inputs `x n`, constants in `F`, and products of order `N` at the cost `price N`. -/
def programs : Model α R where
  Has := Prepared α price fun n => given F (x n)
  has_one := .of_reaches (.const 0 hα) (fun _ => .of_subset Subset.rfl) fun _ _ => .inr ⟨1, map_one _⟩
  has_op o := fun ⟨_, _, _, cost, h⟩ ⟨_, _, _, cost', h'⟩ => ⟨_, _, _, cost.add cost', fun n =>
    ⟨(h n).1.union (h' n).1, fun i => .op o (((h n).2 i).of_more subset_union_left) (((h' n).2 i).of_more subset_union_right)⟩⟩
  has_rearranged {_ _ _ _ _ φ} := fun ⟨T, s, c, cost, h⟩ _ => ⟨fun n => T n ∪ {0}, s, c, cost, fun n =>
    ⟨(h n).1.union (.of_mem (s := 0) (.inr ⟨0, map_zero _⟩)), fun j => by
      dsimp only
      cases φ n j
      exacts [.of_mem (.inr rfl), ((h n).2 _).of_more subset_union_left]⟩⟩
  has_sum {_ _ _ _ _ _ f} _ _ _ size h := by
    obtain ⟨s, cost, h⟩ := h.reaches (by simpa only [Fintype.card_prod] using size)
    exact .of_reaches (cost.add size) (fun n => ((h n).union (.of_mem (s := 0) (.inr ⟨0, map_zero _⟩))).trans
      (.iUnion fun i => .mono (.sum (s := 0) (.inr rfl) (fun j => .of_mem (.inl ⟨(i, j), rfl⟩)) .univ) (one_mul _).le Subset.rfl))
      fun n i => mem_iUnion.2 ⟨i, rfl⟩

variable {F hα price x} [∀ n, Stored (I n)]

/-- Inputs and constants are free. -/
theorem programs_has (mem : ∀ n i, f n i ∈ given F (x n)) : (programs price F hα x).Has f :=
  Prepared.of_reaches (.const 0 hα) (fun _ => .of_subset Subset.rfl) mem

/-- Matrices are multiplied by calling the black box. -/
theorem programs_multiplies (hτ : 2 ≤ τ) (cheap : IsBigOPow (fun N => price N) τ) : (programs price F hα x).Multiplies τ := by
  intro B _ _ N _ _ pos cost f g hf hg
  obtain ⟨C, -, cheap⟩ := cheap.exists_le
  have size : IsBigOPow (fun n => card (B n × Fin (N n) × Fin (N n))) α := cost.of_le fun n => by
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, ← sq, ← Real.rpow_two, Nat.cast_pow]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast pos n) hτ) (Nat.cast_nonneg _)
  have calls : IsBigOPow (fun n => (card (B n) * price (N n) : ℕ)) α := cost.of_le_mul C fun n => by
    rw [Nat.cast_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (cheap _ (pos n)) (Nat.cast_nonneg _)
  obtain ⟨s, left, hf⟩ := Prepared.reaches hf size
  obtain ⟨s', right, hg⟩ := Prepared.reaches hg size
  exact Prepared.of_reaches ((left.add right).add calls) (fun n => ((hf n).union (hg n)).trans (.iUnion fun b =>
    .call (.of (f n b)) (.of (g n b)) (fun p => .inl ⟨(b, p.swap), rfl⟩) fun p => .inr ⟨(b, p.swap), rfl⟩))
    fun n p => mem_iUnion.2 ⟨p.1, p.2.swap, rfl⟩

/-- **From the model to circuits.** The ring is that of the functions of the input, and the black box is a family of circuits. -/
theorem exists_circuits [∀ n, Fintype (I n)] {box : ∀ N, ArithCircuit F (Fin N × Fin N ⊕ Fin N × Fin N) (Fin N × Fin N)}
    (correct : ∀ N (X Y : Matrix (Fin N) (Fin N) F), (box N).eval (Sum.elim X.vec Y.vec) = (X * Y).vec)
    {f : ∀ n, I n → (ι n → F) → F} (h : (programs (fun N => (box N).size) F hα fun n (i : ι n) (e : ι n → F) => e i).Has f)
    (size : IsBigOPow (fun n => card (I n)) α) :
    ∃ C : ∀ n, ArithCircuit F (ι n) (I n), IsBigOPow (fun n => (C n).size) α ∧ ∀ n e i, (C n).eval e i = f n i e := by
  obtain ⟨s, cost, h⟩ := Prepared.reaches h size
  choose C small computes using fun n => (h n).exists_circuit fun N X Y => funext₂ fun p e => by
    rw [eval_apply, Matrix.vec, Matrix.mul_apply, Finset.sum_apply]
    exact (congrArg ((box N).eval · _) (by ext (_ | _) <;> rfl)).trans (congrFun (correct N (X.map (· e)) (Y.map (· e))) p)
  exact ⟨C, cost.of_nat_le small, fun n e i => by rw [← computes, eval_apply]⟩

end CliqueCounting.Model
