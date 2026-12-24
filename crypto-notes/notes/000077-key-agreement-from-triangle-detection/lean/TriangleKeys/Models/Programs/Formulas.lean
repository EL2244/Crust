import TriangleKeys.Models.Counts
import TriangleKeys.Models.Programs.Arithmetic

/-!
# A program evaluates a formula

It copies its input into an array once. After that it reads a bit in one step, and a formula costs as much as its number
of terms.
-/

namespace TriangleKeys.Models.Programs
open Complexity WordRAM

section
variable {X : Type} [Written X]

theorem words_eq_ofFn (x : X) : words x = List.ofFn fun k : Fin (length X) => (bit x k).val := by
  rw [words, write_eq_ofFn, List.map_ofFn]
  rfl

theorem words_array {N : ℕ} (x : Fin N → X) : words x = (List.ofFn fun i => words (x i)).flatten := by
  rw [words, write_array, List.map_flatten, List.map_ofFn]
  rfl

end

/-- A size, and an input whose bits have been copied into an array. -/
structure Indexed (X : ℕ → Type) where
  n : ℕ
  x : X n

variable {X : ℕ → Type} [∀ n, Written (X n)] {b c : ℝ} {N T : ℕ → ℕ}

noncomputable instance : Stored (Indexed X) := .comap fun p => (p.n, fun k : ℕ => (words p.x)[k]?)

section
variable {α : Type} [Stored α] {T : α → ℕ} {p : α → Indexed X}

theorem Indexed.fast_parts (h : Fast T p) : Fast T fun s => ((p s).n, fun k : ℕ => (words (p s).x)[k]?) := h.same

theorem Indexed.fast_size (h : Fast T p) : Fast T fun s => (p s).n := (fast_parts h).fst

theorem Indexed.fast_bit {k : α → ℕ} (h : Fast T p) (address : Fast T k) : Fast T fun s => (bit (p s).x (k s)).val :=
  ((Fast.app (fun s (k : ℕ) => (words (p s).x)[k]?) k (fast_parts h).snd address).optionGetD (.const 0)).congr
    fun _ => by rw [← getD_words, List.getD_eq_getElem?_getD]

end

/-- The values at `N` consecutive arguments. -/
theorem fast_block (count : Param N c) (v : Indexed X → ℕ → ℕ)
    (h : Fast (fun p : Indexed X × ℕ => T p.1.n) fun p => v p.1 p.2) :
    Fast (fun p : Indexed X × ℕ => N p.1.n * (T p.1.n + 1)) fun p (j : Fin (N p.1.n)) => v p.1 (p.2 * N p.1.n + j) := by
  refine .lam (fast_param count (Indexed.fast_size Fast.self.fst)) ?_ fun _ => Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  refine h.comp (φ := fun q : Σ p : Indexed X × ℕ, Fin (N p.1.n) => (q.1.1, q.1.2 * N q.1.1.n + q.2.val)) ?_
    fun q => le_share q.2 (Nat.mul_le_mul_left _ (Nat.le_succ _))
  exact Fast.self.sigmaFst.fst.pair
    ((Fast.self.sigmaFst.snd.mulNat (fast_param count (Indexed.fast_size Fast.self.sigmaFst.fst))).addNat Fast.var.finVal)

/-- The same values as a list. -/
theorem fast_row (count : Param N c) (v : Indexed X → ℕ → ℕ)
    (h : Fast (fun p : Indexed X × ℕ => T p.1.n) fun p => v p.1 p.2) :
    Fast (fun p : Indexed X × ℕ => N p.1.n * (T p.1.n + 1))
      fun p => List.ofFn fun j : Fin (N p.1.n) => v p.1 (p.2 * N p.1.n + j) :=
  (fast_param count (Indexed.fast_size Fast.self.fst)).ofFn (fast_block count v h)
    fun _ => Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

/-- A formula with `Õ(n ^ b)` terms takes time `Õ(n ^ b)`. -/
theorem fast_formula (X : ℕ → Type) [∀ n, Written (X n)] {F : ℕ → (ℕ → F2) → ℕ → ℕ} (formula : Formula b F)
    (nonneg : 0 ≤ b) : ∃ T, Grows b T ∧ Fast (fun p : Indexed X × ℕ => T p.1.n) fun p => F p.1.n (bit p.1.x) p.2 := by
  induction formula with
  | size => exact ⟨_, .const 0 nonneg, Indexed.fast_size Fast.self.fst⟩
  | arg => exact ⟨_, .const 0 nonneg, Fast.self.snd⟩
  | read => exact ⟨_, .const 0 nonneg, Indexed.fast_bit Fast.self.fst Fast.self.snd⟩
  | op easy _ _ first second =>
    obtain ⟨S, small, first⟩ := first nonneg
    obtain ⟨T, small', second⟩ := second nonneg
    exact ⟨_, small.add small',
      fast_easy easy (first.mono fun _ => Nat.le_add_right ..) (second.mono fun _ => Nat.le_add_left ..)⟩
  | comp _ _ outer inner =>
    obtain ⟨S, small, outer⟩ := outer nonneg
    obtain ⟨T, small', inner⟩ := inner nonneg
    have argument := (Fast.self.fst.pair inner).mono fun p => Nat.le_add_left _ (S p.1.n)
    exact ⟨_, small.add small', outer.comp argument fun _ => Nat.le_add_right ..⟩
  | @sum b c N F terms few _ term =>
    obtain ⟨T, small, term⟩ := term (sub_nonneg.2 few)
    have table := Fast.sigmaMk (δ := fun _ N => Fin N → ℕ) (fast_param terms (Indexed.fast_size Fast.self.fst))
      (fast_block terms (fun p : Indexed X => F p.n (bit p.x)) term)
    have total := (Grows.of_param terms).mul (small.add (.const 1 (sub_nonneg.2 few)))
    exact ⟨fun n => N n * (T n + 1), total.mono (by linarith),
      (fast_sum.comp table fun _ => Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).congr fun _ => Finset.sum_range _⟩

end TriangleKeys.Models.Programs
