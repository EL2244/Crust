import CliqueCounting.Background.Listed
import CliqueCounting.Background.BigO

/-!
# One analysis for both measures of cost

The algorithm fills tables of ring elements. Its analysis uses only a few facts about which tables can be had at the cost
`O(n ^ α)`, and these are collected here as a `Model`. Arithmetic circuits are a model (`Model.Circuits`) and so is the word RAM
(`Model.WordRAM`), so the algorithm is written and analysed once. Nothing here has to be trusted.

To *have* a table means that, after a preparation of cost `O(n ^ α)`, each entry takes `O(1)` operations. So a table whose entries
are short formulas in other tables is free, whatever its size, and only sums and matrix products are paid for. Indices are always
handled in a way that a word RAM can follow. Circuits do not need that, but it does them no harm.
-/

namespace CliqueCounting

open Complexity Complexity.WordRAM Finset
open Fintype (card)

/-- The time `n ^ α`, as a positive integer. -/
noncomputable def time (α : ℝ) (n : ℕ) : ℕ := ⌈(n : ℝ) ^ α⌉₊ + 1

theorem IsBigOPow.within {N : ℕ → ℕ} {α : ℝ} (h : IsBigOPow (fun n => N n) α) : Within (time α) N := by
  obtain ⟨C, -, h⟩ := h.exists_le
  refine (Within.self.const_mul (⌈C⌉₊ + N 0)).mono fun n => ?_
  obtain rfl | pos := n.eq_zero_or_pos
  · exact (Nat.le_add_left ..).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  · refine le_trans ?_ (Nat.mul_le_mul (Nat.le_add_right ..) (Nat.le_succ _))
    exact_mod_cast (h n pos).trans (mul_le_mul (Nat.le_ceil C) (Nat.le_ceil _) (by positivity) (Nat.cast_nonneg _))

/-- A way of computing in the rings `R n`, with the budget `O(n ^ α)`. An element of `R n` is typically a function of the input of
size `n`. A table `f n : I n → R n` is given for all `n` at once, so that one algorithm has to serve all sizes. -/
structure Model (α : ℝ) (R : ℕ → Type) [∀ n, CommRing (R n)] where
  /-- The table can be had within the budget. -/
  Has {I : ℕ → Type} [∀ n, Stored (I n)] (f : ∀ n, I n → R n) : Prop
  has_one {I : ℕ → Type} [∀ n, Stored (I n)] : Has fun n (_ : I n) => 1
  /-- Tables can be added, subtracted and multiplied entry by entry. -/
  has_op {I : ℕ → Type} [∀ n, Stored (I n)] {f g : ∀ n, I n → R n} (o : ArithOp) :
    Has f → Has g → Has fun n i => o.eval (f n i) (g n i)
  /-- The entries of a table can be rearranged and repeated, and padded with zeros. -/
  has_rearranged {I J : ℕ → Type} [∀ n, Stored (I n)] [∀ n, Stored (J n)] {f : ∀ n, I n → R n} {φ : ∀ n, J n → Option (I n)} :
    Has f → Lookup (time α) φ → Has fun n j => (φ n j).elim 0 (f n)
  /-- The rows of a table can be summed, at the cost of its size. -/
  has_sum {I J : ℕ → Type} [∀ n, Stored (I n)] [∀ n, Stored (J n)] [∀ n, Fintype (I n)] [∀ n, Fintype (J n)]
    {f : ∀ n, I n × J n → R n} : Listed (time α) I → Listed (time α) J → IsBigOPow (fun n => card (I n)) α →
    IsBigOPow (fun n => (card (I n) * card (J n) : ℕ)) α → Has f → Has fun n i => ∑ j, f n (i, j)

variable {α a b : ℝ} {R : ℕ → Type} [∀ n, CommRing (R n)] {I J K P : ℕ → Type} [∀ n, Stored (I n)] [∀ n, Stored (J n)]
  [∀ n, Stored (K n)] [∀ n, Stored (P n)]

/-! ## Dimensions of tables -/

/-- The set `I n` has `O(n ^ a)` elements, and can be listed within the budget. -/
structure Dim (α : ℝ) (I : ℕ → Type) [∀ n, Stored (I n)] [∀ n, Fintype (I n)] (a : ℝ) : Prop where
  listed : Listed (time α) I
  order : IsBigOPow (fun n => card (I n)) a
  nonneg : 0 ≤ a

namespace Dim

variable [∀ n, Fintype (I n)] [∀ n, Fintype (J n)]

theorem mono (h : Dim α I a) (le : a ≤ b) : Dim α I b := ⟨h.listed, h.order.mono le, h.nonneg.trans le⟩

theorem unit : Dim α (fun _ => Unit) 0 := ⟨.unit, .const 1 le_rfl, le_rfl⟩

theorem prod (hI : Dim α I a) (hJ : Dim α J b) : Dim α (fun n => I n × J n) (a + b) :=
  ⟨hI.listed.prod hJ.listed, by simpa only [Fintype.card_prod] using hI.order.mul hJ.order, add_nonneg hI.nonneg hJ.nonneg⟩

/-- There are `n ^ k` tuples of `k` vertices. -/
theorem tuples (k : ℕ) : Dim α (fun n => Fin k → Fin n) k :=
  ⟨.tuples .self k, by simpa using IsBigOPow.self.pow k, k.cast_nonneg⟩

end Dim

/-! ## Formulas and sums -/

namespace Model

/-- Having a single element of the ring. -/
def Has₀ (M : Model α R) (x : ∀ n, R n) : Prop := M.Has fun n (_ : Unit) => x n
/-- Having a matrix. -/
def Has₂ (M : Model α R) (f : ∀ n, I n → J n → R n) : Prop := M.Has fun n (p : I n × J n) => f n p.1 p.2
/-- Having a family of matrices. -/
def Has₃ (M : Model α R) (f : ∀ n, I n → J n → K n → R n) : Prop := M.Has fun n (p : I n × J n × K n) => f n p.1 p.2.1 p.2.2

variable {M : Model α R} {f g : ∀ n, I n → R n}

namespace Has

theorem congr (h : M.Has f) (eq : ∀ n i, g n i = f n i) : M.Has g := (funext₂ eq : g = f) ▸ h

theorem sub (hf : M.Has f) (hg : M.Has g) : M.Has fun n i => f n i - g n i := M.has_op .sub hf hg
theorem mul (hf : M.Has f) (hg : M.Has g) : M.Has fun n i => f n i * g n i := M.has_op .mul hf hg

/-- A product with a constant number of factors. -/
theorem prod {ι : Type} (s : Finset ι) {f : ι → ∀ n, I n → R n} (h : ∀ t, M.Has (f t)) : M.Has fun n i => ∏ t ∈ s, f t n i := by
  induction s using Finset.cons_induction with
  | empty => exact M.has_one
  | cons t s _ ih => simpa only [prod_cons] using (h t).mul ih

theorem ite {p : ∀ n, I n → Prop} [∀ n i, Decidable (p n i)] (hp : Testable (time α) p) (h : M.Has f) :
    M.Has fun n i => if p n i then f n i else 0 :=
  (M.has_rearranged (φ := fun n i => if p n i then some i else none) h (.ite hp (Lookup.self.map .some) (.const .none))).congr
    fun _ _ => by split_ifs <;> rfl

end Has

section
variable {i : ∀ n, P n → I n} {j : ∀ n, P n → J n} {k : ∀ n, P n → K n}

/-- An entry of a table, as part of a formula. -/
theorem Has.entry (h : M.Has f) (hi : Lookup (time α) i := by rearrange) : M.Has fun n p => f n (i n p) :=
  M.has_rearranged (φ := fun n p => some (i n p)) h (hi.map .some)

theorem Has₂.entry {f : ∀ n, I n → J n → R n} (h : M.Has₂ f) (hi : Lookup (time α) i := by rearrange)
    (hj : Lookup (time α) j := by rearrange) : M.Has fun n p => f n (i n p) (j n p) := Has.entry h (hi.pair hj)

theorem Has₃.entry {f : ∀ n, I n → J n → K n → R n} (h : M.Has₃ f) (hi : Lookup (time α) i := by rearrange)
    (hj : Lookup (time α) j := by rearrange) (hk : Lookup (time α) k := by rearrange) :
    M.Has fun n p => f n (i n p) (j n p) (k n p) := Has.entry h (hi.pair (hj.pair hk))

end

/-- Adding rows and columns of zeros. -/
theorem Has₃.pad {Q : ℕ → Type} [∀ n, Stored (Q n)] {f : ∀ n, I n → J n → K n → R n} {row : ∀ n, P n → Option (J n)}
    {col : ∀ n, Q n → Option (K n)} (h : M.Has₃ f) (hrow : Lookup (time α) row) (hcol : Lookup (time α) col) :
    M.Has₃ fun n i p q => (row n p).elim 0 fun j => (col n q).elim 0 (f n i j) := by
  refine Has.congr (M.has_rearranged (J := fun n => I n × P n × Q n)
    (φ := fun n t => (row n t.2.1).elim none fun j => (col n t.2.2).map fun k => (t.1, j, k)) h ?_)
    fun n t => by dsimp only; cases row n t.2.1 <;> cases col n t.2.2 <;> rfl
  exact (Lookup.self.fst.pair ((hrow.comp Lookup.self.snd.fst).pair (hcol.comp Lookup.self.snd.snd))).map fun h =>
    .optionElim h.snd.fst .none (.optionMap h.snd.snd.weaken (h.fst.weaken.weaken.pair (by fast)))

/-- The sum of a table whose size is within the budget. -/
theorem Has.total [∀ n, Fintype (I n)] (h : M.Has f) (hI : Dim α I a) (le : a ≤ α) : M.Has₀ fun n => ∑ i, f n i :=
  M.has_sum (f := fun n p => f n p.2) .unit hI.listed (.const 1 (hI.nonneg.trans le)) (by simpa using hI.order.mono le) h.entry

end Model

end CliqueCounting
