import Toolkit.Background
import Toolkit.Statements.HiddenStructure
/-!
# A key that is triangular for its holder

Overwriting the blocks below the diagonal keeps a uniform key uniform. A system that agrees with the gadget matrix on and
above the diagonal is solved in digits, one row after another.
-/
namespace Toolkit.HalfKey
noncomputable section
open Classical Law Matrix
variable {B : Operations} {q r k m c : ℕ} [NeZero q]

/-- An `r × r k` matrix, divided into `r²` blocks of `k` entries. -/
abbrev Blocks (q r k : ℕ) := Matrix (Fin r) (Fin r × Fin k) (ZMod q)

/-! ## Overwriting the lower half -/

/-- Overwrite the blocks below the diagonal by uniform ones. -/
def overwrite (key : Matrix (Fin r) (Fin m) (ZMod q) × Blocks q r k) :
    Law (Matrix (Fin r) (Fin m) (ZMod q) × Blocks q r k) := do
  let W ← unif (Blocks q r k)
  pure (key.1, upperFrom key.2 W)

/-- It takes a gadget key to the new key. -/
theorem overwrite_key (β : ℕ) (χ : Law (Fin m → ZMod q)) : trapdoorKey χ (gadget β) >>= overwrite = halfKey r k β χ := by
  refine Law.ext' fun F => ?_
  simp only [halfKey, overwrite, ex_bind', ex_pure']
  exact ex_comm _ _ _

/-- It keeps a uniform matrix uniform. -/
theorem overwrite_uniform : unif _ >>= overwrite (q := q) (r := r) (k := k) (m := m) = unif _ := by
  refine Law.ext' fun F => ?_
  simp only [overwrite, ex_bind', ex_pure', ex_unif_pair]
  refine ex_congr _ fun H => ?_
  rw [← ex_unif_pair fun x : Blocks q r k × Blocks q r k => F (H, upperFrom x.1 x.2)]
  refine ex_unif_onto (fun x : Blocks q r k × Blocks q r k => upperFrom x.1 x.2) (fun x y => ?_)
    (fun C => ⟨(C, C), ?_⟩) fun C => F (H, C)
  all_goals ext i j; by_cases upper : i ≤ j.1 <;> simp [upperFrom, upper]

theorem overwrite_program [Arith B (ZMod q)] :
    Program B (overwrite (q := q) (r := r) (k := k) (m := m)) (r * (4 * (r * k) + 2)) := by
  have merge : Computes B (fun x : Blocks q r k × Blocks q r k => upperFrom x.1 x.2) _ :=
    Computes.matrix (c := 0) fun _ _ => Computes.iteStatic (c := 0) (d := 0) Computes.id.fst.entry Computes.id.snd.entry
  unfold overwrite; prog [merge]; cost

/-! ## Solving a triangular system -/

variable (β : ℕ)

/-- `T` agrees with the gadget matrix on and above the diagonal. -/
def Triangular (T : Blocks q r k) : Prop := ∀ i j, i ≤ j.1 → T i j = gadget β i j

omit [NeZero q] in
/-- Whatever the string `W` is, `H E + C` is triangular. -/
theorem triangular (HE W : Blocks q r k) : Triangular β (HE + upperFrom (gadget β - HE) W) := fun i j upper => by
  simp [upperFrom, upper]

/-- The `k` digits of a residue in base `β`. -/
def digits (x : ZMod q) (place : Fin k) : ZMod q := ((x.val / β ^ place.val % β : ℕ) : ZMod q)

/-- Solve row `i` of `T z = u`: block `i` of `z` becomes the digits of what the earlier blocks leave of `u i`. -/
def solveRow (i : Fin r) (T : Blocks q r k) (u : Fin r → ZMod q) (z : Fin r × Fin k → ZMod q) : Fin r × Fin k → ZMod q :=
  fun j => if j.1 = i then digits β (u i - T i ⬝ᵥ z) j.2 else z j

/-- Starting from `z = 0`, solve the first `i` rows in turn. -/
def solveRows (T : Blocks q r k) (u : Fin r → ZMod q) : ∀ i ≤ r, Fin r × Fin k → ZMod q
  | 0, _ => 0
  | i + 1, h => solveRow β ⟨i, h⟩ T u (solveRows T u i (by omega))

variable {β} {T : Blocks q r k} {u : Fin r → ZMod q}

/-- The gadget adds the digits up again. -/
theorem sum_digits (enough : q ≤ β ^ k) (x : ZMod q) : ∑ place : Fin k, (β : ZMod q) ^ place.val * digits β x place = x := by
  have expansion := finFunctionFinEquiv_apply (finFunctionFinEquiv.symm ⟨x.val, x.val_lt.trans_le enough⟩)
  rw [Equiv.apply_symm_apply] at expansion
  simpa [digits, mul_comm] using congrArg (Nat.cast : ℕ → ZMod q) expansion.symm

omit [NeZero q] in
/-- The blocks that have not been reached are still zero. -/
theorem solveRows_later (i : ℕ) (h : i ≤ r) (j : Fin r × Fin k) (later : i ≤ j.1) : solveRows β T u i h j = 0 := by
  induction i with
  | zero => rfl
  | succ i ih => exact (ite_eq_right fun e => by simp [e] at later).trans (ih _ (by omega))

/-- All entries of the solution are digits. -/
theorem solveRows_digits (enough : q ≤ β ^ k) (i : ℕ) (h : i ≤ r) (j : Fin r × Fin k) : (solveRows β T u i h j).val < β := by
  have base : 0 < β := Nat.pos_of_ne_zero fun zero => by
    rw [zero, zero_pow j.2.pos.ne'] at enough
    exact NeZero.ne q (by omega)
  induction i with
  | zero => simpa [solveRows] using base
  | succ i ih =>
    simp only [solveRows, solveRow]
    split
    · exact (ZMod.val_natCast _ _).trans_lt ((Nat.mod_le _ _).trans_lt (Nat.mod_lt _ base))
    · exact ih _

/-- Filling block `i` solves row `i`. It does not disturb the rows before it, which are zero in that block. -/
theorem solveRow_dot (enough : q ≤ β ^ k) (shape : Triangular β T) {i row : Fin r} {z : Fin r × Fin k → ZMod q}
    (empty : ∀ place, z (i, place) = 0) (before : row ≤ i) :
    T row ⬝ᵥ solveRow β i T u z = if row = i then u i else T row ⬝ᵥ z := by
  have block (b : Fin r) : ∑ place, T row (b, place) * solveRow β i T u z (b, place) =
      ∑ place, T row (b, place) * z (b, place) + if b = i then (if row = i then u i - T i ⬝ᵥ z else 0) else 0 := by
    by_cases here : b = i
    · subst here
      simp only [solveRow, shape row (b, _) before, empty]
      by_cases diagonal : row = b <;> simp [gadget, diagonal, sum_digits enough]
    · simp [solveRow, here]
  have total : T row ⬝ᵥ solveRow β i T u z = T row ⬝ᵥ z + if row = i then u i - T i ⬝ᵥ z else 0 := by
    rw [dotProduct, Fintype.sum_prod_type, Finset.sum_congr rfl fun b _ => block b, Finset.sum_add_distrib]
    simp [dotProduct, Fintype.sum_prod_type]
  rw [total]
  split_ifs with diagonal <;> simp [diagonal]

/-- So after `i` rounds the first `i` rows are solved. -/
theorem solveRows_solves (enough : q ≤ β ^ k) (shape : Triangular β T) (i : ℕ) (h : i ≤ r) (row : Fin r) (done : row < i) :
    T row ⬝ᵥ solveRows β T u i h = u row := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [solveRows, solveRow_dot enough shape (fun _ => solveRows_later i _ _ le_rfl) (Fin.le_def.2 (Nat.le_of_lt_succ done))]
    split_ifs with last
    · rw [last]
    · exact ih _ (by have := Fin.val_ne_of_ne last; simp only at this; omega)

/-- Each row takes one inner product and `k` digits. -/
theorem solveRows_program [Arith B (ZMod q)] (extracts : ExtractsDigits B q β c) (i : ℕ) (h : i ≤ r) :
    Computes B (fun x : Blocks q r k × (Fin r → ZMod q) => solveRows β x.1 x.2 i h)
      (r * k + i * (k * (3 * r + c + 1) + 2)) := by
  induction i with
  | zero => exact (Computes.const (y := (0 : Fin r × Fin k → ZMod q))).le (by simp)
  | succ i earlier =>
    let row : Fin r := ⟨i, h⟩
    have inDigits : Computes B (digits (q := q) (k := k) β) _ := Computes.array fun place => extracts place.val
    have insert : Computes B (fun (x : (Fin k → ZMod q) × (Fin r × Fin k → ZMod q)) (j : Fin r × Fin k) =>
        if j.1 = row then x.1 j.2 else x.2 j) _ :=
      Computes.array (c := 0) fun _ => Computes.iteStatic (c := 0) (d := 0) Computes.id.fst.get Computes.id.snd.get
    have oneRow : Computes B (fun x : (Blocks q r k × (Fin r → ZMod q)) × (Fin r × Fin k → ZMod q) =>
        solveRow β row x.1.1 x.1.2 x.2) _ :=
      Program.call₂ insert (Program.call inDigits ((Computes.id.fst.snd.get (i := row)).sub
        ((Computes.id.fst.fst.row (i := row)).dot Computes.id.snd))) Computes.id.snd
    exact (Program.call₂ oneRow Computes.id (earlier (by omega))).le (by cost)

end
end Toolkit.HalfKey
