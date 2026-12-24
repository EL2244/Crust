import Toolkit.HiddenStructure.FastProduct.OneRound
import Toolkit.HiddenStructure.FastProduct.SparseLists
/-!
# The key of Construction 7.3

Its size, the distribution of its matrix, and the programs that draw it and multiply with it. Each is found one round at a
time.
-/
namespace Toolkit.FastProduct
noncomputable section
open Classical Law Matrix
variable {B : Operations} {F : Type} {n : ℕ} {p t : ℕ → ℕ}

/-- The paper's `T`: the number of positions that the key lists in the first `L` rounds. -/
def listed (p t : ℕ → ℕ) (L : ℕ) : ℕ := ∑ i ∈ Finset.range L, (p (i + 1) - p i) * t i

theorem listed_succ (i : ℕ) : listed p t (i + 1) = listed p t i + (p (i + 1) - p i) * t i := Finset.sum_range_succ _ _

theorem key_cells : ∀ L, cells (Key F n p t L) = p 0 * n + 2 * listed p t L
  | 0 => by show Nat.card _ * (Nat.card _ * 1) = _; simp [listed]
  | L + 1 => by
    show cells (Key F n p t L) + Nat.card _ * (Nat.card _ * (1 + 1)) = _
    rw [key_cells L, listed_succ]; simp; ring

variable (F n p t) in
/-- The lists of round `i`. -/
abbrev Lists (i : ℕ) := Fin (p (i + 1) - p i) → Fin (t i) → Fin (p i + n) × F

variable [Field F]

/-- A round extends the matrix by the rows `eᵀ (M ; I)`. -/
theorem matrix_succ (i : ℕ) (earlier : Key F n p t i) (lists : Lists F n p t i) :
    matrix F n p t (i + 1) (earlier, lists) = of (extend _ (matrix F n p t i earlier) fun j =>
      expand (lists j) ᵥ* withIdentity (matrix F n p t i earlier)) := by
  have combination (l : Fin (t i) → Fin (p i + n) × F) (M : Matrix (Fin (p i + n)) (Fin n) F) :
      expand l ᵥ* M = ∑ a, (l a).2 • M (l a).1 := by
    ext j
    simp only [vecMul, dotProduct, expand, Finset.sum_mul]
    rw [Finset.sum_comm]; simp
  simp only [combination]
  rfl

/-- So each new entry of a product is the listed combination of entries that are already known, those of `M x` and of `x`. -/
theorem product_succ (i : ℕ) (earlier : Key F n p t i) (lists : Lists F n p t i) (x : Fin n → F) :
    matrix F n p t (i + 1) (earlier, lists) *ᵥ x = extend _ (matrix F n p t i earlier *ᵥ x) fun j =>
      ∑ a, (lists j a).2 * Fin.append (matrix F n p t i earlier *ᵥ x) x (lists j a).1 := by
  rw [matrix_succ]
  generalize matrix F n p t i earlier = M
  have known : withIdentity M *ᵥ x = Fin.append (M *ᵥ x) x := funext fun row => by
    induction row using Fin.addCases with
    | left row => rw [Fin.append_left]; exact congrArg (· ⬝ᵥ x) (Fin.append_left _ _ row)
    | right row =>
      rw [Fin.append_right]
      exact (congrArg (· ⬝ᵥ x) (Fin.append_right _ _ row)).trans (congrFun (one_mulVec x) row)
  have entry (l : Fin (t i) → Fin (p i + n) × F) :
      expand l ᵥ* withIdentity M ⬝ᵥ x = ∑ a, (l a).2 * Fin.append (M *ᵥ x) x (l a).1 := by
    rw [← dotProduct_mulVec, known]
    simp only [dotProduct, expand, Finset.sum_mul]
    rw [Finset.sum_comm]; simp
  funext row
  show extend (α := Fin n → F) _ M (fun j => expand (lists j) ᵥ* withIdentity M) row ⬝ᵥ x = _
  unfold extend
  split_ifs
  exacts [rfl, entry _]

variable [Finite F]

/-- The matrix of a random key is made by one round from the matrix of a random key with one round less. -/
theorem random_matrix_succ [∀ i, NeZero (p i)] (i : ℕ) (fits : t i ≤ p i + n) :
    (key F n p t (i + 1)).map (matrix F n p t (i + 1))
      = (key F n p t i).map (matrix F n p t i) >>= addRows (p (i + 1)) (exactWeight F _ (t i)) := by
  refine Law.ext' fun G => ?_
  simp only [ex_bind', ex_map, addRows, newRow, ← expand_sparseList fits, Law.map_map, iid, pi_map]
  exact (ex_bind' ..).trans (ex_congr _ fun earlier => (ex_bind' ..).trans (ex_congr _ fun lists =>
    (ex_pure' ..).trans (congrArg G (matrix_succ i earlier lists))))

variable [Arith B F]

/-- Drawing a key: the first rows, and then one list for each later row. -/
theorem key_program [∀ i, NeZero (p i)] {c : ℕ} (grows : Monotone p) (L : ℕ)
    (draws : ∀ i < L, Draws B (sparseList F (p i + n) (t i)) (c * t i)) :
    Draws B (key F n p t L) (3 * n * p 0 + c * listed p t L + p L) := by
  induction L with
  | zero => exact (Program.uniformMat (m := Fin (p 0)) (n := Fin n) (R := F)).le (by cost)
  | succ L earlier =>
    have lists := Program.pi (f := fun _ (_ : Fin (p (L + 1) - p L)) => sparseList F (p L + n) (t L))
      fun _ => draws L (by omega)
    refine (Program.pair (earlier fun i h => draws i (by omega)) lists).le ?_
    obtain ⟨new, rows⟩ := Nat.exists_eq_add_of_le (grows (Nat.le_add_right L 1))
    rw [Fintype.card_fin, listed_succ, rows, Nat.add_sub_cancel_left]
    cost

/-- A product takes `2 n` steps for each of the first rows, and four steps for each listed position: two to read the known
entry, a multiplication and an addition. -/
theorem product_program (grows : Monotone p) (L : ℕ) :
    Multiplies F n p t B L (2 * n * p 0 + 4 * listed p t L + (3 * L + 2) * (p L + n)) := by
  induction L with
  | zero =>
    exact (Computes.mulVec (X := Matrix (Fin (p 0)) (Fin n) F × (Fin n → F)) Computes.id.fst Computes.id.snd).le (by cost)
  | succ L earlier =>
    have combine : Computes B (fun (y : Lists F n p t L × (Fin (p L + n) → F)) j => ∑ a, (y.1 j a).2 * y.2 (y.1 j a).1) _ :=
      Computes.array fun j => Computes.sum fun a =>
        have term := (Computes.id.fst.get (i := j)).get (i := a)
        term.snd.mul (Computes.id.snd.lookupCell term.fst)
    have input := Computes.id (B := B) (X := (Key F n p t L × Lists F n p t L) × (Fin n → F))
    have state := Computes.id (B := B) (X := ((Key F n p t L × Lists F n p t L) × (Fin n → F)) × (Fin (p L) → F))
    have finish := Program.call₂ (extend_program (b := p (L + 1))) state.snd
      (Program.call₂ combine state.fst.fst.snd (Program.call₂ append_program state.snd state.fst.snd))
    have whole := Program.call₂ finish input (Program.call₂ earlier input.fst.fst input.snd)
    refine Computes.congr (whole.le ?_) fun y => product_succ L y.1.1 y.1.2 y.2
    obtain ⟨new, rows⟩ := Nat.exists_eq_add_of_le (grows (Nat.le_add_right L 1))
    rw [Fintype.card_fin, listed_succ, rows, Nat.add_sub_cancel_left]
    cost

end
end Toolkit.FastProduct
