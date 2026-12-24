import SearchToDecision.LargeNorm.IdleColumns
import SearchToDecision.Invariants.Basic

/-!
# Trading marked columns for steps

A round of the iteration has to end with no more marked columns than it began with, but the moments of the count mark the
columns of their indices as well. We make room for these. If some marked columns are resampled, then every two of them can be
turned into one, and the variance that is lost is at most what one step of `T` loses.
-/

noncomputable section
namespace SearchToDecision
open Complexity Matrix MonomialMap

variable {F ρ ι : Type} [Field F] [Fintype F] [Fintype ι] [DecidableEq ι] {ψ : Matrix ρ ι F → ℝ} {I B : Finset ι} {a b : ι}

theorem Marked.alongDifference (hψ : Marked ψ B) (ha : a ∈ B) (hb : b ∈ B) : Marked (alongDifference a b ψ) B := fun g hg Y => by
  have column {c} (hc : c ∈ B) : (Y * g.matrix).col c = Y.col c := funext fun r => by
    rw [col_apply, mul_matrix_apply, (hg c hc).1, (hg c hc).2]
    exact mul_one _
  rw [SearchToDecision.alongDifference, column ha, column hb, lineMean,
    ← mean_of_leftInverse (· ᵥ* g.matrix) (· ᵥ* g⁻¹.matrix) (by simp)]
  exact Law.ex_congr _ fun v => by rw [← vecMulVec_mul, ← Matrix.add_mul, hψ g hg]

variable [Fintype ρ]

/-- Whatever a monomial map puts in the place of the column `b`, the two values are correlated at least as `T ψ` is with
itself. -/
theorem Ignores.le_correlation (idle : Ignores ψ I) (hψ : Marked ψ B) (sub : I ⊆ B) (ne : b ≠ a) (ha : a ∈ I) (hb : b ∈ I)
    {g : MonomialMap F ι} (hg : g ∈ fixing F (B.erase b)) :
    𝔼 Y, T 1 ψ Y ^ 2 ≤ 𝔼 Y, alongDifference a b ψ Y * alongDifference a b ψ (Y * g.matrix) := by
  obtain ⟨c, hc⟩ : ∃ c, g.perm b = c := ⟨_, rfl⟩
  have unmarked {j} (hj : j ∈ B) (jb : j ≠ b) : j ≠ c := fun same =>
    jb (g.perm.injective ((hg j (Finset.mem_erase.2 ⟨jb, hj⟩)).1.trans (same.trans hc.symm)))
  -- We may take `g` to be the exchange of `b` with a multiple of one column.
  let exchange : MonomialMap F ι := ⟨Equiv.swap b c, fun j => if j = b then g.scalar b else if j = c then (g.scalar b)⁻¹ else 1⟩
  have agree (Y : Matrix ρ ι F) :
      alongDifference a b ψ (Y * g.matrix) = lineMean (Y.col a - (g.scalar b : F) • Y.col c) ψ (Y * exchange.matrix) := by
    refine ((hψ.alongDifference (sub ha) (sub hb)).eq_of_agree (g := exchange) (fun j hj => ?_) Y).trans
      (congrArg (lineMean · ψ _) (funext fun r => ?_))
    · by_cases jb : j = b
      · simp [exchange, jb, hc]
      · simp [exchange, hg j (Finset.mem_erase.2 ⟨jb, hj⟩), jb, unmarked hj jb, Equiv.swap_apply_of_ne_of_ne]
    · simp only [Pi.sub_apply, Pi.smul_apply, col_apply, mul_matrix_apply]
      simp [exchange, ne.symm, unmarked (sub ha) ne.symm, Equiv.swap_apply_of_ne_of_ne, mul_comm]
  simp only [agree]
  by_cases cb : c = b
  · refine (idle.correlation_rescaled ne ha hb (g.scalar b)).trans_eq (Law.ex_congr _ fun Y => congrArg _ ?_)
    refine Eq.trans (by rw [cb]) ((idle.lineMean _).eq Y _ fun j hj r => ?_).symm
    simp [exchange, cb, (ne_of_mem_of_not_mem hb hj).symm]
  · refine (idle.correlation_exchanged ne ha hb (c := c) (fun h => unmarked (sub h) cb rfl) (g.scalar b).ne_zero).ge.trans_eq
      (Law.ex_congr _ fun Y => congrArg _ ((idle.lineMean _).eq _ _ fun j hj r => ?_))
    by_cases jc : j = c <;> simp [exchange, jc, cb, (ne_of_mem_of_not_mem hb hj).symm, Equiv.swap_apply_of_ne_of_ne, mul_comm]

theorem Ignores.mean_alongDifference (idle : Ignores ψ I) (ne : b ≠ a) (ha : a ∈ I) (hb : b ∈ I) :
    𝔼 Y, alongDifference a b ψ Y = 𝔼 Y, ψ Y := by
  have each (d : ρ → F) : 𝔼 Y, lineMean d ψ Y = 𝔼 Y, ψ Y :=
    (Law.ex_comm ..).trans (by simp only [mean_add_right _ ψ, Law.ex_const])
  exact (mean_idle_pair ne (fun x y => lineMean (x - y) ψ) (fun _ _ => idle.lineMean _) ha hb).trans
    (by simp only [each, Law.ex_const])

/-- Unmarking the column `b` loses no more variance than a step does. -/
theorem Ignores.variance_T_le_sym (idle : Ignores ψ I) (hψ : Marked ψ B) (sub : I ⊆ B) (ne : b ≠ a) (ha : a ∈ I) (hb : b ∈ I) :
    Var (T 1 ψ) ≤ Var (sym (B.erase b) (alongDifference a b ψ)) := by
  have means : (unif _).ex (sym (B.erase b) (alongDifference a b ψ)) = (unif _).ex (T 1 ψ) :=
    (mean_sym _ _).trans ((idle.mean_alongDifference ne ha hb).trans (mean_T 1 ψ).symm)
  rw [Law.variance_eq, Law.variance_eq, means, sub_le_sub_iff_right]
  calc 𝔼 Y, T 1 ψ Y ^ 2 ≤ 𝔼 g' : fixing F (B.erase b), 𝔼 g : fixing F (B.erase b),
        𝔼 Y : Matrix ρ ι F, alongDifference a b ψ (Y * g.1.matrix) * alongDifference a b ψ (Y * g'.1.matrix) := by
        refine Law.const_le_ex _ fun g' => Law.const_le_ex _ fun g => (idle.le_correlation hψ sub ne ha hb
          (mul_mem (inv_mem g.2) g'.2)).trans_eq ((mean_mul_unit g.1.isUnit_matrix _).symm.trans ?_)
        simp only [mul_matrix_mul, mul_inv_cancel_left]
    _ = _ := by simp only [Law.ex_comm _ (unif (Matrix ρ ι F)), Law.ex_mul_const, Law.ex_const_mul, sym, sq]

/-! ## Resampling marked columns -/

variable (F) in
/-- The unit vectors at the columns in `I`, as rows. -/
def unitRows (I : Finset ι) : Matrix I ι F := (1 : Matrix ι ι F).submatrix (↑) id

omit [Fintype F] in
theorem unitRows_mul_matrix (sub : I ⊆ B) : ∀ g ∈ fixing F B, unitRows F I * g.matrix = unitRows F I := fun g hg => by
  ext i j
  obtain ⟨stays, one⟩ := hg i (sub i.2)
  rw [mul_matrix_apply]
  by_cases same : j = i
  · simp [same, stays, one]
  · simp [unitRows, Matrix.one_apply, eq_comm (a := i.1), same, g.perm.injective.eq_iff' stays]

/-- The mean of `ψ` after the columns in `I` have been drawn afresh. -/
def forget (I : Finset ι) (ψ : Matrix ρ ι F → ℝ) (Y : Matrix ρ ι F) : ℝ := 𝔼 D : Matrix ρ I F, ψ (Y + D * unitRows F I)

theorem ignores_forget (I : Finset ι) (ψ : Matrix ρ ι F → ℝ) : Ignores (forget I ψ) I := .of_eq fun Y Y' same => by
  have difference : (Y' - Y).submatrix id Subtype.val * unitRows F I = Y' - Y := by
    ext r j
    refine (Finset.sum_coe_sort I fun i => (Y' - Y) r i * if i = j then 1 else 0).trans ?_
    by_cases hj : j ∈ I <;> simp [hj, same]
  refine Eq.trans (Law.ex_congr _ fun D => ?_)
    (mean_add_left ((Y' - Y).submatrix id Subtype.val) fun D => ψ (Y + D * unitRows F I))
  rw [Matrix.add_mul, difference, ← add_assoc, add_sub_cancel]

theorem mean_forget (I : Finset ι) (ψ : Matrix ρ ι F → ℝ) : 𝔼 Y, forget I ψ Y = 𝔼 Y, ψ Y :=
  (Law.ex_comm ..).trans (by simp only [mean_add_right _ ψ, Law.ex_const])

namespace Machine.Invariant
variable [Bits F] [DecidableEq ρ] {M : Machine F} [M.Fits ρ] [M.Fits ι] {s : ℝ}

protected theorem forget (hψ : M.Invariant ψ B s) (sub : I ⊆ B) : M.Invariant (forget I ψ) B (s + 1) where
  estimates := .ex _ fun _ => hψ.estimates.translate _
  rows S Y hS := by
    rw [forget, ← mean_unit_mul hS]
    exact Law.ex_congr _ fun D => by rw [Matrix.mul_assoc, ← Matrix.mul_add, hψ.rows S _ hS]
  marked g hg Y := Law.ex_congr _ fun D => by
    rw [← hψ.marked g hg (Y + _), Matrix.add_mul, Matrix.mul_assoc, unitRows_mul_matrix sub g hg]

protected theorem alongDifference (hψ : M.Invariant ψ B s) (ha : a ∈ B) (hb : b ∈ B) :
    M.Invariant (alongDifference a b ψ) B (s + 1) where
  estimates := .ex _ fun v => (hψ.estimates.mul_right (1 + vecMulVec (Pi.single a 1 - Pi.single b 1) v)).congr fun Y => by
    rw [Matrix.mul_add, Matrix.mul_one, mul_vecMulVec, mulVec_sub, mulVec_single_one, mulVec_single_one]
  rows S Y hS := Law.ex_congr _ fun v => by
    rw [← hψ.rows S (Y + _) hS, Matrix.mul_add, mul_vecMulVec, mulVec_sub]
    rfl
  marked := hψ.marked.alongDifference ha hb

/-- An invariant that ignores `2m` of its marked columns gives one with `m` fewer marked columns, at the price of `m` steps. -/
theorem exists_fewer_marks (hψ : M.Invariant ψ B s) (idle : Ignores ψ I) (sub : I ⊆ B) {m : ℕ} (many : 2 * m ≤ I.card) (D : ℕ) :
    ∃ (y : Matrix ρ ι F → ℝ) (B' : Finset ι),
      M.Invariant y B' (s + 2 * m) ∧ B'.card + m ≤ B.card ∧ Var (T (m + D) ψ) ≤ Var (T D y) := by
  induction m generalizing ψ I B s with
  | zero => exact ⟨ψ, B, hψ.mono (by simp), le_rfl, by rw [zero_add]⟩
  | succ m ih =>
    obtain ⟨b, hb, a, ha, ne⟩ := Finset.one_lt_card.1 (show 1 < I.card by omega)
    have sub' : (I.erase b).erase a ⊆ B.erase b := (Finset.erase_subset _ _).trans (Finset.erase_subset_erase b sub)
    have idle' : Ignores (sym (B.erase b) (alongDifference a b ψ)) ((I.erase b).erase a) := .of_eq fun Y Y' same => by
      refine Law.ex_congr _ fun g => ?_
      have moved (j) (hj : j ∉ (I.erase b).erase a) (r) : (Y' * g.1.matrix) r j = (Y * g.1.matrix) r j := by
        rw [mul_matrix_apply, mul_matrix_apply, same _ fun h => hj (by rwa [g.1.perm.injective (g.2 _ (sub' h)).1] at h)]
      refine Law.ex_congr _ fun v => idle.eq _ _ fun j hj r => ?_
      simp only [Matrix.add_apply, vecMulVec_apply, Pi.sub_apply, col_apply, moved a (by simp), moved b (by simp),
        moved j (by simp [hj])]
    have := Finset.card_erase_add_one (sub hb)
    have := Finset.card_erase_add_one hb
    have := Finset.card_erase_add_one (Finset.mem_erase.2 ⟨ne.symm, ha⟩)
    obtain ⟨y, B', hy, fewer, variance⟩ := ih ((hψ.alongDifference (sub ha) (sub hb)).sym (B.erase b)) idle' sub' (by omega)
    refine ⟨y, B', hy.mono (by push_cast; linarith), by omega, le_trans ?_ variance⟩
    rw [T_sym, idle.T_alongDifference ha hb, show m + 1 + D = 1 + (m + D) by omega, T_add]
    exact (idle.T _).variance_T_le_sym (hψ.marked.T _) sub ne ha hb

end Machine.Invariant

end SearchToDecision
