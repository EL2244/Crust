import ThresholdCircuits.Linear.Cell
import ThresholdCircuits.Linear.Circuit
import ThresholdCircuits.Explicit.Moves

/-!
# A grid of cells

A grid has `k` rows and `k` columns, and `N` copies of the crossing in each cell. It computes bare wires. The number of
wires grows like `k`, and the number of crossings like `k ^ 2`. The error falls with each crossing, so a fine grid has
any precision that is linear in the number of wires.
-/

noncomputable section

namespace ThresholdCircuits.Crossing

open Finset

variable (X : Crossing) {k N : ℕ}

/-- A wire of the grid: its row or column, its bit, and its copy. -/
abbrev Wire (k N : ℕ) : Type := (Fin k × X.Bit) × Fin N

/-- The segment of a wire that enters the cell `c`, or that leaves it. -/
def segment (leaves : Bool) (c : Fin k × Fin k) : Fin N × X.Bit → X.Wire k N × Fin (k + 1)
  | (n, .inl i) => (((c.2, .inl i), n), bif leaves then c.1.succ else c.1.castSucc)
  | (n, .inr i) => (((c.1, .inr i), n), bif leaves then c.2.succ else c.2.castSucc)

/-- The first and the last segment of a wire. -/
def endSegment : X.Wire k N ⊕ X.Wire k N → X.Wire k N × Fin (k + 1) := Sum.elim (·, 0) (·, .last k)

/-- The grid, with a hole for each cell. -/
def grid (k N : ℕ) : Holes (Fin k × Fin k) (Fin N → X.Bit → Bool) (X.Wire k N ⊕ X.Wire k N → Bool)
    (X.Wire k N × Fin (k + 1) → Bool) where
  weight x u := if ∀ e, x e = u (X.endSegment e) then 1 else 0
  row c u n i := u (X.segment true c (n, i))
  column c u n i := u (X.segment false c (n, i))

/-- With crossings in all cells, the grid computes the bare wires. -/
theorem fill_one : (X.grid k N).fill (fun _ r c => if r = c then 1 else 0) = wireTensor (X.Wire k N) := by
  funext x
  refine (Fintype.sum_eq_single (fun s => x (.inl s.1)) fun u hu => by_contra fun ne => hu (funext ?_)).trans ?_
  · have ends := (ite_ne_right_iff.1 (left_ne_zero_of_mul ne)).1
    have cells (c) := (ite_ne_right_iff.1 (prod_ne_zero_iff.1 (right_ne_zero_of_mul ne) c (mem_univ _))).1
    rintro ⟨⟨⟨l, i⟩, n⟩, t⟩
    induction t using Fin.induction with
    | zero => exact (ends (.inl _)).symm
    | succ t ih =>
      rcases i with i | i
      exacts [(congrFun₂ (cells (t, l)) n (.inl i)).trans ih, (congrFun₂ (cells (l, t)) n (.inr i)).trans ih]
  · rw [prod_eq_one fun c _ => by exact ite_eq_left (funext₂ fun n i => by cases i <;> rfl), mul_one]
    exact if_congr ⟨fun h w => (h (.inr w)).symm, fun h => Sum.rec (fun _ => rfl) fun w => (h w).symm⟩ rfl rfl

/-- The cells can be applied in the order of the sums of their coordinates. -/
theorem isAcyclic : IsAcyclic (X.segment (k := k) (N := N) false) (X.segment true) fun c => c.1 + c.2 := by
  constructor <;> rintro ⟨_, _⟩ ⟨_, _⟩ ⟨_, _ | _⟩ ⟨_, _ | _⟩ <;> simp [segment, Fin.ext_iff] <;> omega

/-- The grid respects operator norms, up to the number of its inputs. -/
theorem grid_bounded : (X.grid k N).Bounded (2 ^ Fintype.card (X.Wire k N)) := by
  intro M x
  let input (u : X.Wire k N × Fin (k + 1) → Bool) : ℝ := if ∀ w, x (.inl w) = u (w, 0) then 1 else 0
  let output (u : X.Wire k N × Fin (k + 1) → Bool) : ℝ := if ∀ w, x (.inr w) = u (w, .last k) then 1 else 0
  have unwritten (w : X.Wire k N) (c) : ¬∃ i, X.segment true c i = (w, 0) := by
    rintro ⟨⟨_, _ | _⟩, e⟩ <;> exact Fin.succ_ne_zero _ (congrArg Prod.snd e)
  have unread (w : X.Wire k N) (c) : ¬∃ i, X.segment false c i = (w, .last k) := by
    rintro ⟨⟨_, _ | _⟩, e⟩ <;> exact (Fin.castSucc_lt_last _).ne (congrArg Prod.snd e)
  have unit (p : (X.Wire k N × Fin (k + 1) → Bool) → Prop) [DecidablePred p] :
      ∑ u, (if p u then 1 else 0 : ℝ) ^ 2 ≤ 2 ^ Fintype.card (X.Wire k N × Fin (k + 1)) :=
    (sum_le_sum (g := fun _ => 1) fun u _ => by split_ifs <;> simp).trans (by simp)
  have circuit := X.isAcyclic.sq_le (fun c => (Matrix.of (M c)).submatrix (Equiv.curry ..) (Equiv.curry ..)) univ
    (f := input) (H := output) (fun u u' h => by simp only [input, fun w => h _ (unwritten w)])
    fun u u' h => by simp only [output, fun w => h _ fun c _ => unread w c]
  replace circuit := circuit.trans (mul_le_mul (mul_le_mul_of_nonneg_left (unit _) (sq_nonneg _)) (unit _)
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  simp only [Matrix.opNorm_submatrix_equiv] at circuit
  rw [mul_assoc (_ ^ 2), ← sq, ← mul_pow] at circuit
  refine le_of_mul_le_mul_left (a := (2 ^ Fintype.card (Fin N × X.Bit)) ^ #(univ : Finset (Fin k × Fin k)))
    (le_of_eq_of_le ?_ ((abs_le_of_sq_le_sq circuit (by positivity)).trans_eq ?_)) (by positivity)
  · rw [abs_mul, abs_of_pos (a := _ ^ _) (by positivity)]
    refine congrArg (_ * |·|) (sum_congr rfl fun u _ => ?_)
    rw [mul_right_comm, ite_zero_mul_ite_zero]
    exact congrArg (· * _) (by simp [grid, endSegment, -Prod.forall])
  · simp only [card_univ, Fintype.card_prod, Fintype.card_fin]
    ring

/-- **A fine grid has high precision.** Split the cells of `M` grids at once. The slacks are small only in total. -/
theorem splits_grids {count K : ℕ} {Good} (M : ℕ) (fine : 3 * (Fintype.card X.Bit + K) ≤ k)
    (splits : Splits (α := Fin N → X.Bit → Bool) (fun r c => if r = c then 1 else 0) ((3 / 4) ^ N) count Good) :
    Near (2 ^ (K * (M * k * N)))⁻¹ (wireTensor (X.Wire k N × Fin M)) (count ^ (M * (k * k))) fun F =>
      ∃ (slack : Fin M × _ → ℝ) (G : Fin M × _ → _), (∀ g, Good (slack g) (G g)) ∧ ∑ g, slack g ≤ 0 ∧
        F = fun x => ∏ i, (X.grid k N).fill (fun c => G (i, c)) fun e => x (Sum.map (·, i) (·, i) e) := by
  let _ : Fintype (X.Wire k N × Fin (k + 1) → Bool) := inferInstance
  have near := splits _ _ _ _ _ (by positivity) ((X.grid_bounded (k := k)).copies M)
  have bare : wireTensor (X.Wire k N × Fin M) = fun x =>
      ((X.grid k N).copies (Fin M)).fill (fun _ r c => if r = c then 1 else 0) fun i e => x (e.map (·, i) (·, i)) := by
    simp only [Holes.fill_copies, X.fill_one, ← wireTensor_prod]
  simp only [Fintype.card_prod, Fintype.card_fin] at near
  rw [bare]
  refine (near.mono ?_ le_rfl fun _ => id).comp _ ?_
  · have cells : ((3 / 4 : ℝ) ^ N) ^ (M * (k * k)) ≤ (2 ^ ((Fintype.card X.Bit + K) * (M * k * N)))⁻¹ :=
      calc _ ≤ ((3 / 4 : ℝ) ^ 3) ^ ((Fintype.card X.Bit + K) * (M * k * N)) := by
            rw [← pow_mul, ← pow_mul]
            exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
              (by linarith only [Nat.mul_le_mul_right (M * k * N) fine])
        _ ≤ _ := by rw [← inv_pow]; exact pow_le_pow_left₀ (by positivity) (by norm_num) _
    exact (mul_le_mul_of_nonneg_left cells (by positivity)).trans (mul_inv_pow_le (pow_mul ..).ge (le_of_eq (by ring)))
  · rintro _ ⟨slack, G, good, total, rfl⟩
    exact ⟨slack, G, good, total, funext fun x => Holes.fill_copies ..⟩

end ThresholdCircuits.Crossing
