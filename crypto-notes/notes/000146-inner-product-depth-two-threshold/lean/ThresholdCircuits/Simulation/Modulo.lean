import ThresholdCircuits.Simulation.Program

/-!
# The value of a program, modulo 1

The paper's machine outputs powers of 2. A formula writes its numbers in unary, so our program asks for them instead. We
weight its value on the common input `X` by `2 ^ (H - X)`, where `H` is the middle of the range of `X`, and add up. A
branch can then supply any power of 2 in this range by testing `X`. In particular, one branch can add one half.
-/

noncomputable section

namespace ThresholdCircuits.Simulation

open Finset
open Nat (ofBits)

variable {F : Frame} {Branch Test : Type} [Fintype Branch] [Fintype Test] {w : ℕ}

/-- The weighted sum of the values of `f`. -/
def weighted (H : ℕ) (f : Bits w → ℝ) : ℝ := ∑ X, 2 ^ (H - ofBits X : ℤ) * f X

/-- The weight that the labels `d` get when the memory holds `X`, from all inputs `X'` on which they pass. -/
def Run.weight (r : Run F Test) (H : ℕ) (X : Bits F.w) (d : F.V → r.Label) : ℝ :=
  ∑ X', if r.Passes X X' d then 2 ^ (H - ofBits X' - (F.reserved Test + r.written d : ℕ) : ℤ) else 0

/-- What a branch adds to the weighted sum of the program's values. -/
def Run.total (r : Run F Test) (H : ℕ) (ξ : F.Top → F.Own → Bool) : ℝ :=
  ∑ X, ∑ x : F.V → Tile r.Label F.Gen (Bits F.N) F.B, r.weight H X (fun v => (x v).1) * tileValue F.act (r.tile ξ X) x

theorem weighted_value (run : Branch → Run F Test) {Z : ℕ} (time : ℕ → ℕ) (small : ∀ b l k, |(run b).stat l k| ≤ Z)
    (room : Fintype.card F.V * (2 * Z) < 2 ^ F.w) (H : ℕ) (ξ : F.Top → F.Own → Bool) :
    weighted H ((program run Z time).value ξ) = ∑ b, (run b).total H ξ := by
  have value (X' : Bits F.w) : (program run Z time).value ξ X' = ∑ b, ∑ d : F.V → (run b).Label, _ :=
    sum_congr rfl fun b _ => sum_congr rfl fun d _ => term_eq run time small room ξ X' b d
  simp only [weighted, value, mul_sum]
  refine sum_comm.trans (sum_congr rfl fun b _ => sum_comm.trans (.trans ?_ sum_comm))
  rw [← (Equiv.arrowProdEquivProdArrow ..).symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun d _ => .trans ?_ sum_comm
  simp only [Int.cast_sum, sum_div, mul_sum]
  refine sum_comm.trans (sum_congr rfl fun X _ => .trans ?_ (mul_sum _ _ ((run b).weight H X d)))
  rw [Run.weight, sum_mul]
  refine sum_congr rfl fun X' _ => ?_
  split_ifs
  · rw [Int.cast_sum, zpow_sub₀ two_ne_zero (_ - _), zpow_natCast, ← mul_div_assoc, div_mul_eq_mul_div]
    rfl
  · simp

/-- A sum over the words that stand for a given integer. -/
theorem sum_word (a : ℤ) {p : Bits w → Prop} [DecidablePred p] (hp : ∀ X, p X ↔ ofBits X = a) (f : ℤ → ℝ) :
    ∑ X, (if p X then f (ofBits X) else 0) = if 0 ≤ a ∧ a < (2 ^ w : ℕ) then f a else 0 := by
  split_ifs with h
  · lift a to ℕ using h.1
    obtain ⟨X, hX, unique⟩ := existsUnique_word (Nat.cast_lt.1 h.2)
    rw [Fintype.sum_eq_single X fun Y ne => by exact ite_eq_right fun h => ne (unique Y (Nat.cast_injective ((hp Y).1 h))),
      ite_eq_left ((hp X).2 (congrArg _ hX)), show ofBits X = a from hX]
  · exact sum_eq_zero fun X _ => ite_eq_right fun e =>
      h ((hp X).1 e ▸ ⟨by positivity, Nat.cast_lt.2 (Nat.ofBits_lt_two_pow X)⟩)

/-- A branch whose only term has empty strings, and which tests only that its input is `X₀`. -/
def constantRun (F : Frame) (Test : Type) (X₀ : ℤ) : Run F (Test ⊕ Bool) where
  Label := Unit
  child _ _ := Classical.arbitrary _
  place _ _ := false
  entry _ _ s := if ∀ k, (s k).length = 0 then 1 else 0
  length _ := 0
  degree _ := F.N
  length_le _ := Nat.zero_le _
  short _ _ _ h k := ((ite_ne_right_iff.1 h).1 k).le
  stat _ _ := 0
  least := Sum.elim 0 fun b => bif b then X₀ else -X₀
  inner := 0
  outer := Sum.elim 0 fun b => bif b then 1 else -1

omit [Fintype Test] in
theorem sum_constantRun (X₀ : ℤ) (ξ : F.Top → F.Own → Bool) (X : Bits F.w) :
    ∑ x : F.V → Tile _ F.Gen (Bits F.N) F.B, tileValue F.act ((constantRun F Test X₀).tile ξ X) x = 1 := by
  refine (Fintype.sum_eq_single (fun _ => ((), fun _ => ⟨[], Nat.zero_le _⟩)) fun x ne => ?_).trans ?_
  · refine by_contra fun h => ne (funext fun v => Prod.ext rfl (funext fun k => Subtype.ext ?_))
    exact List.eq_nil_of_length_eq_zero ((ite_ne_right_iff.1 (entry_ne_zero h v)).1 k)
  · exact (ite_eq_left fun _ _ => rfl).trans (prod_eq_one fun _ _ => ite_eq_left fun _ => rfl)

/-- **A branch can add one half.** -/
theorem exists_half {H : ℕ} (middle : 2 * H = 2 ^ F.w)
    (room : F.reserved (Test ⊕ Bool) + F.N * (Fintype.card F.Gen * Fintype.card F.V) + 2 ≤ H) :
    ∃ X₀, ∀ ξ, (constantRun F Test X₀).total H ξ = 1 / 2 := by
  have : F.w ≤ F.reserved (Test ⊕ Bool) := le_self_add
  obtain ⟨W, hW⟩ : ∃ W, F.N * (Fintype.card F.Gen * Fintype.card F.V) = W := ⟨_, rfl⟩
  obtain ⟨X₀, hX₀⟩ : ∃ X₀ : ℤ, X₀ = H + F.w + 1 - (F.reserved (Test ⊕ Bool) + W : ℕ) := ⟨_, rfl⟩
  have weight (X : Bits F.w) (d : _) : (constantRun F Test X₀).weight H X d = 2 ^ (-(F.w + 1 : ℕ) : ℤ) := by
    rw [Run.weight, show (constantRun F Test X₀).written d = W by simp [Run.written, constantRun, hW],
      sum_word X₀ (fun X' => by simp [Run.Passes, constantRun]; omega) fun a => 2 ^ (H - a - _), ← middle,
      ite_eq_left (by omega)]
    congr 1; omega
  refine ⟨X₀, fun ξ => ?_⟩
  simp only [Run.total, weight, ← mul_sum, ← Int.cast_sum, sum_constantRun, zpow_neg, zpow_natCast]
  simp [pow_succ]

end ThresholdCircuits.Simulation
