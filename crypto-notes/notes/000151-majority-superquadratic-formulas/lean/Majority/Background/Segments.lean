import Majority.DecisionLists.Basic

/-!
# Cutting a formula into segments

Section 13.2. Above the subformulas of size at most l, a formula consists of paths from which such subformulas hang, and
of gates where the paths branch. We read the paths as decision lists, and cut them into segments of size at most 2l.
There are O(L / l) segments and branching gates.

We use this only through `le_of_segments`, which turns a bound for one segment into a bound for the formula. It bounds
four quantities: the second moment of the restricted size, the probability of leaving the class 𝒦, the measure Φ, and
the number of parity leaves.
-/

namespace Majority
open Complexity

variable {ι : Type}

/-- The sum of `w` over the l-maximal subformulas, which have size at most `l` while their parents are larger. -/
noncomputable def sumMaximal (l : ℝ) (w : DeMorganFormula ι → ℝ) : DeMorganFormula ι → ℝ
  | .and F G => if ((F.and G).size : ℝ) ≤ l then w (F.and G) else sumMaximal l w F + sumMaximal l w G
  | .or F G => if ((F.or G).size : ℝ) ≤ l then w (F.or G) else sumMaximal l w F + sumMaximal l w G
  | F => w F

section
variable {l l' : ℝ} {w w' : DeMorganFormula ι → ℝ} (F : DeMorganFormula ι)

theorem sumMaximal_of_size_le {F : DeMorganFormula ι} (h : (F.size : ℝ) ≤ l) : sumMaximal l w F = w F := by
  cases F <;> simp [sumMaximal, h]

theorem sumMaximal_mono (h : ∀ H, w H ≤ w' H) : sumMaximal l w F ≤ sumMaximal l w' F := by
  induction F <;> simp only [sumMaximal] <;> grind

theorem sumMaximal_add : sumMaximal l (fun H => w H + w' H) F = sumMaximal l w F + sumMaximal l w' F := by
  induction F <;> simp only [sumMaximal] <;> grind

theorem sumMaximal_sub : sumMaximal l (fun H => w H - w' H) F = sumMaximal l w F - sumMaximal l w' F := by
  induction F <;> simp only [sumMaximal] <;> grind

theorem sumMaximal_const_mul (c : ℝ) : sumMaximal l (fun H => c * w H) F = c * sumMaximal l w F := by
  induction F <;> simp only [sumMaximal] <;> grind

theorem sumMaximal_size : sumMaximal l (fun H => H.size) F = F.size := by
  induction F <;> simp [sumMaximal, DeMorganFormula.size, *]

theorem sumMaximal_sumMaximal (h : l ≤ l') : sumMaximal l' (fun H => sumMaximal l w H) F = sumMaximal l w F := by
  induction F with
  | const | lit => rfl
  | and F G hF hG | or F G hF hG =>
    rw [sumMaximal, hF, hG]
    split_ifs with small
    · rfl
    · rw [sumMaximal, ite_eq_right fun e => small (e.trans h)]

/-- Induction from the l-maximal subformulas upwards. A larger subformula has a light child `T` and a heavy child
`U`. -/
private theorem heavy_induction (hl : 1 ≤ l) (w : DeMorganFormula ι → ℝ) {P : DeMorganFormula ι → Prop}
    (small : ∀ F : DeMorganFormula ι, (F.size : ℝ) ≤ l → P F)
    (large : ∀ (F T U : DeMorganFormula ι) c, l < F.size → (T.size : ℝ) ≤ U.size → (F.size : ℝ) = T.size + U.size →
      F.eval = gate c T.eval U.eval → sumMaximal l w F = sumMaximal l w T + sumMaximal l w U → P T → P U → P F)
    (F : DeMorganFormula ι) : P F := by
  have either (F T U : DeMorganFormula ι) c (big : l < F.size) (size : (F.size : ℝ) = T.size + U.size)
      (eval : F.eval = gate c T.eval U.eval) (sum : sumMaximal l w F = sumMaximal l w T + sumMaximal l w U)
      (hT : P T) (hU : P U) : P F := by
    rcases le_total (T.size : ℝ) U.size with h | h
    · exact large F T U c big h size eval sum hT hU
    · exact large F U T c big h (by linarith) (eval.trans (gate_comm ..)) (by linarith) hU hT
  induction F with
  | const b => exact small _ (by simpa [DeMorganFormula.size] using zero_le_one.trans hl)
  | lit i b => exact small _ (by simpa [DeMorganFormula.size] using hl)
  | and T U hT hU =>
    exact (le_or_gt _ l).elim (small _) fun big =>
      either _ T U false big (Nat.cast_add ..) (gate_false ..).symm (by rw [sumMaximal, ite_eq_right big.not_ge]) hT hU
  | or T U hT hU =>
    exact (le_or_gt _ l).elim (small _) fun big =>
      either _ T U true big (Nat.cast_add ..) (gate_true ..).symm (by rw [sumMaximal, ite_eq_right big.not_ge]) hT hU

end

/-- A subformula that hangs from a gate of a path. The label is 1 for an OR gate and 0 for an AND gate. -/
structure Member (ι : Type) where
  label : Bool
  formula : DeMorganFormula ι

/-- The test fires when the member decides its gate. -/
def Member.test (m : Member ι) : BoolFn ι := fun x => m.formula.eval x == m.label

theorem Member.L_test_le [Fintype ι] [DecidableEq ι] (m : Member ι) : (L m.test : ℝ) ≤ m.formula.size :=
  (isMeasure_L.beq _ _).trans_le (Nat.cast_le.2 (L_le_size _))

/-- The function computed by a path with the members `ms`, from the top down, and with `f` at its lower end. -/
abbrev path (ms : List (Member ι)) (f : BoolFn ι) : BoolFn ι := decisionList Member.test Member.label ms f

theorem path_cons (m : Member ι) (ms : List (Member ι)) (f : BoolFn ι) :
    path (m :: ms) f = gate m.label m.formula.eval (path ms f) := by
  rw [path, decisionList_cons]
  exact congrArg (gate _ · _) (funext fun x => by unfold Member.test; cases m.formula.eval x <;> cases m.label <;> rfl)

/-- Suppose that a gate adds at most `B` to the quantity `G`, and that a segment adds at most `B` and the weights `w` of
its members. Then `G` of a large formula is at most the weight of its maximal subformulas and `B` for every `l / 8`
leaves. -/
theorem le_of_segments {G : BoolFn ι → ℝ} {w : DeMorganFormula ι → ℝ} {l B : ℝ} (hl : 1 ≤ l)
    (zero : G (fun _ => false) ≤ 0)
    (branch : ∀ c f g, G (gate c f g) ≤ G f + G g + B)
    (segment : ∀ ms f, (∀ m ∈ ms, (m.formula.size : ℝ) ≤ l) → ∑ₗ m ∈ ms, m.formula.size ≤ 2 * l →
      G (path ms f) ≤ G f + ∑ₗ m ∈ ms, w m.formula + B)
    {F : DeMorganFormula ι} (hF : l < F.size) : G F.eval ≤ sumMaximal l w F + 8 * (B / l) * F.size := by
  have hB : 0 ≤ B := by simpa [decisionList] using segment [] F.eval (by simp) (by simp; linarith)
  obtain ⟨b, hb, rfl⟩ : ∃ b, 0 ≤ b ∧ B = b * l := ⟨B / l, by positivity, by field_simp⟩
  rw [mul_div_cancel_right₀ _ (by positivity)]
  -- We walk down from the root, and `ms` is the part of the current segment that we have passed.
  suffices walk : ∀ F : DeMorganFormula ι, l / 2 < F.size → ∀ ms, (∀ m ∈ ms, (m.formula.size : ℝ) ≤ l) →
      ∑ₗ m ∈ ms, m.formula.size ≤ l → G (path ms F.eval) + 2 * (b * l) ≤
        ∑ₗ m ∈ ms, w m.formula + sumMaximal l w F + 8 * b * (∑ₗ m ∈ ms, m.formula.size + F.size) by
    have h := walk F (by linarith) [] (by simp) (by simp; linarith)
    simp only [path, decisionList, List.map_nil, List.sum_nil] at h
    linarith
  intro F
  induction F using heavy_induction hl w with
  | small F hF =>
    intro half ms members total
    have last := segment [⟨true, F⟩] (fun _ => false) (by simpa using hF) (by simp; linarith)
    rw [show path [⟨true, F⟩] (fun _ => false) = F.eval by simp [decisionList, Member.test]] at last
    have passed : 0 ≤ b * ∑ₗ m ∈ ms, m.formula.size := mul_nonneg hb (List.sum_nonneg (by simp))
    simp only [List.map_singleton, List.sum_singleton] at last
    rw [sumMaximal_of_size_le hF]
    linarith [segment ms F.eval members (by linarith), mul_le_mul_of_nonneg_left half.le hb]
  | large F T U c big light size eval sum hT hU =>
    intro _ ms members total
    have below := hU (by linarith) [] (by simp) (by simp; linarith)
    simp only [path, decisionList, List.map_nil, List.sum_nil] at below
    rw [eval, sum, size]
    rcases le_or_gt (T.size : ℝ) l with member | branching
    · -- The light child joins the segment, which ends here if it has become larger than l.
      have members' : ∀ m ∈ ms ++ [⟨c, T⟩], (m.formula.size : ℝ) ≤ l := by grind
      rw [sumMaximal_of_size_le member, show path ms (gate c T.eval U.eval) = path (ms ++ [⟨c, T⟩]) U.eval from
        ((decisionList_append ..).trans (congrArg _ (path_cons ⟨c, T⟩ [] _))).symm]
      rcases le_or_gt (∑ₗ m ∈ ms, m.formula.size + T.size) l with room | full
      · have h := hU (by linarith) _ members' (by simpa using room)
        simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] at h
        linarith
      · have h := segment _ U.eval members' (by simp; linarith)
        simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] at h
        linarith [mul_le_mul_of_nonneg_left full.le hb]
    · -- The path branches, so the segment ends.
      have other := hT (by linarith) [] (by simp) (by simp; linarith)
      simp only [path, decisionList, List.map_nil, List.sum_nil] at other
      have passed : 0 ≤ b * ∑ₗ m ∈ ms, m.formula.size := mul_nonneg hb (List.sum_nonneg (by simp))
      linarith [segment ms (gate c T.eval U.eval) members (by linarith), branch c T.eval U.eval]

end Majority
