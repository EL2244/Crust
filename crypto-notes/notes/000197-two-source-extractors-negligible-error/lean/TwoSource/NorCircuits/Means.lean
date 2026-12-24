import TwoSource.NorCircuits.Estimates

/-!
# The bad inputs have little say (Section 8.2)

Each good node `v` lies between two functions `v⁻` and `v⁺` of the good inputs. If these inputs were independent, both
would have a mean close to `p`, except that an exceptional child forces `v⁻` to 0. That costs the parent of `v` only
one of its `W` children.

The paper introduces a second probability space, with independent inputs. Here the means in that space are simply
defined by their recursion.
-/

noncomputable section

namespace TwoSource.NorCircuit

open Finset Real Classical

variable {V Ω : Type} (C : NorCircuit V Ω)

/-- The children of a gate that are not exceptional. -/
def regular (i : ℕ) (v : V) : Finset V := {c ∈ C.children i v | ¬C.Exceptional i c}

/-- The upper bound `v⁺` (for `true`) and the lower bound `v⁻` (for `false`) on a node. An exceptional child counts
as 0 in the first and as 1 in the second. -/
def bound : ℕ → Bool → V → Ω → Prop
  | 0, _, v, ω => C.value 0 v ω
  | i + 1, upper, v, ω => (upper ∨ C.Intact (i + 1) v) ∧ ∀ c ∈ C.regular i v, ¬bound i (!upper) c ω

/-- The probability that these bounds would have if the good inputs were independent, with mean `p`. -/
def mean (p : ℝ) : ℕ → Bool → V → ℝ
  | 0, _, _ => p
  | i + 1, upper, v => if upper ∨ C.Intact (i + 1) v then ∏ c ∈ C.regular i v, (1 - mean p i (!upper) c) else 0

variable {C} {i : ℕ} {v v' c : V} {μ : Law Ω} {P : Parameters}

theorem mem_regular : c ∈ C.regular i v ↔ c ∈ C.children i v ∧ ¬C.Exceptional i c := mem_filter

theorem good_of_not_exceptional (h : ¬C.Exceptional i c) : c ∈ C.good i := not_not.1 (not_or.1 h).1

theorem Intact.regular_eq (h : C.Intact (i + 1) v) : C.regular i v = C.children i v := filter_true_of_mem h

/-- The step behind **Lemma 8.3**: two gates have no regular child in common. -/
theorem eq_of_mem_regular (hv : v ∈ C.good (i + 1)) (hv' : v' ∈ C.good (i + 1)) (hc : c ∈ C.regular i v)
    (hc' : c ∈ C.regular i v') : v = v' :=
  by_contra fun ne => (mem_regular.1 hc).2 (.inr ⟨v, hv, v', hv', ne, (mem_regular.1 hc).1, (mem_regular.1 hc').1⟩)

/-- `v⁻ ≤ v ≤ v⁺`. -/
theorem sandwich (hv : v ∈ C.good i) (ω : Ω) :
    (C.bound i false v ω → C.value i v ω) ∧ (C.value i v ω → C.bound i true v ω) := by
  induction i generalizing v with
  | zero => exact ⟨id, id⟩
  | succ i ih =>
    rw [C.nor i v hv]
    refine ⟨fun ⟨intact, zero⟩ c hc one => ?_, fun zero => ⟨.inl rfl, fun c hc one => ?_⟩⟩
    · have regular := intact.resolve_left (by simp) c hc
      exact zero c (mem_regular.2 ⟨hc, regular⟩) ((ih (good_of_not_exceptional regular)).2 one)
    · obtain ⟨hc, regular⟩ := mem_regular.1 hc
      exact zero c hc ((ih (good_of_not_exceptional regular)).1 one)

theorem mean_mem (C : NorCircuit V Ω) (P : Parameters) (i : ℕ) (χ : Bool) (v : V) :
    0 ≤ C.mean P.p i χ v ∧ C.mean P.p i χ v ≤ 1 := by
  induction i generalizing χ v with
  | zero => exact ⟨P.balanced.p_pos.le, P.p_le_half.trans (by norm_num)⟩
  | succ i ih =>
    have nonneg (c : V) (_ : c ∈ C.regular i v) := sub_nonneg.2 (ih (!χ) c).2
    rw [mean]
    split_ifs
    · exact ⟨prod_nonneg nonneg, prod_le_one₀ nonneg fun c _ => sub_le_self _ (ih _ c).1⟩
    · simp

/-! ## One gate

A relative error `η` in the means of the children becomes about `p W η` in the mean of the gate. -/

theorem Parameters.nor_le (P : Parameters) {A : Finset V} {m : V → ℝ} (few : #A ≤ P.W)
    (h : ∀ c ∈ A, (1 - P.η i) * P.p ≤ m c ∧ m c ≤ 1) :
    ∏ c ∈ A, (1 - m c) ≤ (1 - P.p) ^ #A * exp (P.η (i + 1) / 10) := by
  have half := P.p_le_half
  have pos := mul_pos (P.η_pos i) P.balanced.p_pos
  have few' : (#A : ℝ) ≤ P.W := by exact_mod_cast few
  calc _ ≤ ∏ _ ∈ A, ((1 - P.p) * (1 + 2 * (P.η i * P.p))) :=
        prod_le_prod₀ (fun c hc => sub_nonneg.2 (h c hc).2) fun c hc => by nlinarith [(h c hc).1]
    _ ≤ _ := by
      rw [prod_const, mul_pow, P.η_succ]
      refine mul_le_mul_of_nonneg_left ((one_add_pow_le_exp_mul (by linarith) _).trans (exp_le_exp.2 ?_))
        (pow_nonneg (by linarith) _)
      linarith [mul_le_mul_of_nonneg_right few' pos.le, mul_le_mul_of_nonneg_right P.few_ones (P.η_pos i).le]

theorem Parameters.le_nor (P : Parameters) (hi : i ≤ P.H) {A : Finset V} {m : V → ℝ} (few : #A ≤ P.W)
    (h : ∀ c ∈ A, m c ≤ (1 + P.η i) * P.p) : (1 - P.p) ^ #A * (1 - P.η (i + 1) / 10) ≤ ∏ c ∈ A, (1 - m c) := by
  have half := P.p_le_half
  have pos := mul_pos (P.η_pos i) P.balanced.p_pos
  have small := mul_le_of_le_one_left P.balanced.p_pos.le (P.η_le_one hi)
  have few' : (#A : ℝ) ≤ P.W := by exact_mod_cast few
  calc _ ≤ ∏ _ ∈ A, ((1 - P.p) * (1 - 2 * (P.η i * P.p))) := by
        rw [prod_const, mul_pow, P.η_succ]
        refine mul_le_mul_of_nonneg_left (le_trans ?_ (one_sub_mul_le_one_sub_pow (by linarith) _))
          (pow_nonneg (by linarith) _)
        linarith [mul_le_mul_of_nonneg_right few' pos.le, mul_le_mul_of_nonneg_right P.few_ones (P.η_pos i).le]
    _ ≤ _ := prod_le_prod₀ (fun _ _ => mul_nonneg (by linarith) (by linarith)) fun c hc => by nlinarith [h c hc]

/-- A gate that has lost `s ≤ W / t` of its children is hardly more likely to be 1. -/
theorem Parameters.lost_children (P : Parameters) (i : ℕ) {a s : ℕ} (kept : P.W ≤ a + s) (lost : P.t * s ≤ P.W) :
    (1 - P.p) ^ a ≤ P.p * exp (P.η (i + 1) / 5) := by
  have pos := P.balanced.p_pos
  have half := P.p_le_half
  have hs : (s : ℝ) ≤ P.W * P.η i := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (P.le_η i) P.W.cast_nonneg)
    rw [mul_one_div, le_div_iff₀' P.t_pos]
    exact_mod_cast lost
  have key : (1 - P.p) ^ a * exp (-(2 * s * P.p)) ≤ exp (P.η i) * P.p :=
    calc _ ≤ (1 - P.p) ^ a * (1 - P.p) ^ s :=
          mul_le_mul_of_nonneg_left (exp_neg_two_mul_le_one_sub_pow pos.le half s) (pow_nonneg (by linarith) _)
      _ ≤ (1 - P.p) ^ P.W := by rw [← pow_add]; exact pow_le_pow_of_le_one (by linarith) (by linarith) kept
      _ ≤ _ := P.balanced.gate_le.trans
        (mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (P.η i), P.le_η i]) pos.le)
  refine le_of_mul_le_mul_right (key.trans ?_) (exp_pos _)
  rw [mul_assoc P.p, ← exp_add, mul_comm]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) pos.le
  linarith [P.η_le_succ i, P.η_succ i, P.η_pos i, mul_le_mul_of_nonneg_right hs pos.le,
    mul_le_mul_of_nonneg_right P.few_ones (P.η_pos i).le]

/-! ## All the layers -/

/-- **Lemma 8.4(a).** Below the outputs no mean is much above `p`, and only an exceptional child can take one much
below `p`. -/
theorem Admissible.mean_near (h : C.Admissible μ P) (hi : i < P.H) (hv : v ∈ C.good i) (χ : Bool) :
    C.mean P.p i χ v ≤ (1 + P.η i) * P.p ∧ (C.Intact i v → (1 - P.η i) * P.p ≤ C.mean P.p i χ v) := by
  have pos := P.balanced.p_pos
  induction i generalizing v χ with
  | zero => rw [mean]; constructor <;> intros <;> linarith [mul_pos (P.η_pos 0) pos]
  | succ i ih =>
    have card := h.card_gate i hi v hv
    have η_pos := P.η_pos (i + 1)
    have η_le := P.η_le_one hi.le
    rw [mean]
    refine ⟨?_, fun intact => ?_⟩
    · split_ifs
      swap; · positivity
      obtain ⟨S, few, clean⟩ := h.few_exceptional i hi v hv
      replace clean c (hc : c ∈ C.children i v \ S) := clean c (mem_sdiff.1 hc).1 (mem_sdiff.1 hc).2
      calc _ ≤ ∏ c ∈ C.children i v \ S, (1 - C.mean P.p i (!χ) c) :=
            prod_le_prod_of_subset_of_le_one₀ (fun c hc => mem_regular.2 ⟨(mem_sdiff.1 hc).1, (clean c hc).1⟩)
              (fun c _ => sub_nonneg.2 (C.mean_mem P ..).2) fun c _ _ => sub_le_self _ (C.mean_mem P ..).1
        _ ≤ (1 - P.p) ^ #(C.children i v \ S) * exp (P.η (i + 1) / 10) :=
            P.nor_le (card ▸ card_le_card sdiff_subset) fun c hc =>
              ⟨(ih (by omega) (good_of_not_exceptional (clean c hc).1) _).2 (clean c hc).2, (C.mean_mem P ..).2⟩
        _ ≤ P.p * exp (P.η (i + 1) / 5) * exp (P.η (i + 1) / 10) :=
            mul_le_mul_of_nonneg_right (P.lost_children i (card ▸ card_le_card_sdiff_add_card) few) (exp_pos _).le
        _ ≤ _ := by
            rw [mul_assoc, ← exp_add, mul_comm]
            exact mul_le_mul_of_nonneg_right
              ((exp_le_one_add_two_mul (by linarith) (by linarith)).trans (by linarith)) pos.le
    · rw [ite_eq_left (.inr intact), intact.regular_eq]
      refine le_trans ?_ (P.le_nor (i := i) (by omega) card.le fun c hc =>
        (ih (by omega) (good_of_not_exceptional (intact c hc)) _).1)
      rw [card]
      nlinarith [P.balanced.gate_ge]

/-- **Lemma 8.4(b).** An output with clean children is almost fair, whatever the bad inputs do. -/
theorem Admissible.mean_output (h : C.Admissible μ P) (hv : v ∈ C.good P.H)
    (clean : ∀ c ∈ C.children (P.H - 1) v, C.Clean (P.H - 1) c) (χ : Bool) :
    |C.mean P.p P.H χ v - 1 / 2| ≤ P.η P.H / 4 := by
  obtain ⟨i, hi⟩ : ∃ i, P.H = i + 1 := ⟨P.H - 1, by have := P.H_pos; omega⟩
  have η_le := P.η_le_one hi.ge
  have η_pos := P.η_pos (i + 1)
  rw [hi] at hv clean ⊢
  rw [Nat.add_sub_cancel] at clean
  have card := h.card_output i hi.symm v hv
  have intact : C.Intact (i + 1) v := fun c hc => (clean c hc).1
  have near c hc := h.mean_near (i := i) (by omega) (good_of_not_exceptional (intact c hc)) (!χ)
  have upper := P.nor_le (card ▸ P.balanced.fanIn_le) fun c hc => ⟨(near c hc).2 (clean c hc).2, (C.mean_mem P ..).2⟩
  have lower := P.le_nor (by omega) (card ▸ P.balanced.fanIn_le) fun c hc => (near c hc).1
  rw [card] at upper lower
  rw [mean, ite_eq_left (.inr intact), intact.regular_eq, abs_le]
  constructor
  · linarith [P.balanced.output_ge, P.balanced.p_le, P.le_η i, P.η_le_succ i,
      mul_le_mul_of_nonneg_right P.balanced.output_le η_pos.le]
  · linarith [mul_le_mul_of_nonneg_right P.balanced.output_le (exp_pos (P.η (i + 1) / 10)).le,
      exp_le_one_add_two_mul (x := P.η (i + 1) / 10) (by linarith) (by linarith)]

end TwoSource.NorCircuit
