import Shared.ProofSystems.LovaszSchrijver
import Shared.ProofSystems.Resolution.Simulation
import Shared.Algebra.MvPolynomial.Basic
/-!
# The Lovász–Schrijver systems are sound, and simulate resolution
-/
noncomputable section
namespace ProofSystems.LovaszSchrijver
open MvPolynomial Finset
variable {V : Type} {Φ : CNF V} {lines : List (MvPolynomial V ℝ)} {x : V → Bool}

theorem eval_literal (l : Literal V) : eval (cubePoint x) (literal l) = if x l.1 = l.2 then 1 else 0 := by
  obtain ⟨v, b⟩ := l
  cases b <;> cases h : x v <;> simp [literal, cubePoint, h]

theorem eval_literal_nonneg (l : Literal V) : 0 ≤ eval (cubePoint x) (literal l) := by
  rw [eval_literal]; split <;> norm_num

theorem totalDegree_literal (l : Literal V) : (literal l).totalDegree ≤ 1 := by
  unfold literal
  split
  · simp
  · exact (totalDegree_sub _ _).trans (by simp)

variable [DecidableEq V]

theorem InfersPlus.sound {ps : List (MvPolynomial V ℝ)} {f : MvPolynomial V ℝ} (h : InfersPlus Φ ps f) (hx : Φ.Holds x)
    (hps : ∀ p ∈ ps, 0 ≤ eval (cubePoint x) p) : 0 ≤ eval (cubePoint x) f := by
  cases h with
  | square _ => rw [map_pow]; exact sq_nonneg _
  | ls h =>
    cases h with
    | clause h =>
      obtain ⟨l, hl, h⟩ := hx _ h
      rw [map_sub, map_sum, map_one, sub_nonneg]
      exact le_trans (by simp [eval_literal, h]) (single_le_sum (fun l _ => eval_literal_nonneg l) (List.mem_toFinset.2 hl))
    | bound l => exact eval_literal_nonneg l
    | sq_ge v => cases h : x v <;> simp [cubePoint, h]
    | sq_le v => cases h : x v <;> simp [cubePoint, h]
    | combine terms h =>
      rw [map_list_sum]
      refine List.sum_nonneg (List.forall_mem_map.2 (List.forall_mem_map.2 fun t ht => ?_))
      simpa using mul_nonneg (h t ht) (hps _ (List.mem_map_of_mem ht))
    | multiply l _ => rw [map_mul]; exact mul_nonneg (eval_literal_nonneg l) (hps _ (.head _))

theorem Refutation.plus (h : Refutation Φ lines) : RefutationPlus Φ lines := ⟨h.1.mono fun _ _ => .ls, h.2⟩

/-- **Soundness.** -/
theorem RefutationPlus.sound (h : RefutationPlus Φ lines) : ¬Φ.Satisfiable := by
  rintro ⟨x, hx⟩
  have := h.1.forall_mem (P := fun f => 0 ≤ eval (cubePoint x) f) (fun _ _ hr => hr.sound hx) _ h.2
  rw [map_neg, map_one] at this
  linarith

theorem Refutation.sound (h : Refutation Φ lines) : ¬Φ.Satisfiable := h.plus.sound

/-- The line that stands for a clause. -/
def ofClause (A : Clause V) : MvPolynomial V ℝ := ∑ l ∈ A.toFinset, literal l - 1

theorem ofClause_cons {A : Clause V} {l : Literal V} (h : l ∉ A) : ofClause (l :: A) = literal l + ofClause A := by
  rw [ofClause, List.toFinset_cons, sum_insert (by simpa using h), add_sub_assoc, ofClause]

theorem totalDegree_ofClause (A : Clause V) : (ofClause A).totalDegree ≤ 1 :=
  (totalDegree_sub _ _).trans (max_le (totalDegree_finsetSum_le fun l _ => totalDegree_literal l) (by simp))

/-- The sum of some lines follows from them. -/
theorem Infers.sum {ps : List (MvPolynomial V ℝ)} {f : MvPolynomial V ℝ} (h : ps.sum = f) : Infers Φ ps f := by
  simpa [Function.comp_def, h] using Infers.combine (Φ := Φ) (ps.map (1, ·)) (List.forall_mem_map.2 fun _ _ => zero_le_one)

theorem imitation (Φ : CNF V) : Resolution.Imitation Φ (Infers Φ) (fun _ => 1) ofClause 2 4 where
  congr A B h := by rw [ofClause, ofClause, show A.toFinset = B.toFinset by ext l; simp only [List.mem_toFinset, h]]
  clause A h := (DerivableAtCost.infer₀ (Infers.clause h)).mono (by decide)
  add_literal A l h :=
    .infer₂ (a := 1) (b := 0) (Infers.sum (by simp [ofClause_cons h])) (.infer₀ (.bound l)) (.of_mem (.head _))
  cut A v ht hf := by
    -- Multiply each premise by the negation of its extra literal, add, and use `v² = v`.
    have sum : Infers Φ [literal (v, false) * ofClause ((v, true) :: A), literal (v, true) * ofClause ((v, false) :: A),
        X v ^ 2 - X v, X v ^ 2 - X v] (ofClause A) := Infers.sum (by
      rw [ofClause_cons ht, ofClause_cons hf]
      simp only [literal, List.sum_cons, List.sum_nil, ite_true, Bool.false_eq_true, ite_false]; ring)
    exact .cut (a := 1) (b := 3) (.infer (.multiply (v, false) (totalDegree_ofClause ((v, true) :: A))) (by simp)) <|
      .cut (a := 1) (b := 2) (.infer (.multiply (v, true) (totalDegree_ofClause ((v, false) :: A))) (by simp)) <|
      .cut (a := 1) (b := 1) (.infer₀ (.sq_ge v)) (.infer sum (by simp))

/-- LS simulates resolution, with a number of lines for each step that is linear in the number of variables. -/
theorem _root_.ProofSystems.Resolution.Refutation.toLovaszSchrijver [Fintype V] {R : CNF V} (h : Resolution.Refutation Φ R) :
    ∃ lines, LovaszSchrijver.Refutation Φ lines ∧ lines.length ≤ (8 * Fintype.card V + 4) * R.length := by
  obtain ⟨lines, hd, hmem, hlen⟩ := (imitation Φ).refutation (literals := univ.toList) (by simp) h
  refine ⟨lines, ⟨hd, by simpa [ofClause] using hmem⟩, ?_⟩
  rw [sum_map_one] at hlen
  exact hlen.trans (Nat.mul_le_mul_right _ (by simp; omega))

theorem refutable_iff [Fintype V] : (∃ lines, Refutation Φ lines) ↔ ¬Φ.Satisfiable :=
  ⟨fun ⟨_, h⟩ => h.sound, fun h => let ⟨_, h⟩ := Resolution.refutable_iff.2 h; h.toLovaszSchrijver.imp fun _ h => h.1⟩

end ProofSystems.LovaszSchrijver
