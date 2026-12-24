import LovaszSchrijver.StrongerRules.Derives

/-!
# LS_bc easily derives that no clause is false

For a CNF of width `w`, the number `V` of false clauses is a polynomial of degree `w`. With no extra rule we derive
`V ≥ 0` and `-V ≥ 0` in `O(n)` lines, and `-V² ≥ 0` in `O(n²)` lines, where `n` is the number of clauses.
-/

noncomputable section

namespace LSLowerBound.StrongerRules
open ProofSystems BranchAndCut Finset
variable {W : Type}

/-- The literals that make a clause false. -/
def negation (C : Clause W) : List (Literal W) := C.map fun w => (w.1, !w.2)

open Classical in
theorem product_negation (C : Clause W) (x : W → Bool) : product (negation C) x = if C.Holds x then 0 else 1 := by
  simp only [product, negation, List.map_map]
  split_ifs with holds
  · obtain ⟨w, hw, hx⟩ := holds
    exact List.prod_eq_zero (List.mem_map.2 ⟨w, hw, by simp [literal, hx]⟩)
  · exact List.prod_eq_one (List.forall_mem_map.2 fun w hw => ite_eq_left (Bool.eq_not.2 fun hx => holds ⟨w, hw, hx⟩))

/-- The number `V` of false clauses. -/
def falseClauses (Φ : CNF W) (x : W → Bool) : ℝ := (Φ.map fun C => product (negation C) x).sum

variable [DecidableEq W] {rule : List (Line W) → Line W → Prop} {Φ : CNF W} {w n D : ℕ}

theorem derives_falseClauses (width : Φ.WidthAtMost w) (hD : w ≤ D) (hn : Φ.length < n) :
    Derives (Step rule Φ D) ∅ {falseClauses Φ} (2 * n) :=
  (Derives.sum Φ fun C hC => .literals (negation C) (by simpa [negation] using (width C hC).trans hD)).congr
    (fun _ => rfl) (by omega)

/-- Multiply the axiom of each clause by the literals that make it false, and by any others. -/
theorem derives_product_mul_neg (literals : List (Literal W)) (width : Φ.WidthAtMost w) (hD : literals.length + w < D)
    (hn : Φ.length < n) : Derives (Step rule Φ D) ∅ {fun x => -product literals x * falseClauses Φ x} (3 * n) := by
  refine (Derives.sum Φ fun C hC => .literals_mul_clause (literals ++ negation C) ?_ hC).congr (fun x => ?_) (by omega)
  · have := width C hC
    simp only [negation, List.length_append, List.length_map]
    omega
  rw [falseClauses, ← List.sum_map_mul_left]
  refine congrArg _ (List.map_congr_left fun C _ => ?_)
  rw [show product (literals ++ negation C) x = product literals x * product (negation C) x by simp [product],
    product_negation]
  split_ifs with holds
  · simp
  · rw [sum_eq_zero (f := (literal · x)) fun w hw => ite_eq_right fun hx => holds ⟨w, List.mem_toFinset.1 hw, hx⟩]
    ring

theorem derives_neg_falseClauses (width : Φ.WidthAtMost w) (hD : w < D) (hn : Φ.length < n) :
    Derives (Step rule Φ D) ∅ {fun x => -falseClauses Φ x} (3 * n) :=
  (derives_product_mul_neg [] width (by simpa) hn).congr (by simp [product]) le_rfl

theorem derives_neg_sq_falseClauses (width : Φ.WidthAtMost w) (hD : 2 * w < D) (hn : Φ.length < n) :
    Derives (Step rule Φ D) ∅ {fun x => -falseClauses Φ x ^ 2} (3 * n ^ 2) := by
  refine (Derives.sum Φ (f := fun C x => -falseClauses Φ x * product (negation C) x) fun C hC =>
    (derives_product_mul_neg (negation C) width ?_ hn).congr (fun x => by ring) le_rfl).congr (fun x => ?_) (by nlinarith)
  · have := width C hC
    simp only [negation, List.length_map]
    omega
  · rw [List.sum_map_mul_left, falseClauses]
    ring

end LSLowerBound.StrongerRules
