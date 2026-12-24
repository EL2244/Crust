import ThreeQueryLCC.Correctors.Smooth
import ThreeQueryLCC.Correctors.Multilinear

/-!
# From decision trees to the multilinear map (Section 8.2)

Each path of a tree contributes the product of the coordinates that it reads. So that all paths have length exactly `q`,
a tree that has finished early goes on to query uniformly random positions and ignores the answers. This costs a factor
of two in smoothness.
-/

noncomputable section

namespace ThreeQueryLCC.Correctors

open Cryptography (QueryAlg)
open Finset hiding card
open Fintype (card)

variable {ι A : Type} {q : ℕ}

namespace Tree

/-- The rest of the tree, after the answer `b`. -/
def child : QueryAlg ι A A → A → QueryAlg ι A A
  | .ret a, _ => .ret a
  | .ask _ next, b => next b

variable [Fintype ι] [DecidableEq ι]

/-- The distribution of the next query. -/
def step : QueryAlg ι A A → ι → ℝ
  | .ret _, _ => 1 / card ι
  | .ask p _, p' => if p' = p then 1 else 0

theorem step_nonneg (T : QueryAlg ι A A) (p : ι) : 0 ≤ step T p := by
  cases T <;> simp only [step] <;> positivity

theorem sum_step [Nonempty ι] (T : QueryAlg ι A A) : ∑ p, step T p = 1 := by
  cases T <;> simp [step]

variable [DecidableEq A]

/-- The probability that the padded tree has the path `π`, with the output `a` at its end. -/
def pathWeight : {q : ℕ} → QueryAlg ι A A → A → (Fin q → ι × A) → ℝ
  | 0, .ret b, a, _ => if b = a then 1 else 0
  | 0, .ask _ _, _, _ => 0
  | _ + 1, T, a, π => step T (π 0).1 * pathWeight (child T (π 0).2) a (Fin.tail π)

theorem pathWeight_nonneg (T : QueryAlg ι A A) (a : A) (π : Fin q → ι × A) : 0 ≤ pathWeight T a π := by
  induction q generalizing T with
  | zero => cases T <;> simp only [pathWeight] <;> positivity
  | succ q ih => exact mul_nonneg (step_nonneg _ _) (ih _ _)

variable [Fintype A]

/-- The multilinear map of one tree. -/
def eval (T : QueryAlg ι A A) (Y : Fin q → ι × A → ℝ) (a : A) : ℝ := ∑ π, pathWeight T a π * ∏ k, Y k (π k)

theorem eval_succ (T : QueryAlg ι A A) (Y : Fin (q + 1) → ι × A → ℝ) (a : A) :
    eval T Y a = ∑ v : ι × A, step T v.1 * Y 0 v * eval (child T v.2) (fun k => Y k.succ) a := by
  rw [eval, ← (Fin.consEquiv fun _ => ι × A).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun v _ => ?_
  rw [eval, mul_sum]
  refine sum_congr rfl fun π _ => ?_
  change pathWeight T a (Fin.cons v π) * ∏ k, Y k ((Fin.cons v π : Fin (q + 1) → ι × A) k) = _
  simp only [pathWeight, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.tail_cons]
  ring

/-- The sum, over all paths, of the absolute values of the products. -/
def mass (T : QueryAlg ι A A) (Y : Fin q → ι × A → ℝ) : ℝ := ∑ a, eval T (fun k v => |Y k v|) a

theorem mass_succ_le {T : QueryAlg ι A A} {Y : Fin (q + 1) → ι × A → ℝ} {first rest : ℝ} (nonneg : 0 ≤ rest)
    (h₁ : ∑ p, step T p * ∑ b, |Y 0 (p, b)| ≤ first) (h₂ : ∀ b, mass (child T b) (fun k => Y k.succ) ≤ rest) :
    mass T Y ≤ first * rest :=
  calc mass T Y = ∑ v : ι × A, step T v.1 * |Y 0 v| * mass (child T v.2) fun k => Y k.succ := by
        simp only [mass, eval_succ, mul_sum]
        exact sum_comm
    _ ≤ ∑ v : ι × A, step T v.1 * |Y 0 v| * rest :=
        sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h₂ _) (mul_nonneg (step_nonneg _ _) (abs_nonneg _))
    _ = (∑ p, step T p * ∑ b, |Y 0 (p, b)|) * rest := by simp only [Fintype.sum_prod_type, mul_sum, sum_mul]
    _ ≤ _ := by gcongr

variable [Nonempty ι]

/-- On the indicator vector of a word, the map gives the indicator vector of the output. -/
theorem eval_indicator {T : QueryAlg ι A A} (h : T.AtMost q) (x : ι → A) (a : A) :
    eval T (fun _ : Fin q => indicator x) a = if T.run x = a then 1 else 0 := by
  induction q generalizing T with
  | zero =>
    cases T with
    | ret b => by_cases e : b = a <;> simp [eval, pathWeight, e]
    | ask p next => exact h.elim
  | succ q ih =>
    rw [eval_succ, Fintype.sum_prod_type]
    cases T with
    | ret b => simp [child, ih (T := .ret b) trivial, step, indicator]
    | ask p next =>
      rw [QueryAlg.run_ask]
      simp [child, ih (h _), step, indicator, -mul_ite, mul_assoc, ← mul_sum]

omit [DecidableEq A] in
theorem first_le (T : QueryAlg ι A A) {Y : ι × A → ℝ} {y : ℝ} (hY : SizeLE Y y) :
    ∑ p, step T p * ∑ b, |Y (p, b)| ≤ y :=
  (sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hY p) (step_nonneg T p)).trans_eq
    (by rw [← sum_mul, sum_step, one_mul])

theorem mass_le (T : QueryAlg ι A A) {Y : Fin q → ι × A → ℝ} {y : Fin q → ℝ} (hY : ∀ k, SizeLE (Y k) (y k)) :
    mass T Y ≤ ∏ k, y k := by
  induction q generalizing T with
  | zero => cases T <;> simp [mass, eval, pathWeight]
  | succ q ih =>
    rw [Fin.prod_univ_succ]
    exact mass_succ_le (prod_nonneg fun _ _ => (hY _).nonneg) (first_le T (hY 0)) fun b => ih _ fun _ => hY _

theorem mass_le_of_concentrated (T : QueryAlg ι A A) {Y : Fin q → ι × A → ℝ} {y : Fin q → ℝ}
    (hY : ∀ k, SizeLE (Y k) (y k)) {h : Fin q} {p : ι} (hp : ∀ v, v.1 ≠ p → Y h v = 0) {c : ℝ}
    (padding : 1 / card ι ≤ c) (node : p ∈ nodes T → 1 ≤ c) : mass T Y ≤ c * ∏ k, y k := by
  have hc : 0 ≤ c := le_trans (by positivity) padding
  induction q generalizing T with
  | zero => exact h.elim0
  | succ q ih =>
    have rest : 0 ≤ ∏ k : Fin q, y k.succ := prod_nonneg fun _ _ => (hY _).nonneg
    rw [Fin.prod_univ_succ]
    induction h using Fin.cases with
    | zero =>
      have rare : step T p ≤ c := by
        cases T
        · exact padding
        · rw [step]
          split_ifs with e
          exacts [node (e ▸ mem_insert_self _ _), hc]
      rw [← mul_assoc]
      refine mass_succ_le rest ?_ fun b => mass_le _ fun _ => hY _
      rw [sum_eq_single p (fun p' _ ne => by simp [hp (p', _) ne]) (by simp)]
      exact mul_le_mul rare (hY 0 p) (sum_nonneg fun _ _ => abs_nonneg _) hc
    | succ h =>
      rw [mul_left_comm]
      refine mass_succ_le (mul_nonneg hc rest) (first_le T (hY 0)) fun b =>
        ih _ (fun _ => hY _) (h := h) hp fun below => node ?_
      cases T
      exacts [below, mem_insert_of_mem (mem_biUnion.2 ⟨b, mem_univ _, below⟩)]

end Tree

/-- A smooth corrector gives a smooth multilinear map. -/
theorem IsSmooth.exists_smoothMap [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype A] [DecidableEq A] {δ ε : ℝ}
    {C : Set (ι → A)} (h : IsSmooth q δ ε C) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ T : SmoothMap q (δ / 2) ι A, ∀ x ∈ C, T.Corrects ε x := by
  choose μ depth smooth correct using h
  have hn : (0 : ℝ) < card ι := Nat.cast_pos.2 Fintype.card_pos
  have average (i a) (Y : Fin q → ι × A → ℝ) :
      ∑ π, ((μ i).ex fun T => Tree.pathWeight T a π) * ∏ k, Y k (π k) = (μ i).ex fun T => Tree.eval T Y a := by
    simp only [Tree.eval, Law.ex_sum, Law.ex_mul_const]
  have mass (i) (Y : Fin q → ι × A → ℝ) :
      ∑ a, ∑ π, ((μ i).ex fun T => Tree.pathWeight T a π) * ∏ k, |Y k (π k)| = (μ i).ex fun T => Tree.mass T Y := by
    simp only [Tree.mass, Law.ex_sum, ← average]
  refine ⟨⟨fun v π => (μ v.1).ex fun T => Tree.pathWeight T v.2 π,
    fun v π => Law.ex_nonneg _ _ fun T => Tree.pathWeight_nonneg T _ _,
    fun hY i => (mass i _).trans_le (Law.ex_le_const _ fun T => Tree.mass_le T hY),
    fun {Y y} hY h p hp i => (mass i _).trans_le ?_⟩, fun x hx i => (correct i x hx).trans_eq ?_⟩
  · have nonneg : 0 ≤ ∏ k, y k := prod_nonneg fun _ _ => (hY _).nonneg
    calc _ ≤ (μ i).ex fun T => ((if p ∈ nodes T then 1 else 0) + 1 / card ι) * ∏ k, y k :=
          Law.ex_mono _ fun T => Tree.mass_le_of_concentrated T hY hp (le_add_of_nonneg_left (by positivity))
            fun node => by simp [node]
      _ = (((μ i).pr fun T => p ∈ nodes T) + 1 / card ι) * ∏ k, y k := by
          rw [Law.ex_mul_const, Law.ex_add, Law.ex_const, Law.pr_eq]
      _ ≤ (1 / (δ * card ι) + 1 / (δ * card ι)) * ∏ k, y k := by
          gcongr
          exacts [smooth i p, mul_le_of_le_one_left hn.le hδ1]
      _ = _ := by field_simp; ring
  · rw [Law.pr_eq]
    exact ((average i (x i) _).trans (Law.ex_congr_support _ fun T hT => Tree.eval_indicator (depth i T hT) _ _)).symm

end ThreeQueryLCC.Correctors
