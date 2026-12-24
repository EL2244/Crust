import EvaluationWithoutOT.Background.Cells

/-! # Comparing expectations, and conditioning a table of independent cells -/

noncomputable section
namespace EvaluationWithoutOT
open Classical

variable {Ω ι V α : Type}

/-- Expectations may be compared on each fibre of `X` separately. -/
theorem ex_le_ex_by_fibres (μ : Law Ω) (X : Ω → α) {φ ψ : Ω → ℝ}
    (h : ∀ y, (μ.ex fun ω => if X ω = y then φ ω else 0) ≤ μ.ex fun ω => if X ω = y then ψ ω else 0) :
    μ.ex φ ≤ μ.ex ψ := by
  have split (φ : Ω → ℝ) : μ.ex φ = ∑ y ∈ μ.support.image X, μ.ex fun ω => if X ω = y then φ ω else 0 := by
    rw [← Law.ex_sum]
    exact μ.ex_congr_support fun ω hω => by rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_image_of_mem X hω)]
  rw [split φ, split ψ]
  exact Finset.sum_le_sum fun y _ => h y

/-- Two payoffs differ by at most `c`, and only on the event `bad`. -/
theorem ex_le_ex_add_mul_pr (μ : Law Ω) {φ ψ : Ω → ℝ} (bad : Ω → Prop) {c : ℝ} (near : ∀ ω, φ ω ≤ ψ ω + c)
    (same : ∀ ω, ¬bad ω → φ ω = ψ ω) : μ.ex φ ≤ μ.ex ψ + c * μ.pr bad := by
  rw [Law.pr_eq, ← Law.ex_const_mul, ← Law.ex_add]
  refine μ.ex_mono fun ω => ?_
  split_ifs with h
  · exact (near ω).trans_eq (by rw [mul_one])
  · rw [same ω h, mul_zero, add_zero]

theorem sum_pr_eq_succ_le (μ : Law Ω) (X : Ω → ℕ) (n : ℕ) :
    ∑ u ∈ Finset.range n, μ.pr (X · = u + 1) ≤ μ.pr (0 < X ·) := by
  simp only [Law.pr_eq, ← Law.ex_sum]
  refine μ.ex_mono fun ω => ?_
  rcases X ω with _ | u
  · simp
  · by_cases lt : u < n <;> simp [lt]

namespace IndepCells
variable {μ : Law (ι → V)}

/-- An unpredictable cell rarely equals another cell. -/
theorem pr_cell_eq_le (h : IndepCells μ) {i k : ι} (ne : i ≠ k) {ε : ℝ} (unpredictable : ∀ v, μ.pr (· i = v) ≤ ε) :
    (μ.pr fun x => x i = x k) ≤ ε := by
  rw [Law.pr_eq, h.ex_split (T := {k}) (f := (· k)) (g := (· i)) (fun _ _ e => e _ rfl) (fun _ _ e => e _ ne)
    fun u v => if v = u then 1 else 0]
  exact Law.ex_le_const _ fun x => (Law.pr_eq ..).symm.trans_le (unpredictable (x k))

/-- Conditions on single cells leave the cells independent. -/
theorem cond_box (h : IndepCells μ) {Γ : ι → V → Prop} (pos : 0 < μ.pr fun x => ∀ i, Γ i (x i)) :
    IndepCells (μ.cond fun x => ∀ i, Γ i (x i)) := by
  intro T _ φ
  generalize hB : (fun x : ι → V => ∀ i, Γ i (x i)) = B at pos
  have swap (x y : ι → V) : B (T.piecewise y x) ∧ B (T.piecewise x y) ↔ B x ∧ B y := by
    simp only [← hB, ← forall_and, Set.piecewise]
    exact forall_congr' fun i => by split_ifs <;> simp only [and_comm]
  have both (ψ : (ι → V) → (ι → V) → ℝ) : ((μ.cond B).ex fun x => (μ.cond B).ex (ψ x)) =
      (μ.ex fun x => μ.ex fun y => if B x ∧ B y then ψ x y else 0) / μ.pr B / μ.pr B := by
    simp only [Law.ex_cond pos]
    rw [← Law.ex_div_const μ fun x => μ.ex fun y => if B x ∧ B y then ψ x y else 0]
    exact congrArg (· / _) (Law.ex_congr _ fun x => by by_cases hx : B x <;> simp [hx])
  have first := both fun x _ => φ x
  simp only [Law.ex_const] at first
  rw [both, first, ← h.ex_swap T fun x y => if B x ∧ B y then φ x else 0]
  simp only [swap]

/-- Only the conditions on the cells that `f` reads affect its law. -/
theorem map_cond_box (h : IndepCells μ) {Γ : ι → V → Prop} (pos : 0 < μ.pr fun x => ∀ i, Γ i (x i)) {T : Set ι}
    {f : (ι → V) → α} (dep : DependsOn f T) :
    (μ.cond fun x => ∀ i, Γ i (x i)).map f = (μ.cond fun x => ∀ i ∈ T, Γ i (x i)).map f := by
  have part (T : Set ι) : DependsOn (fun x : ι → V => ∀ i ∈ T, Γ i (x i)) T := fun x y e =>
    propext (forall₂_congr fun i hi => by rw [e i hi])
  have split (E : α → Prop) : (μ.pr fun x => (∀ i, Γ i (x i)) ∧ E (f x)) =
      (μ.pr fun x => (∀ i ∈ T, Γ i (x i)) ∧ E (f x)) * μ.pr fun x => ∀ i ∈ Tᶜ, Γ i (x i) := by
    rw [← h.pr_and (T := T) (fun x y e => congrArg₂ (· ∧ E ·) (part T e) (dep e)) (part Tᶜ)]
    exact Law.pr_congr _ fun x => ⟨fun h => ⟨⟨fun i _ => h.1 i, h.2⟩, fun i _ => h.1 i⟩,
      fun ⟨⟨inside, e⟩, outside⟩ => ⟨fun i => (Classical.em (i ∈ T)).elim (inside i) (outside i), e⟩⟩
  have total := split fun _ => True
  simp only [and_true] at total
  have ne := mul_ne_zero_iff.1 (total ▸ pos.ne')
  refine Law.ext_pr fun a => ?_
  rw [Law.pr_map, Law.pr_map, Law.pr_cond pos, Law.pr_cond ((Law.pr_nonneg ..).lt_of_ne' ne.1), split (· = a), total,
    mul_div_mul_right _ _ ne.2]

end IndepCells
end EvaluationWithoutOT
