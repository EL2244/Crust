import Vrf.Vole.Aes.Statement.Model
/-! # Paths and shares -/
noncomputable section
namespace Vrf.Vole.Aes
open Classical Finset Function
open scoped BigOperators

theorem mem_paths {h : ℕ} {ρ : List Bool} : ρ ∈ paths h ↔ ρ.length = h := by
  induction h generalizing ρ with
  | zero => simp [paths]
  | succ h ih =>
    simp only [paths, mem_union, mem_image, ih]
    constructor
    · rintro (⟨a, rfl, rfl⟩ | ⟨a, rfl, rfl⟩) <;> simp
    · intro e
      rcases List.eq_nil_or_concat ρ with rfl | ⟨a, b, rfl⟩
      · simp at e
      · cases b <;> simp at e ⊢ <;> exact e
theorem sum_paths {β : Type} [AddCommMonoid β] (h : ℕ) (f : List Bool → β) :
    ∑ ρ ∈ paths (h + 1), f ρ = ∑ b, ∑ ρ ∈ paths h, f (ρ ++ [b]) := by
  rw [paths, sum_union, sum_image, sum_image, Fintype.sum_bool, add_comm]
  · intro a _ b _ e; simpa using e
  · intro a _ b _ e; simpa using e
  · simp only [disjoint_left, mem_image]
    rintro _ ⟨a, _, rfl⟩ ⟨b, _, e⟩; simpa using congrArg List.getLast? e
theorem card_paths (h : ℕ) : #(paths h) = 2 ^ h := by
  induction h with
  | zero => rfl
  | succ h ih => rw [card_eq_sum_ones, sum_paths]; simp [ih, pow_succ, mul_comm]
theorem Form.arg_append {A Com : Type} [AddCommGroup A] (F : Form A) (w : Tab A Com) (π : List Bool) (u : A) (b : Bool)
    (ρ : List Bool) : F.arg w π u (ρ ++ [b]) = F.arg w (b :: π) (F.step w b π u) ρ := by
  induction ρ with
  | nil => rfl
  | cons c ρ ih => simp [Form.arg, ih]

/-! ## Shares -/
section
variable {Ω : Type} [Fintype Ω] {E E' : Ω → Prop}
theorem pr_nonneg : 0 ≤ pr E := expect_nonneg fun _ _ => by split <;> norm_num
theorem pr_le_expect {f : Ω → ℝ} (h0 : ∀ ω, 0 ≤ f ω) (h : ∀ ω, E ω → 1 ≤ f ω) : pr E ≤ 𝔼 ω, f ω :=
  expect_le_expect fun ω _ => by split <;> simp_all
theorem pr_mono (h : ∀ ω, E ω → E' ω) : pr E ≤ pr E' :=
  pr_le_expect (fun _ => by split <;> norm_num) fun ω e => by simp [h ω e]
theorem pr_union {ι : Type} (s : Finset ι) (B : ι → Ω → Prop) (h : ∀ ω, E ω → ∃ i ∈ s, B i ω) : pr E ≤ ∑ i ∈ s, pr (B i) := by
  unfold pr; rw [← expect_sum_comm]
  refine pr_le_expect (fun ω => sum_nonneg fun _ _ => by split <;> norm_num) fun ω e => ?_
  obtain ⟨i, hi, b⟩ := h ω e
  exact le_trans (by simp [b]) (single_le_sum (f := fun i => if B i ω then (1 : ℝ) else 0) (fun _ _ => by split <;> norm_num) hi)
theorem pr_union_le {ι : Type} (s : Finset ι) (B : ι → Ω → Prop) {r : ℝ} (h : ∀ ω, E ω → ∃ i ∈ s, B i ω)
    (hr : ∀ i ∈ s, pr (B i) ≤ r) : pr E ≤ #s * r := (pr_union s B h).trans (by simpa using sum_le_card_nsmul s _ r hr)
theorem pr_or {B B' : Ω → Prop} (h : ∀ ω, E ω → B ω ∨ B' ω) : pr E ≤ pr B + pr B' := by
  simpa using pr_union (univ : Finset Bool) (fun b => if b then B else B') fun ω e => by simpa [or_comm] using h ω e
/-- The mean size of a random subset. -/
theorem expect_card {ι : Type} (s : Finset ι) (B : ι → Ω → Prop) : 𝔼 ω, (#{i ∈ s | B i ω} : ℝ) = ∑ i ∈ s, pr (B i) := by
  unfold pr; rw [← expect_sum_comm]; simp
theorem pr_false (h : ∀ ω, ¬ E ω) : pr E = 0 := by simp [pr, h]
end
end Vrf.Vole.Aes
