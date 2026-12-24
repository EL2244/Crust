import Vrf.Vole.Aes.Proof.Fact2
/-! # The rows of Fact 2, and the chance that a tree is not wide -/
noncomputable section
namespace Vrf.Vole.Aes
open Classical Finset Function
open scoped BigOperators
set_option linter.unusedSectionVars false
variable {Ω A Com : Type} [Fintype Ω] [AddCommGroup A] [Fintype A] {F : Form A} {tab : Ω → Tab A Com} {p q : ℝ} {k : ℕ}
  [Nonempty Ω] {n h M : ℕ} {π : List Bool} {P P' : Tab A Com → Prop}

theorem ind_mono {P Q : Prop} (h : P → Q) : ind P ≤ ind Q := by
  by_cases c : P
  · rw [ind_pos c, ind_pos (h c)]
  · rw [ind_neg c]; exact ind_nonneg _
theorem ind_mul_le {P : Prop} {x y : ℝ} (h : P → x ≤ y) (hy : 0 ≤ y) : ind P * x ≤ y := by
  by_cases c : P
  · simpa [ind_pos c] using h c
  · simpa [ind_neg c] using hy
theorem related_mean (a : F.At (h + 1) π) (c : ∀ w, P w → F.Cap w n h) (e : ∀ w, P w → P' w) {ρ : ℝ}
    (m : ∀ b, 𝔼 ω, ind (P' (tab ω)) * #(F.twins (tab ω) h (b :: π)) ≤ ρ) :
    𝔼 ω, ind (P (tab ω)) * #(related (F.Rel (tab ω) h π)) ≤ 2 * ρ * (Fintype.card A * n) := by
  calc _ ≤ 𝔼 ω, (ind (P' (tab ω)) * #(F.twins (tab ω) h (false :: π)) + ind (P' (tab ω)) * #(F.twins (tab ω) h (true :: π))) *
        (Fintype.card A * n) := by
        refine expect_le_expect fun ω _ => ind_mul_le (fun c' => ?_) (by have := ind_nonneg (P' (tab ω)); positivity)
        rw [ind_pos (e _ c'), one_mul, one_mul]; exact_mod_cast Form.related_twins (c _ c') a
    _ ≤ (ρ + ρ) * (Fintype.card A * n) := by rw [← expect_mul, expect_add_distrib]; gcongr <;> exact m _
    _ = _ := by ring
omit [Nonempty Ω] in
theorem pr_twin : pr (fun ω => P (tab ω) ∧ ∃ u, 2 ≤ F.cls (tab ω) h π u) ≤ 𝔼 ω, ind (P (tab ω)) * #(F.twins (tab ω) h π) := by
  refine pr_le_expect (fun ω => mul_nonneg (ind_nonneg _) (by positivity)) fun ω e => ?_
  obtain ⟨c, u, e⟩ := e
  obtain ⟨v, hv, n⟩ := exists_mem_ne (s := ({v | F.Same (tab ω) h π u v} : Finset A)) e u
  rw [ind_pos c, one_mul]
  exact_mod_cast card_pos.2 ⟨(u, v), by simpa [Form.twins, n.symm] using hv⟩
omit [Nonempty Ω] [Fintype A] in
/-- A union over the nodes of one height. -/
theorem pr_nodes (E : List Bool → Ω → Prop) {r : ℝ} (hr : 0 ≤ r) (e : ∀ π, F.At h π → pr (E π) ≤ r) :
    pr (fun ω => ∃ π, F.At h π ∧ E π ω) ≤ 2 ^ (F.D - h) * r := by
  refine (pr_union_le {π ∈ paths (F.D - h) | F.At h π} E (fun ω ⟨π, a, b⟩ => ⟨π, mem_filter.2 ⟨mem_paths.2 (by have := a.1; omega), a⟩, b⟩)
    fun π a => e π (mem_filter.1 a).2).trans ?_
  gcongr; exact_mod_cast (card_filter_le ..).trans (card_paths _).le
omit [Nonempty Ω] in
theorem pr_cap {r : ℝ} (hr : 0 ≤ r) (e : ∀ π, F.At h π → pr (fun ω => P (tab ω) ∧ ∃ u, n + 1 ≤ F.cls (tab ω) h π u) ≤ r) :
    pr (fun ω => P (tab ω) ∧ ¬ F.Cap (tab ω) n h) ≤ 2 ^ F.D * r := by
  refine le_trans (pr_mono fun ω c => ?_) ((pr_nodes _ hr e).trans (by gcongr <;> simp))
  obtain ⟨c, d⟩ := c
  simp only [Form.Cap, not_forall, not_le] at d
  obtain ⟨π, a, u, d⟩ := d
  exact ⟨π, a, c, u, d⟩

variable (H : Rand tab F.D p q k) (hp : 0 ≤ p)
include H
/-- Fact 1, for the tree. -/
theorem fact1 [Fintype Com] (hq : 0 ≤ q) (hk : M + 1 ≤ k) :
    pr (fun ω => ¬ F.Cap (tab ω) M 0) ≤ Fintype.card Com * (Fintype.card A * q) ^ (M + 1) / (M + 1).factorial := by
  refine le_trans (pr_mono fun ω d => ?_) (H.leaf.crowd hq hk)
  simp only [Form.Cap, not_forall, not_le] at d
  obtain ⟨π, a, u, d⟩ := d
  exact ⟨u, d.trans_le (card_le_card fun v hv => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hv).2⟩)⟩
section Twig
variable (a : F.At 1 π)
include a
omit H [Nonempty Ω] in
theorem inv_twig (w : Tab A Com) (g : A → A) : F.Cap (w.setG π.length g) M 0 ↔ F.Cap w M 0 :=
  F.cap_setG w g M (by have := a.1; omega)
omit H in
theorem related_twig : 𝔼 ω, ind (F.Cap (tab ω) M 0) * #(related (F.Rel (tab ω) 0 π)) ≤ (Fintype.card A * M : ℝ) ^ 2 :=
  expect_le univ_nonempty fun ω _ => ind_mul_le (fun c => by exact_mod_cast Form.related_all c a) (by positivity)
/-- The mean number of ordered pairs of twins at a twig. -/
theorem twig_mean : 𝔼 ω, ind (F.Cap (tab ω) M 0) * #(F.twins (tab ω) 1 π) ≤ (Fintype.card A * p * M) ^ 2 :=
  (step_twins H a (P := fun w => F.Cap w M 0) (inv_twig a)).trans
    ((mul_le_mul_of_nonneg_right (related_twig a) (sq_nonneg p)).trans_eq (by ring))
/-- The mean number of two disjoint pairs of twins at a twig. -/
theorem twig_square : 𝔼 ω, ind (F.Cap (tab ω) M 0) * #(apartPairs (F.Same (tab ω) 1 π)) ≤ ((Fintype.card A * p * M) ^ 2) ^ 2 := by
  refine (step_square H a (P := fun w => F.Cap w M 0) (inv_twig a)).trans
    (expect_le univ_nonempty fun ω _ => ind_mul_le (fun c => ?_) (by positivity))
  calc _ ≤ ((Fintype.card A * M : ℝ) ^ 2 * p ^ 2) ^ 2 := by gcongr; exact_mod_cast Form.related_all c a
    _ = _ := by ring
include hp
/-- Three seeds are twins at a twig. -/
theorem row_twig_three : pr (fun ω => F.Cap (tab ω) M 0 ∧ ∃ u, 3 ≤ F.cls (tab ω) 1 π u) ≤ (Fintype.card A * p * M) ^ 2 * (M ^ 2 * p) :=
  calc _ ≤ _ := step_three H hp a (P := fun w => F.Cap w M 0) (inv_twig a) fun _ c => c
    _ ≤ (Fintype.card A * M : ℝ) ^ 2 * p ^ 2 * (M ^ 2 * p) := by gcongr; exact related_twig a
    _ = _ := by ring
omit hp in
/-- Four are. -/
theorem row_twig_four : pr (fun ω => F.Cap (tab ω) M 0 ∧ ∃ u, 4 ≤ F.cls (tab ω) 1 π u) ≤
    (Fintype.card A * p * M) ^ 2 * (M ^ 2 * p) ^ 2 :=
  calc _ ≤ _ := step_four H a (P := fun w => F.Cap w M 0) (inv_twig a) fun _ c => c
    _ ≤ (Fintype.card A * M : ℝ) ^ 2 * p ^ 2 * (M ^ 2 * p) ^ 2 := by gcongr; exact related_twig a
    _ = _ := by ring
end Twig
section Two
variable (a : F.At 2 π)
include a
omit H [Nonempty Ω] in
theorem inv_two (w : Tab A Com) (g : A → A) :
    F.Cap (w.setG π.length g) M 0 ∧ F.Cap (w.setG π.length g) 3 1 ↔ F.Cap w M 0 ∧ F.Cap w 3 1 := by
  have := a.1; rw [F.cap_setG w g M (by omega), F.cap_setG w g 3 (by omega)]
theorem related_two : 𝔼 ω, ind (F.Cap (tab ω) M 0 ∧ F.Cap (tab ω) 3 1) * #(related (F.Rel (tab ω) 1 π)) ≤
    2 * (Fintype.card A * p * M) ^ 2 * (Fintype.card A * (3 : ℕ)) :=
  related_mean a (P := fun w => F.Cap w M 0 ∧ F.Cap w 3 1) (P' := fun w => F.Cap w M 0) (fun _ c => c.2) (fun _ c => c.1)
    fun b => twig_mean H (a.kid b)
theorem two_mean : 𝔼 ω, ind (F.Cap (tab ω) M 0 ∧ F.Cap (tab ω) 3 1) * #(F.twins (tab ω) 2 π) ≤
    (Fintype.card A * p * M) ^ 2 * (6 * (Fintype.card A * p) * p) :=
  (step_twins H a (P := fun w => F.Cap w M 0 ∧ F.Cap w 3 1) (inv_two a)).trans
    ((mul_le_mul_of_nonneg_right (related_two H a) (sq_nonneg p)).trans_eq (by push_cast; ring))
/-- Two seeds are twins at height 2. -/
theorem row_two_two : pr (fun ω => (F.Cap (tab ω) M 0 ∧ F.Cap (tab ω) 3 1) ∧ ∃ u, 2 ≤ F.cls (tab ω) 2 π u) ≤
    (Fintype.card A * p * M) ^ 2 * (6 * (Fintype.card A * p) * p) :=
  (pr_twin (P := fun w => F.Cap w M 0 ∧ F.Cap w 3 1)).trans (two_mean H a)
include hp in
/-- Three are. -/
theorem row_two_three : pr (fun ω => (F.Cap (tab ω) M 0 ∧ F.Cap (tab ω) 3 1) ∧ ∃ u, 3 ≤ F.cls (tab ω) 2 π u) ≤
    (Fintype.card A * p * M) ^ 2 * (54 * (Fintype.card A * p) * p ^ 2) :=
  calc _ ≤ _ := step_three H hp a (P := fun w => F.Cap w M 0 ∧ F.Cap w 3 1) (inv_two a) fun _ c => c.2
    _ ≤ 2 * (Fintype.card A * p * M) ^ 2 * (Fintype.card A * (3 : ℕ)) * p ^ 2 * ((3 : ℕ) ^ 2 * p) := by
        gcongr ?_ * _ * _; exact related_two H a
    _ = _ := by push_cast; ring
end Two
/-- Two seeds are twins at height 3. -/
theorem row_three_two (a : F.At 3 π) :
    pr (fun ω => ((F.Cap (tab ω) M 0 ∧ F.Cap (tab ω) 3 1) ∧ F.Cap (tab ω) 2 2) ∧ ∃ u, 2 ≤ F.cls (tab ω) 3 π u) ≤
      (Fintype.card A * p * M) ^ 2 * (24 * (Fintype.card A * p) ^ 2 * p ^ 2) := by
  have := a.1
  refine (pr_twin (P := fun w => (F.Cap w M 0 ∧ F.Cap w 3 1) ∧ F.Cap w 2 2)).trans
    ((step_twins H a (P := fun w => (F.Cap w M 0 ∧ F.Cap w 3 1) ∧ F.Cap w 2 2) fun w g => by
      rw [F.cap_setG w g M (by omega), F.cap_setG w g 3 (by omega), F.cap_setG w g 2 (by omega)]).trans ?_)
  exact (mul_le_mul_of_nonneg_right (related_mean a (P := fun w => (F.Cap w M 0 ∧ F.Cap w 3 1) ∧ F.Cap w 2 2)
    (P' := fun w => F.Cap w M 0 ∧ F.Cap w 3 1) (fun _ c => c.2) (fun _ c => c.1) fun b => two_mean H (a.kid b))
    (sq_nonneg p)).trans_eq (by push_cast; ring)
end Vrf.Vole.Aes
