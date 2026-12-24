import Vrf.Vole.Aes.Proof.Props
/-! # The chance that a tree is not wide, or not ordinary -/
noncomputable section
namespace Vrf.Vole.Aes
open Classical Finset Function
open scoped BigOperators
variable {Ω A Com : Type} [Fintype Ω] [AddCommGroup A] [Fintype A] [Fintype Com] {F : Form A} {tab : Ω → Tab A Com} {p q : ℝ}
  {k M : ℕ} [Nonempty Ω]

theorem pr_not_wide (hp : 0 ≤ p) (hq : 0 ≤ q) (H : Rand tab F.D p q k) (hk : M + 1 ≤ k) :
    pr (fun ω => ¬ F.Wide (tab ω) M) ≤ (Rates.mk (Fintype.card A) (Fintype.card Com) p q).wide M F.D := by
  have h₀ := fact1 H hq hk
  have h₁ := pr_cap (P := fun w => F.Cap w M 0) (n := 3) (by positivity) fun π a => row_twig_four (M := M) H a
  have h₂ := pr_cap (P := fun w => F.Cap w M 0 ∧ F.Cap w 3 1) (n := 2) (by positivity) fun π a => row_two_three (M := M) H hp a
  have h₃ := pr_cap (P := fun w => (F.Cap w M 0 ∧ F.Cap w 3 1) ∧ F.Cap w 2 2) (n := 1) (by positivity)
    fun π a => row_three_two (M := M) H a
  refine ((pr_or fun ω e => ?_).trans (add_le_add h₀ ((pr_or fun _ => id).trans
    (add_le_add h₁ ((pr_or fun _ => id).trans (add_le_add h₂ h₃)))))).trans_eq (by simp only [Rates.wide, Rates.crowd, Rates.twins]; ring)
  unfold Form.Wide at e; tauto

theorem sum_two_pow (l : ℕ) : ∑ h ∈ Icc 1 l, (2 : ℝ) ^ h ≤ 2 * 2 ^ l := by
  induction l with
  | zero => simp
  | succ l ih => rw [sum_Icc_succ_top (by omega), pow_succ]; linarith
theorem sum_half_pow (l : ℕ) : ∑ h ∈ Icc 1 l, 1 / (2 : ℝ) ^ h ≤ 1 - 1 / 2 ^ l := by
  induction l with
  | zero => simp
  | succ l ih => rw [sum_Icc_succ_top (by omega), pow_succ, ← div_div]; linarith
omit [Nonempty Ω] [Fintype A] in
/-- A union over the nodes of heights 2 to l. -/
theorem pr_blocks (E : ℕ → List Bool → Ω → Prop) (l : ℕ) (s : ℕ → ℝ) (hs : ∀ h, 0 ≤ s h)
    (e : ∀ h π, 2 ≤ h → h ≤ l → F.At h π → pr (E h π) ≤ 2 ^ h * s h) :
    pr (fun ω => ∃ h π, 2 ≤ h ∧ h ≤ l ∧ F.At h π ∧ E h π ω) ≤ 2 ^ F.D * ∑ h ∈ Icc 1 l, s h := by
  rw [mul_sum]
  refine (pr_union (Icc 1 l) (fun h ω => 2 ≤ h ∧ ∃ π, F.At h π ∧ E h π ω)
    fun ω ⟨h, π, a, b, c⟩ => ⟨h, mem_Icc.2 ⟨by omega, b⟩, a, π, c⟩).trans (sum_le_sum fun h m => ?_)
  have := hs h
  by_cases c : 2 ≤ h ∧ h ≤ F.D
  · refine le_trans (pr_mono fun ω e => e.2) ((pr_nodes _ (by positivity) fun π a => e h π c.1 (mem_Icc.1 m).2 a).trans_eq ?_)
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel c.2]
  · rw [pr_false fun ω ⟨a, π, b, _⟩ => c ⟨a, by have := b.1; omega⟩]; positivity

theorem pr_not_ordinary (hp : 0 ≤ p) (hq : 0 ≤ q) (H : Rand tab F.D p q k) (hk : M + 1 ≤ k) {x l : ℕ} (h3 : 3 ≤ k) (hx : 2 * x ≤ k) :
    pr (fun ω => ¬ F.Ordinary (tab ω) M x l) ≤ (Rates.mk (Fintype.card A) (Fintype.card Com) p q).odd M x l F.D := by
  have one {h π} (h2 : 2 ≤ h) (a : F.At h π) : 1 ≤ Fintype.card A * p :=
    (H.node 1 one_pos (by have := a.1; have := List.length_pos_iff.2 a.2; omega)).one_le (by omega) 0
  have h₀ := fact1 H hq hk
  have h₁ := pr_cap (P := fun w => F.Cap w M 0) (n := 2) (by positivity) fun π a => row_twig_three (M := M) H hp a
  have h₂ := pr_cap (P := fun w => F.Cap w M 0 ∧ F.Cap w 3 1) (n := 1) (by positivity) fun π a => row_two_two (M := M) H a
  set c₁ := 3 * (Fintype.card A * p) ^ 2 * p * (((Fintype.card A * p * M) ^ 2) ^ 2 + 2 * (Fintype.card A * p * M) ^ 2) with e₁
  set c₂ := 3 * (Fintype.card A * p) ^ 2 * p + 6 * (Fintype.card A * p) ^ 2 * (Fintype.card Com * q ^ 2) +
    Fintype.card A * Fintype.card Com * q ^ 3 with e₂
  set c₃ := (Fintype.card A * 2 ^ l * (Fintype.card Com * q ^ 2)) ^ x / x.factorial with e₃
  have n₁ : 0 ≤ c₁ := by positivity
  have n₂ : 0 ≤ c₂ := by positivity
  have n₃ : 0 ≤ c₃ := by positivity
  have h₃ := (pr_blocks (F := F) (fun h π ω => (F.Cap (tab ω) M 0 ∧ F.Cap (tab ω) 2 1) ∧ ∃ u, ¬ F.OneTwin (tab ω) h π u) l
      (fun h => c₁ / 2 * 2 ^ h) (fun _ => by positivity) fun h π h2 _ a => by
    refine (pr_union_le (r := c₁) (paths (h - 1)).offDiag (fun z ω => ∃ u, (F.Cap (tab ω) M 0 ∧ F.Cap (tab ω) 2 1) ∧
      F.arg (tab ω) π u z.1 ∈ F.paired (tab ω) 1 (z.1 ++ π) ∧ F.arg (tab ω) π u z.2 ∈ F.paired (tab ω) 1 (z.2 ++ π))
      (fun ω e => ?_) fun z m => ?_).trans ?_
    · obtain ⟨c, u, e⟩ := e
      simp only [Form.OneTwin, not_forall] at e
      obtain ⟨ρ, m, ρ', m', t, t', n⟩ := e
      exact ⟨(ρ, ρ'), mem_offDiag.2 ⟨m, m', n⟩, u, c, by simpa [Form.paired] using ⟨t, t'⟩⟩
    · obtain ⟨m, m', n⟩ := mem_offDiag.1 m
      exact (pr_union univ _ fun ω ⟨u, e⟩ => ⟨u, mem_univ _, e⟩).trans
        (prop_twins H hp (one h2 a) a h2 (mem_paths.1 m) (mem_paths.1 m') n)
    · obtain ⟨j, rfl⟩ : ∃ j, h = j + 1 := ⟨h - 1, by omega⟩
      have : (#(paths j).offDiag : ℝ) ≤ 2 ^ j * 2 ^ j := by
        rw [offDiag_card, card_paths]; exact_mod_cast Nat.sub_le ..
      rw [Nat.add_sub_cancel, pow_succ]
      nlinarith [mul_le_mul_of_nonneg_right this n₁, mul_nonneg (show (0 : ℝ) ≤ 2 ^ j * 2 ^ j by positivity) n₁]).trans
    (show _ ≤ 2 ^ F.D * (c₁ / 2 * (2 * 2 ^ l)) by rw [← mul_sum]; gcongr; exact sum_two_pow l)
  have h₄ := (pr_blocks (F := F) (fun h π ω => ∃ u, ¬ F.NoThree (tab ω) h π u) l
      (fun h => c₂ * 2 ^ l * 2 ^ h) (fun _ => by positivity) fun h π h2 hl a => by
    refine (pr_union_le (r := c₂) {z ∈ paths h ×ˢ paths h ×ˢ paths h | z.1 ≠ z.2.1 ∧ z.1 ≠ z.2.2 ∧ z.2.1 ≠ z.2.2}
      (fun z ω => ∃ u, (tab ω).C (F.arg (tab ω) π u z.1) = (tab ω).C (F.arg (tab ω) π u z.2.1) ∧
        (tab ω).C (F.arg (tab ω) π u z.1) = (tab ω).C (F.arg (tab ω) π u z.2.2)) (fun ω e => ?_) fun z m => ?_).trans ?_
    · obtain ⟨u, e⟩ := e
      simp only [Form.NoThree, not_forall, not_or] at e
      obtain ⟨ρ₁, m₁, ρ₂, m₂, ρ₃, m₃, t, t', n⟩ := e
      exact ⟨(ρ₁, ρ₂, ρ₃), by simpa [m₁, m₂, m₃] using n, u, t, t'⟩
    · simp only [mem_filter, mem_product, mem_paths] at m
      exact (pr_union univ _ fun ω ⟨u, e⟩ => ⟨u, mem_univ _, e⟩).trans
        (prop_three H hp (one h2 a) a hq h3 m.1.1 m.1.2.1 m.1.2.2 m.2.1 m.2.2.1 m.2.2.2)
    · calc _ ≤ (#(paths h ×ˢ paths h ×ˢ paths h) : ℝ) * c₂ := by gcongr; exact filter_subset ..
        _ = 2 ^ h * (c₂ * 2 ^ h * 2 ^ h) := by simp only [card_product, card_paths]; push_cast; ring
        _ ≤ _ := by gcongr; norm_num).trans
    (show _ ≤ 2 ^ F.D * (c₂ * 2 ^ l * (2 * 2 ^ l)) by rw [← mul_sum]; gcongr; exact sum_two_pow l)
  have h₅ := (pr_blocks (F := F) (fun h π ω => ∃ u, ¬ F.FewMore (tab ω) x h π u) l
      (fun h => Fintype.card A * c₃ * (1 / 2 ^ h)) (fun _ => by positivity) fun h π h2 hl a =>
    (pr_union_le univ _ (fun ω ⟨u, e⟩ => ⟨u, mem_univ _, e⟩) fun u _ => prop_more H hq hx hl u).trans_eq
      (by rw [card_univ, ← e₃]; field_simp)).trans
    (show _ ≤ 2 ^ F.D * (Fintype.card A * c₃ * 1) by
      rw [← mul_sum]; gcongr; exact (sum_half_pow l).trans (sub_le_self _ (by positivity)))
  refine ((pr_or fun ω e => ?_).trans (add_le_add h₀ ((pr_or fun _ => id).trans (add_le_add h₁ ((pr_or fun _ => id).trans
    (add_le_add h₂ ((pr_or fun _ => id).trans (add_le_add h₃ ((pr_or fun _ => id).trans (add_le_add h₄ h₅)))))))))).trans_eq ?_
  · by_cases c₀ : F.Cap (tab ω) M 0; swap; · exact .inl c₀
    by_cases c₁ : F.Cap (tab ω) 2 1; swap; · exact .inr (.inl ⟨c₀, c₁⟩)
    by_cases c₂ : F.Cap (tab ω) 1 2; swap
    · exact .inr (.inr (.inl ⟨⟨c₀, fun π a u => (c₁ π a u).trans (by omega)⟩, c₂⟩))
    simp only [Form.Ordinary, c₀, c₁, c₂, true_and, not_forall, not_and_or] at e
    obtain ⟨h, h2, hl, π, a, u, e | e | e⟩ := e
    exacts [.inr (.inr (.inr (.inl ⟨h, π, h2, hl, a, ⟨c₀, c₁⟩, u, e⟩))), .inr (.inr (.inr (.inr (.inl ⟨h, π, h2, hl, a, u, e⟩)))),
      .inr (.inr (.inr (.inr (.inr ⟨h, π, h2, hl, a, u, e⟩))))]
  · simp only [Rates.odd, Rates.crowd, Rates.twins, ← e₁, ← e₂, ← e₃, show (4 : ℝ) ^ l = 2 ^ l * 2 ^ l by rw [← mul_pow]; norm_num]
    ring
end Vrf.Vole.Aes
