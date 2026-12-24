import KRW.Formulas.Strings
import KRW.Chains.Sharing

/-!
# A computational version of Khrapchenko's bound (Lemma 10.4)

A formula with much fewer than `N²` leaves can do without one of any `N` blocks of variables, and still tell its ones from its
zeros. The rectangles of the paper's proof, and its use of Cauchy–Schwarz, appear here as one induction on the formula.
-/

noncomputable section

namespace KRW

open Complexity Finset

variable {ι κ : Type} [Fintype κ] (P₁ P₀ : Law (ι → Bool)) {A B : (ι → Bool) → Prop}

/-- The errors of `G`, if it should be `1` on `A` and `0` on `B`. -/
def harm (A B : (ι → Bool) → Prop) (G : DeMorganFormula ι) : ℝ :=
  P₁.pr (fun x => A x ∧ G.eval x = false) + P₀.pr fun x => B x ∧ G.eval x = true

theorem harm_eq_zero {G : DeMorganFormula ι} (hA : ∀ x, A x → G.eval x = true) (hB : ∀ x, B x → G.eval x = false) :
    harm P₁ P₀ A B G = 0 := by
  rw [harm, P₁.pr_eq_zero (by grind), P₀.pr_eq_zero (by grind), add_zero]

/-- The better of the two constants harms only the smaller side of a rectangle. -/
theorem exists_harm_const_le (A B : (ι → Bool) → Prop) : ∃ b, harm P₁ P₀ A B (.const b) ≤ √(P₁.pr A * P₀.pr B) := by
  have min_le {p q : ℝ} (hp : 0 ≤ p) (h : p ≤ q) : p ≤ √(p * q) := Real.le_sqrt_of_sq_le (by nlinarith)
  rcases le_total (P₁.pr A) (P₀.pr B) with h | h
  · exact ⟨false, by simpa [harm, DeMorganFormula.eval] using min_le (P₁.pr_nonneg A) h⟩
  · exact ⟨true, by simpa [harm, DeMorganFormula.eval, mul_comm] using min_le (P₀.pr_nonneg B) h⟩

/-- An OR gate divides the ones between its children. -/
theorem harm_or (E : (ι → Bool) → Prop) (F G : DeMorganFormula ι) :
    harm P₁ P₀ A B (F.or G) ≤ harm P₁ P₀ (fun x => A x ∧ E x) B F + harm P₁ P₀ (fun x => A x ∧ ¬ E x) B G := by
  unfold harm
  rw [add_add_add_comm]
  exact add_le_add (P₁.pr_le_add (by grind [DeMorganFormula.eval])) (P₀.pr_le_add (by grind [DeMorganFormula.eval]))

/-- An AND gate divides the zeros between its children. -/
theorem harm_and (E : (ι → Bool) → Prop) (F G : DeMorganFormula ι) :
    harm P₁ P₀ A B (F.and G) ≤ harm P₁ P₀ A (fun x => B x ∧ E x) F + harm P₁ P₀ A (fun x => B x ∧ ¬ E x) G := by
  unfold harm
  rw [add_add_add_comm]
  exact add_le_add (P₁.pr_le_add (by grind [DeMorganFormula.eval])) (P₀.pr_le_add (by grind [DeMorganFormula.eval]))

/-- Cauchy–Schwarz for two terms. -/
theorem sqrt_mul_add_sqrt_mul_le (a b : ℕ) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    √(a * p) + √(b * q) ≤ √((a + b : ℕ) * (p + q)) := by
  simpa [Real.sqrt_mul', hp, hq, add_nonneg] using
    Real.sum_sqrt_mul_sqrt_le univ (f := ![a, b]) (g := ![p, q]) (by simp) (by simp [hp, hq])

/-- Let `G` separate `A` from `B`. Each block can be removed from `G` in such a way that the harms add up to at most
`√(size · Pr[A] · Pr[B])`. -/
theorem exists_removals (block : ι → Option κ) (G : DeMorganFormula ι) (hA : ∀ x, A x → G.eval x = true)
    (hB : ∀ x, B x → G.eval x = false) :
    ∃ G' : κ → DeMorganFormula ι, (∀ j, (G' j).size ≤ G.size) ∧ (∀ j, DependsOn (G' j).eval {v | block v ≠ some j}) ∧
      ∑ j, harm P₁ P₀ A B (G' j) ≤ √(G.size * (P₁.pr A * P₀.pr B)) := by
  classical
  have area (A B : (ι → Bool) → Prop) : 0 ≤ P₁.pr A * P₀.pr B := mul_nonneg (P₁.pr_nonneg A) (P₀.pr_nonneg B)
  induction G generalizing A B with
  | const b =>
    exact ⟨fun _ => .const b, fun _ => le_rfl, fun _ _ _ _ => rfl, by simp [harm_eq_zero P₁ P₀ hA hB, DeMorganFormula.size]⟩
  | lit v b =>
    obtain ⟨c, hc⟩ := exists_harm_const_le P₁ P₀ A B
    refine ⟨fun j => if block v = some j then .const c else .lit v b, fun j => ?_, fun j x y same => ?_, ?_⟩
    · by_cases h : block v = some j <;> simp [h, DeMorganFormula.size]
    · by_cases h : block v = some j <;> simp [h, DeMorganFormula.eval, same v]
    · cases block v <;> simp [apply_ite (harm P₁ P₀ A B), harm_eq_zero P₁ P₀ hA hB, DeMorganFormula.size, hc]
  | or F G hF hG =>
    obtain ⟨F', sizeF, ignoreF, harmF⟩ := hF (A := fun x => A x ∧ F.eval x = true) (B := B) (fun _ h => h.2)
      fun x h => (Bool.or_eq_false_iff.1 (hB x h)).1
    obtain ⟨G', sizeG, ignoreG, harmG⟩ := hG (A := fun x => A x ∧ ¬ F.eval x = true) (B := B)
      (fun x h => by simpa [DeMorganFormula.eval, h.2] using hA x h.1) fun x h => (Bool.or_eq_false_iff.1 (hB x h)).2
    refine ⟨fun j => (F' j).or (G' j), fun j => add_le_add (sizeF j) (sizeG j),
      fun j x y h => congrArg₂ or (ignoreF j h) (ignoreG j h), ?_⟩
    rw [← P₁.pr_and_add_pr_and_not A (F.eval · = true), add_mul]
    exact (sum_le_sum fun j _ => harm_or P₁ P₀ (F.eval · = true) _ _).trans <| sum_add_distrib.trans_le <|
      (add_le_add harmF harmG).trans (sqrt_mul_add_sqrt_mul_le _ _ (area _ _) (area _ _))
  | and F G hF hG =>
    obtain ⟨F', sizeF, ignoreF, harmF⟩ := hF (A := A) (B := fun x => B x ∧ F.eval x = false)
      (fun x h => (Bool.and_eq_true_iff.1 (hA x h)).1) fun _ h => h.2
    obtain ⟨G', sizeG, ignoreG, harmG⟩ := hG (A := A) (B := fun x => B x ∧ ¬ F.eval x = false)
      (fun x h => (Bool.and_eq_true_iff.1 (hA x h)).2) fun x h => (Bool.and_eq_false_iff.1 (hB x h.1)).resolve_left h.2
    refine ⟨fun j => (F' j).and (G' j), fun j => add_le_add (sizeF j) (sizeG j),
      fun j x y h => congrArg₂ and (ignoreF j h) (ignoreG j h), ?_⟩
    rw [← P₀.pr_and_add_pr_and_not B (F.eval · = false), mul_add (P₁.pr A)]
    exact (sum_le_sum fun j _ => harm_and P₁ P₀ (F.eval · = false) _ _).trans <| sum_add_distrib.trans_le <|
      (add_le_add harmF harmG).trans (sqrt_mul_add_sqrt_mul_le _ _ (area _ _) (area _ _))

/-- **Lemma 10.4.** Let `P₁` and `P₀` be laws on the ones and the zeros of a formula with `L` leaves. For one of any `N` disjoint
blocks of variables, a formula that is no larger ignores the block and has advantage `1 - √L / N`. -/
theorem exists_remove_block [Nonempty κ] (block : ι → Option κ) (G : DeMorganFormula ι)
    (h₁ : ∀ x ∈ P₁.support, G.eval x = true) (h₀ : ∀ x ∈ P₀.support, G.eval x = false) :
    ∃ (j : κ) (G' : DeMorganFormula ι), G'.size ≤ G.size ∧ DependsOn G'.eval {v | block v ≠ some j} ∧
      1 - √G.size / Fintype.card κ ≤ P₁.pr (G'.eval · = true) - P₀.pr (G'.eval · = true) := by
  obtain ⟨G', size, ignore, total⟩ := exists_removals P₁ P₀ block G h₁ h₀
  rw [Law.pr_eq_one_iff.2 fun _ h => h, Law.pr_eq_one_iff.2 fun _ h => h, mul_one, mul_one] at total
  obtain ⟨j, -, light⟩ := exists_le_of_sum_le (g := fun _ => √G.size / Fintype.card κ) univ_nonempty
    (total.trans_eq (by rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]))
  rw [harm, P₁.pr_congr_support (F := fun x => ¬ (G' j).eval x = true) (by simp +contextual),
    P₀.pr_congr_support (F := fun x => (G' j).eval x = true) (by simp +contextual), Law.pr_not] at light
  exact ⟨j, G' j, size j, ignore j, by linarith⟩

/-- **Khrapchenko's bound** is the case where the missing block leaves no information: parity needs `N²` leaves. -/
theorem khrapchenko (N : ℕ) : N ^ 2 ≤ L fun x : Fin N → Bool => decide (∑ i, toF2 (x i) = 1) := by
  rcases N.eq_zero_or_pos with rfl | pos
  · simp
  have : Nonempty (Fin N) := ⟨⟨0, pos⟩⟩
  obtain ⟨G, hG, size⟩ := exists_size_eq fun x : Fin N → Bool => decide (∑ i, toF2 (x i) = 1)
  let P (μ : F2) : Law (Fin N → Bool) := (sharing (Fin N) μ).map fun σ i => decide (σ i = 1)
  have value (μ : F2) (x) (hx : x ∈ (P μ).support) : G.eval x = decide (μ = 1) := by
    obtain ⟨σ, hσ, rfl⟩ := Law.mem_support_map.1 hx
    simp only [hG, toF2_decide, sum_of_mem_sharing hσ]
  obtain ⟨j, G', -, ignore, advantage⟩ := exists_remove_block (P 1) (P 0) some G (value 1) (value 0)
  have blind : (P 1).pr (G'.eval · = true) = (P 0).pr (G'.eval · = true) := by
    simp only [P, sharing_eq j, law_map, pr_law]
    exact Law.pr_congr _ fun σ => Bool.eq_iff_iff.1 (ignore fun v hv => by simp [show v ≠ j by simpa using hv])
  rw [blind, sub_self, sub_nonpos, Fintype.card_fin, one_le_div (by positivity), Real.le_sqrt (by positivity) (by positivity),
    size] at advantage
  exact_mod_cast advantage

end KRW
