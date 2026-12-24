import Vrf.Vole.Aes.Proof.Fact2Rows
/-! # The three properties of an ordinary tree, at one node -/
noncomputable section
namespace Vrf.Vole.Aes
open Classical Finset Function
open scoped BigOperators
variable {Ω A Com : Type} [Fintype Ω] [AddCommGroup A] [Fintype A] {F : Form A} {tab : Ω → Tab A Com} {p q : ℝ} {k : ℕ}
  [Nonempty Ω] {h M : ℕ} {π : List Bool}

/-- The arguments that have a twin. -/
def Form.paired (F : Form A) (w : Tab A Com) (h : ℕ) (π : List Bool) : Finset A := {a | 2 ≤ F.cls w h π a}
theorem paired_sq {w : Tab A Com} (c : ∀ u, F.cls w h π u ≤ 2) :
    #(F.paired w h π) ^ 2 ≤ #(apartPairs (F.Same w h π)) + 2 * #(F.twins w h π) := by
  set B := F.paired w h π
  have ex (a) : ∃ b, a ∈ B → b ≠ a ∧ F.Same w h π a b := by
    by_cases m : a ∈ B
    · obtain ⟨v, hv, n⟩ := exists_mem_ne (s := ({v | F.Same w h π a v} : Finset A)) (mem_filter.1 m).2 a
      exact ⟨v, fun _ => ⟨n, by simpa using hv⟩⟩
    · exact ⟨a, fun m' => (m m').elim⟩
  choose par hpar using ex
  have uniq {a b} (m : a ∈ B) (s : F.Same w h π a b) : b = a ∨ b = par a := by
    by_contra! n
    exact (c a).not_gt (two_lt_card_iff.2 ⟨a, par a, b, by simpa using F.same_refl .., by simpa using (hpar a m).2,
      by simpa using s, (hpar a m).1.symm, n.1.symm, n.2.symm⟩)
  have one : #B ≤ #(F.twins w h π) := card_le_card_of_injOn (fun a => (a, par a))
    (fun a m => by simpa [Form.twins] using ⟨(hpar a m).1.symm, (hpar a m).2⟩) fun a _ b _ e => (Prod.ext_iff.1 e).1
  have near : #{z ∈ B ×ˢ B | z.2 = z.1 ∨ z.2 = par z.1} ≤ #B + #B := by
    refine le_trans (card_le_card (t := B.image (fun a => (a, a)) ∪ B.image fun a => (a, par a)) ?_)
      ((card_union_le ..).trans (add_le_add card_image_le card_image_le))
    rintro ⟨a, b⟩ hz
    simp only [mem_filter, mem_product] at hz
    obtain ⟨⟨m, -⟩, rfl | rfl⟩ := hz <;> simp [m]
  have far : #{z ∈ B ×ˢ B | ¬ (z.2 = z.1 ∨ z.2 = par z.1)} ≤ #(apartPairs (F.Same w h π)) := by
    refine card_le_card_of_injOn (fun z => ((z.1, par z.1), (z.2, par z.2))) ?_ fun z _ z' _ e => ?_
    · rintro ⟨a, b⟩ hz
      simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at hz
      obtain ⟨⟨m, m'⟩, n⟩ := hz
      have s := F.same_symm (hpar b m').2
      simp only [apartPairs, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      exact ⟨(hpar a m).1.symm, fun e => n (.inl e.symm), fun e => n (uniq m (e ▸ s)), fun e => n (.inr e.symm),
        fun e => n (uniq m (F.same_trans (hpar a m).2 (e ▸ s))), (hpar b m').1.symm, (hpar a m).2, (hpar b m').2⟩
    · simp only [Prod.mk.injEq] at e; exact Prod.ext e.1.1 e.2.1
  have := card_filter_add_card_filter_not (s := B ×ˢ B) fun z => z.2 = z.1 ∨ z.2 = par z.1
  rw [card_product] at this; rw [sq]; omega

variable (H : Rand tab F.D p q k) (hp : 0 ≤ p)
include H
theorem paired_mean (a : F.At 1 π) : 𝔼 ω, ind (F.Cap (tab ω) M 0 ∧ F.Cap (tab ω) 2 1) * (#(F.paired (tab ω) 1 π) : ℝ) ^ 2 ≤
    ((Fintype.card A * p * M) ^ 2) ^ 2 + 2 * (Fintype.card A * p * M) ^ 2 := by
  calc _ ≤ 𝔼 ω, (ind (F.Cap (tab ω) M 0) * #(apartPairs (F.Same (tab ω) 1 π)) +
        2 * (ind (F.Cap (tab ω) M 0) * #(F.twins (tab ω) 1 π))) := by
        refine expect_le_expect fun ω _ => ind_mul_le (fun c => ?_) (by have := ind_nonneg (F.Cap (tab ω) M 0); positivity)
        rw [ind_pos c.1, one_mul, one_mul]; exact_mod_cast paired_sq (c.2 π a)
    _ ≤ _ := by
        rw [expect_add_distrib, ← mul_expect]; gcongr
        exacts [twig_square H a, twig_mean H a]
variable (one : 1 ≤ Fintype.card A * p) (a : F.At h π)
include hp one a
/-- Property 1: two given twigs below a seed both have twins. -/
theorem prop_twins (h2 : 2 ≤ h) {ρ ρ' : List Bool} (l : ρ.length = h - 1) (l' : ρ'.length = h - 1) (n : ρ ≠ ρ') :
    ∑ u, pr (fun ω => (F.Cap (tab ω) M 0 ∧ F.Cap (tab ω) 2 1) ∧ F.arg (tab ω) π u ρ ∈ F.paired (tab ω) 1 (ρ ++ π) ∧
      F.arg (tab ω) π u ρ' ∈ F.paired (tab ω) 1 (ρ' ++ π)) ≤
    3 * (Fintype.card A * p) ^ 2 * p * (((Fintype.card A * p * M) ^ 2) ^ 2 + 2 * (Fintype.card A * p * M) ^ 2) := by
  have d := a.1
  let S (o : Option ℕ) : Prop := o = none ∨ o = some (F.D - 1)
  have C (w w' : Tab A Com) : (w.mix S w').C = w'.C := by simp [Tab.mix, S]
  have cap (w w' : Tab A Com) (m j) (hj : j ≤ 1) : F.Cap (w.mix S w') m j ↔ F.Cap w' m j :=
    F.cap_congr (C w w') m j fun t _ _ => by simp [Tab.mix, S, show t = F.D - 1 by omega]
  have arg (w w' : Tab A Com) (u) {σ : List Bool} (e : σ.length = h - 1) : F.arg (w.mix S w') π u σ = F.arg w π u σ :=
    F.arg_congr π u σ fun t _ => by simp [Tab.mix, S, show t ≠ F.D - 1 by omega]
  have pair (w w' : Tab A Com) {σ : List Bool} (e : σ.length = h - 1) : F.paired (w.mix S w') 1 (σ ++ π) = F.paired w' 1 (σ ++ π) := by
    have := F.same_congr (C w w') 1 (σ ++ π) fun t h1 h2 => by
      simp only [List.length_append] at h1 h2; simp [Tab.mix, S, show t = F.D - 1 by omega]
    have c : F.cls (w.mix S w') 1 (σ ++ π) = F.cls w' 1 (σ ++ π) := by funext a; unfold Form.cls; rw [this]
    unfold Form.paired; rw [c]
  let P (ω) := F.Cap (tab ω) M 0 ∧ F.Cap (tab ω) 2 1
  let B (σ ω) := F.paired (tab ω) 1 (σ ++ π)
  have at' {σ : List Bool} (e : σ.length = h - 1) : F.At 1 (σ ++ π) := ⟨by simp; omega, by simp [a.2]⟩
  calc _ ≤ ∑ u, 𝔼 ω', ind (P ω') * ∑ z ∈ B ρ ω' ×ˢ B ρ' ω', pr fun ω => F.arg (tab ω) π u ρ = z.1 ∧ F.arg (tab ω) π u ρ' = z.2 := by
        refine sum_le_sum fun u _ => ?_
        rw [← expect_ind, H.law S fun w => ind ((F.Cap w M 0 ∧ F.Cap w 2 1) ∧ F.arg w π u ρ ∈ F.paired w 1 (ρ ++ π) ∧
          F.arg w π u ρ' ∈ F.paired w 1 (ρ' ++ π)), expect_comm]
        refine expect_le_expect fun ω' _ => ?_
        simp only [cap _ _ _ 0 zero_le_one, cap _ _ _ 1 le_rfl, arg _ _ _ l, arg _ _ _ l', pair _ _ l, pair _ _ l', expect_ind]
        by_cases c : P ω'
        · rw [ind_pos c, one_mul]
          exact pr_union _ _ fun ω e => ⟨(_, _), mem_product.2 e.2, rfl, rfl⟩
        · rw [ind_neg c, zero_mul, pr_false fun ω e => c e.1]
    _ ≤ 𝔼 ω', 3 * (Fintype.card A * p) ^ 2 * p / 2 * (ind (P ω') * (#(B ρ ω') : ℝ) ^ 2 + ind (P ω') * (#(B ρ' ω') : ℝ) ^ 2) := by
        rw [← expect_sum_comm]
        refine expect_le_expect fun ω' _ => ?_
        rw [← mul_sum, sum_comm, ← mul_add, mul_left_comm]
        refine mul_le_mul_of_nonneg_left ((sum_le_card_nsmul _ _ _ fun z _ =>
          fact3_given H hp one a.2 n (by omega) (by omega) z.1 z.2).trans ?_) (ind_nonneg _)
        rw [card_product, nsmul_eq_mul, Nat.cast_mul]
        have : 0 ≤ 3 * (Fintype.card A * p) ^ 2 * p := by positivity
        nlinarith [mul_nonneg this (sq_nonneg ((#(B ρ ω') : ℝ) - #(B ρ' ω')))]
    _ ≤ _ := by
        rw [← mul_expect, expect_add_distrib]
        refine (mul_le_mul_of_nonneg_left (add_le_add (paired_mean H (at' l)) (paired_mean H (at' l'))) (by positivity)).trans_eq ?_
        ring
variable [Fintype Com] (hq : 0 ≤ q)
include hq
/-- Property 2: three given leaves below a seed share a commitment. -/
theorem prop_three (hk : 3 ≤ k) {ρ₁ ρ₂ ρ₃ : List Bool} (l₁ : ρ₁.length = h) (l₂ : ρ₂.length = h) (l₃ : ρ₃.length = h)
    (n : ρ₁ ≠ ρ₂) (n₁ : ρ₁ ≠ ρ₃) (n₂ : ρ₂ ≠ ρ₃) :
    ∑ u, pr (fun ω => (tab ω).C (F.arg (tab ω) π u ρ₁) = (tab ω).C (F.arg (tab ω) π u ρ₂) ∧
      (tab ω).C (F.arg (tab ω) π u ρ₁) = (tab ω).C (F.arg (tab ω) π u ρ₃)) ≤
    3 * (Fintype.card A * p) ^ 2 * p + 6 * (Fintype.card A * p) ^ 2 * (Fintype.card Com * q ^ 2) +
      Fintype.card A * Fintype.card Com * q ^ 3 := by
  have d := a.1
  have key (u) : pr (fun ω => (tab ω).C (F.arg (tab ω) π u ρ₁) = (tab ω).C (F.arg (tab ω) π u ρ₂) ∧
      (tab ω).C (F.arg (tab ω) π u ρ₁) = (tab ω).C (F.arg (tab ω) π u ρ₃)) ≤
      pr (fun ω => F.arg (tab ω) π u ρ₁ = F.arg (tab ω) π u ρ₂ ∧ F.arg (tab ω) π u ρ₁ = F.arg (tab ω) π u ρ₃) +
      Fintype.card Com * q ^ 2 * (pr (fun ω => F.arg (tab ω) π u ρ₁ = F.arg (tab ω) π u ρ₂) +
        pr (fun ω => F.arg (tab ω) π u ρ₁ = F.arg (tab ω) π u ρ₃) + pr fun ω => F.arg (tab ω) π u ρ₂ = F.arg (tab ω) π u ρ₃) +
      Fintype.card Com * q ^ 3 := by
    refine (H.prC (E := fun w => w.C (F.arg w π u ρ₁) = w.C (F.arg w π u ρ₂) ∧ w.C (F.arg w π u ρ₁) = w.C (F.arg w π u ρ₃))
      (h := fun w => ind (F.arg w π u ρ₁ = F.arg w π u ρ₂ ∧ F.arg w π u ρ₁ = F.arg w π u ρ₃) + Fintype.card Com * q ^ 2 *
        (ind (F.arg w π u ρ₁ = F.arg w π u ρ₂) + ind (F.arg w π u ρ₁ = F.arg w π u ρ₃) + ind (F.arg w π u ρ₂ = F.arg w π u ρ₃)) +
        Fintype.card Com * q ^ 3) fun w => ?_).trans_eq
      (by simp only [expect_add_distrib, ← mul_expect, expect_ind, expect_const univ_nonempty])
    have arg (c σ) : F.arg (w.setC c) π u σ = F.arg w π u σ := F.arg_congr π u σ fun _ _ => rfl
    simp only [arg]; simp only [Tab.setC]
    generalize F.arg w π u ρ₁ = v₁, F.arg w π u ρ₂ = v₂, F.arg w π u ρ₃ = v₃
    have y : (0 : ℝ) ≤ Fintype.card Com * q ^ 2 := by positivity
    have y' : (0 : ℝ) ≤ Fintype.card Com * q ^ 3 := by positivity
    by_cases e : v₁ = v₂ <;> by_cases e' : v₁ = v₃
    · subst e e'; refine pr_le_one.trans ?_; simp [ind]; linarith
    · subst e
      refine le_trans (pr_mono fun ω h => h.2.symm) ((H.leaf.tied_two (by omega) id e').trans ?_); simp [ind, e']; linarith
    · subst e'
      refine le_trans (pr_mono fun ω h => h.1.symm) ((H.leaf.tied_two (by omega) id e).trans ?_); simp [ind, e, Ne.symm e]; linarith
    · by_cases e'' : v₂ = v₃
      · subst e''
        refine le_trans (pr_mono fun ω h => h.1.symm) ((H.leaf.tied_two (by omega) id e).trans ?_); simp [ind, e]; linarith
      · refine le_trans (pr_mono fun ω h => ⟨h.1.symm, h.2.symm⟩) ((H.leaf.tied_three hk id id e e' e'').trans ?_)
        simp [ind, e, e', e'']
  refine (sum_le_sum fun u _ => key u).trans ?_
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
  calc _ ≤ 3 * (Fintype.card A * p) ^ 2 * p + Fintype.card Com * q ^ 2 * (2 * (Fintype.card A * p) ^ 2 +
        2 * (Fintype.card A * p) ^ 2 + 2 * (Fintype.card A * p) ^ 2) + Fintype.card Com * (Fintype.card A * q ^ 3) := by
        gcongr
        exacts [fact3_three H hp one a.2 n n₁ n₂ (by omega) (by omega) (by omega), fact3_two H hp one a.2 n (by omega) (by omega),
          fact3_two H hp one a.2 n₁ (by omega) (by omega), fact3_two H hp one a.2 n₂ (by omega) (by omega)]
    _ = _ := by ring
omit hp one a in
/-- Property 3: x further arguments collide with the leaves below a seed. -/
theorem prop_more {x l : ℕ} (hk : 2 * x ≤ k) (hl : h ≤ l) (u : A) : pr (fun ω => ¬ F.FewMore (tab ω) x h π u) ≤
    (Fintype.card A * 2 ^ l * (Fintype.card Com * q ^ 2)) ^ x / x.factorial := by
  refine (H.prC (E := fun w => ¬ F.FewMore w x h π u) (h := fun _ => _) fun w => ?_).trans_eq (expect_const univ_nonempty _)
  have arg (c σ) : F.arg (w.setC c) π u σ = F.arg w π u σ := F.arg_congr π u σ fun _ _ => rfl
  refine le_trans (pr_mono fun ω e => ?_) ((H.leaf.more hq ((paths h).image (F.arg w π u)) hk).trans ?_)
  · simp only [Form.FewMore, arg, not_lt] at e
    rw [image_image]
    exact e.trans (card_le_card fun v hv => by
      obtain ⟨-, ρ, m, e⟩ := (@mem_filter _ _ (_) _ _).1 hv
      exact mem_filter.2 ⟨mem_univ _, _, mem_image_of_mem _ m, e⟩)
  · gcongr
    exact_mod_cast card_image_le.trans ((card_paths h).le.trans (Nat.pow_le_pow_right two_pos hl))
end Vrf.Vole.Aes
