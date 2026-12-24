import Vrf.Vole.Aes.Proof.Spread
/-! # Fact 3: arguments of nodes at one level below a seed

Chances are summed over all seeds at the node, so they are X times those for a uniform seed. -/
noncomputable section
namespace Vrf.Vole.Aes
open Classical Finset Function
open scoped BigOperators
variable {Ω A Com : Type} [Fintype Ω] {tab : Ω → Tab A Com} {D : ℕ} {p q : ℝ} {k : ℕ}

/-- The tables with another function at level t, or another commitment. -/
def Tab.setG (w : Tab A Com) (t : ℕ) (g : A → A) : Tab A Com := ⟨update w.G t g, w.C⟩
def Tab.setC (w : Tab A Com) (c : A → Com) : Tab A Com := ⟨w.G, c⟩
theorem Rand.cond (H : Rand tab D p q k) (S : Option ℕ → Prop) {f h : Tab A Com → ℝ}
    (e : ∀ w, 𝔼 ω', f (w.mix S (tab ω')) ≤ h w) : 𝔼 ω, f (tab ω) ≤ 𝔼 ω, h (tab ω) := by
  rw [H.law S f]; exact expect_le_expect fun ω _ => e _
theorem Rand.condG (H : Rand tab D p q k) (t : ℕ) {f h : Tab A Com → ℝ}
    (e : ∀ w, 𝔼 ω', f (w.setG t ((tab ω').G t)) ≤ h w) : 𝔼 ω, f (tab ω) ≤ 𝔼 ω, h (tab ω) := by
  refine H.cond (· = some t) fun w => le_of_eq_of_le (expect_congr rfl fun ω _ => ?_) (e w)
  congr 1; simp only [Tab.mix, Tab.setG, Option.some.injEq, reduceCtorEq, if_false]; congr 1
  funext s; by_cases c : s = t <;> simp [c]
theorem Rand.condC (H : Rand tab D p q k) {f h : Tab A Com → ℝ}
    (e : ∀ w, 𝔼 ω', f (w.setC (tab ω').C) ≤ h w) : 𝔼 ω, f (tab ω) ≤ 𝔼 ω, h (tab ω) := by
  refine H.cond (· = none) fun w => le_of_eq_of_le (expect_congr rfl fun ω _ => ?_) (e w)
  congr 1; simp [Tab.mix, Tab.setC]
theorem Rand.prG (H : Rand tab D p q k) (t : ℕ) {E : Tab A Com → Prop} {h : Tab A Com → ℝ}
    (e : ∀ w, pr (fun ω' => E (w.setG t ((tab ω').G t))) ≤ h w) : pr (fun ω => E (tab ω)) ≤ 𝔼 ω, h (tab ω) :=
  H.condG t (f := fun w => if E w then 1 else 0) e
theorem Rand.prC (H : Rand tab D p q k) {E : Tab A Com → Prop} {h : Tab A Com → ℝ}
    (e : ∀ w, pr (fun ω' => E (w.setC (tab ω').C)) ≤ h w) : pr (fun ω => E (tab ω)) ≤ 𝔼 ω, h (tab ω) :=
  H.condC (f := fun w => if E w then 1 else 0) e
def ind (P : Prop) : ℝ := if P then 1 else 0
theorem ind_nonneg (P : Prop) : 0 ≤ ind P := by unfold ind; positivity
theorem ind_pos {P : Prop} (h : P) : ind P = 1 := if_pos h
theorem ind_neg {P : Prop} (h : ¬ P) : ind P = 0 := if_neg h
theorem expect_ind (E : Ω → Prop) : 𝔼 ω, ind (E ω) = pr E := rfl
theorem expect_one [Nonempty Ω] (a b : ℝ) (E : Ω → Prop) : 𝔼 ω, (a + b * ind (E ω)) = a + b * pr E := by
  simp only [expect_add_distrib, ← mul_expect, expect_ind, expect_const univ_nonempty]
theorem expect_two [Nonempty Ω] (a b : ℝ) (E E' : Ω → Prop) :
    𝔼 ω, (a + b * (ind (E ω) + ind (E' ω))) = a + b * (pr E + pr E') := by
  simp only [expect_add_distrib, ← mul_expect, expect_ind, expect_const univ_nonempty]

variable [AddCommGroup A] (F : Form A)
theorem Spread.add_two [Fintype A] {g : Ω → A → A} (h : Spread g p 4) {a b : A} (c c' : A) (n : a ≠ b) :
    pr (fun ω => g ω a + c = g ω b + c') ≤ Fintype.card A * p ^ 2 :=
  le_trans (pr_mono fun _ h => eq_sub_of_add_eq h.symm) (h.tied_two (by omega) (fun y => y + c - c') n)
theorem Spread.add_three [Fintype A] {g : Ω → A → A} (h : Spread g p 4) {a b d : A} (c c' c'' : A) (n : a ≠ b) (n' : a ≠ d)
    (n'' : b ≠ d) : pr (fun ω => g ω a + c = g ω b + c' ∧ g ω a + c = g ω d + c'') ≤ Fintype.card A * p ^ 3 :=
  le_trans (pr_mono fun _ h => ⟨eq_sub_of_add_eq h.1.symm, eq_sub_of_add_eq h.2.symm⟩)
    (h.tied_three (by omega) (fun y => y + c - c') (fun y => y + c - c'') n n' n'')
theorem Form.arg_congr {w w' : Tab A Com} (π : List Bool) (u : A) (ρ : List Bool)
    (h : ∀ t < ρ.length + π.length, w.G t = w'.G t) : F.arg w π u ρ = F.arg w' π u ρ := by
  induction ρ with
  | nil => rfl
  | cons b ρ ih =>
    simp only [Form.arg, Form.step, List.length_cons] at h ⊢
    rw [ih fun t ht => h t (by omega), h _ (by simp)]
theorem Form.arg_setG (w : Tab A Com) (π : List Bool) (u : A) (b : Bool) (ρ : List Bool) {t : ℕ} (e : t = ρ.length + π.length)
    (g : A → A) : F.arg (w.setG t g) π u (b :: ρ) = g (F.arg w π u ρ) + (F.φ b (F.arg w π u ρ) + F.κ (b :: (ρ ++ π))) := by
  rw [Form.arg, F.arg_congr (w' := w) π u ρ fun s hs => by simp [Tab.setG, update_of_ne (show s ≠ t by omega)]]
  simp [Form.step, Tab.setG, e, add_assoc]
theorem Form.cross {b b' : Bool} (n : b ≠ b') (c c' : A) : ∃ z, ∀ v, F.φ b v + c = F.φ b' v + c' → v = z := by
  by_cases e : ∃ v, F.φ b v + c = F.φ b' v + c'
  · obtain ⟨z, hz⟩ := e
    refine ⟨z, fun v hv => F.sides ?_⟩
    cases b <;> cases b' <;> simp at n ⊢
    · rw [sub_eq_sub_iff_add_eq_add, ← add_left_inj (c + c')]; grind
    · rw [sub_eq_sub_iff_add_eq_add, ← add_left_inj (c + c')]; grind
  · exact ⟨0, fun v hv => (e ⟨v, hv⟩).elim⟩
/-- Children of distinct places whose parents have one argument meet at one value of it at most. -/
theorem Form.meet {b b' : Bool} {σ σ' : List Bool} (n : b :: σ ≠ b' :: σ') (l : σ.length = σ'.length) (d : σ.length < F.D) :
    ∃ z, ∀ v, F.φ b v + F.κ (b :: σ) = F.φ b' v + F.κ (b' :: σ') → v = z := by
  by_cases e : b = b'
  · subst e; exact ⟨0, fun v hv => (n (by rw [F.apart b _ _ l d (add_left_cancel hv)])).elim⟩
  · exact F.cross e _ _

variable [Fintype A] [Nonempty Ω] {F} (H : Rand tab F.D p q k) (hp : 0 ≤ p) (one : 1 ≤ Fintype.card A * p)
  {π : List Bool} (hπ : π ≠ [])
include H hp one hπ
/-- Each node has a uniform argument. -/
theorem fact3_uniform (ρ : List Bool) (d : ρ.length + π.length ≤ F.D) (a : A) :
    ∑ u, pr (fun ω => F.arg (tab ω) π u ρ = a) ≤ Fintype.card A * p := by
  have := List.length_pos_iff.2 hπ
  cases ρ with
  | nil =>
    refine le_trans (le_of_eq ?_) one
    simp only [Form.arg]
    rw [sum_eq_single a (fun b _ n => pr_false fun _ => n) (by simp)]; exact pr_true fun _ => rfl
  | cons b ρ =>
    simp only [List.length_cons] at d
    refine le_trans (sum_le_sum fun u _ => (?_ : _ ≤ p)) (by simp)
    refine (H.prG (ρ.length + π.length) (E := fun w => F.arg w π u (b :: ρ) = a) (h := fun _ => p) fun w => ?_).trans (by simp)
    simp only [F.arg_setG w π u b ρ rfl, ← eq_sub_iff_add_eq]
    exact (H.node _ (by omega) (by omega)).one (by omega) _ _
/-- Two nodes have equal arguments. -/
theorem fact3_two {ρ ρ' : List Bool} (n : ρ ≠ ρ') (l : ρ.length = ρ'.length) (d : ρ.length + π.length ≤ F.D) :
    ∑ u, pr (fun ω => F.arg (tab ω) π u ρ = F.arg (tab ω) π u ρ') ≤ 2 * (Fintype.card A * p) ^ 2 := by
  have := List.length_pos_iff.2 hπ
  obtain _ | ⟨b, σ⟩ := ρ <;> obtain _ | ⟨b', σ'⟩ := ρ' <;> simp only [List.length_cons, List.length_nil] at l d <;> try omega
  · exact (n rfl).elim
  obtain ⟨z, hz⟩ := F.meet (b := b) (b' := b') (σ := σ ++ π) (σ' := σ' ++ π) (by simpa using n) (by simp; omega) (by simp; omega)
  have key (u) : pr (fun ω => F.arg (tab ω) π u (b :: σ) = F.arg (tab ω) π u (b' :: σ')) ≤
      Fintype.card A * p ^ 2 + 1 * pr (fun ω => F.arg (tab ω) π u σ = z) := by
    rw [← expect_one]
    refine H.prG (σ.length + π.length) (E := fun w => F.arg w π u (b :: σ) = F.arg w π u (b' :: σ'))
      (h := fun w => Fintype.card A * p ^ 2 + 1 * ind (F.arg w π u σ = z)) fun w => ?_
    simp only [F.arg_setG w π u b σ rfl, F.arg_setG w π u b' σ' (show σ.length + π.length = _ by omega)]
    by_cases e : F.arg w π u σ = F.arg w π u σ'
    · by_cases e' : F.arg w π u σ = z
      · rw [ind_pos e']; exact pr_le_one.trans (by simp; positivity)
      · rw [pr_false fun ω h => e' (hz _ (by rw [← e] at h; exact add_left_cancel h)), ind_neg e']; positivity
    · exact ((H.node _ (by omega) (by omega)).add_two _ _ e).trans (le_add_of_nonneg_right (mul_nonneg zero_le_one (ind_nonneg _)))
  refine (sum_le_sum fun u _ => key u).trans ?_
  have := fact3_uniform H hp one hπ σ (by omega) z
  simp only [one_mul, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  nlinarith
theorem fact3_side {b b' : Bool} {σ₁ σ₂ σ₃ : List Bool} (n : σ₁ ≠ σ₂) (n₁ : b :: σ₁ ≠ b' :: σ₃) (n₂ : b :: σ₂ ≠ b' :: σ₃)
    (l : σ₁.length = σ₂.length) (l' : σ₁.length = σ₃.length) (d : σ₁.length + 1 + π.length ≤ F.D) :
    ∑ u, pr (fun ω => F.arg (tab ω) π u (b :: σ₁) = F.arg (tab ω) π u (b :: σ₂) ∧
      F.arg (tab ω) π u (b :: σ₁) = F.arg (tab ω) π u (b' :: σ₃)) ≤ 3 * (Fintype.card A * p) ^ 2 * p := by
  have := List.length_pos_iff.2 hπ
  obtain ⟨z, hz⟩ := F.meet (σ := σ₁ ++ π) (σ' := σ₃ ++ π) (b := b) (b' := b') (by simpa using n₁) (by simp; omega) (by simp; omega)
  obtain ⟨z', hz'⟩ := F.meet (σ := σ₂ ++ π) (σ' := σ₃ ++ π) (b := b) (b' := b') (by simpa using n₂) (by simp; omega) (by simp; omega)
  have key (u) : pr (fun ω => F.arg (tab ω) π u (b :: σ₁) = F.arg (tab ω) π u (b :: σ₂) ∧
      F.arg (tab ω) π u (b :: σ₁) = F.arg (tab ω) π u (b' :: σ₃)) ≤ Fintype.card A * p ^ 3 + Fintype.card A * p ^ 2 *
      (pr (fun ω => F.arg (tab ω) π u σ₁ = z) + pr fun ω => F.arg (tab ω) π u σ₂ = z') := by
    rw [← expect_two]
    refine H.prG (σ₁.length + π.length) (E := fun w => F.arg w π u (b :: σ₁) = F.arg w π u (b :: σ₂) ∧
      F.arg w π u (b :: σ₁) = F.arg w π u (b' :: σ₃))
      (h := fun w => Fintype.card A * p ^ 3 + Fintype.card A * p ^ 2 * (ind (F.arg w π u σ₁ = z) + ind (F.arg w π u σ₂ = z'))) fun w => ?_
    simp only [F.arg_setG w π u b σ₁ rfl, F.arg_setG w π u b σ₂ (show σ₁.length + π.length = _ by omega),
      F.arg_setG w π u b' σ₃ (show σ₁.length + π.length = _ by omega)]
    have N := H.node (σ₁.length + π.length) (by omega) (by omega)
    generalize F.arg w π u σ₁ = v₁, F.arg w π u σ₂ = v₂, F.arg w π u σ₃ = v₃
    have i₁ := ind_nonneg (v₁ = z); have i₂ := ind_nonneg (v₂ = z')
    by_cases e : v₁ = v₂
    · subst e
      rw [pr_false fun ω h => n (List.append_cancel_right
        (F.apart b _ _ (by simp; omega) (by simp; omega) (add_left_cancel (add_left_cancel h.1))))]
      positivity
    have two := N.add_two (F.φ b v₁ + F.κ (b :: (σ₁ ++ π))) (F.φ b v₂ + F.κ (b :: (σ₂ ++ π))) e
    have nn : (0 : ℝ) ≤ Fintype.card A * p ^ 2 := by positivity
    have nn' : (0 : ℝ) ≤ Fintype.card A * p ^ 3 := by positivity
    by_cases e₁ : v₁ = v₃
    · subst e₁
      by_cases c : v₁ = z
      · refine (pr_mono fun ω h => h.1).trans (two.trans ?_); rw [ind_pos c]; nlinarith
      · rw [pr_false fun ω h => c (hz _ (add_left_cancel h.2))]; positivity
    by_cases e₂ : v₂ = v₃
    · subst e₂
      by_cases c : v₂ = z'
      · refine (pr_mono fun ω h => h.1).trans (two.trans ?_); rw [ind_pos c]; nlinarith
      · rw [pr_false fun ω h => c (hz' _ (add_left_cancel (h.1.symm.trans h.2)))]; positivity
    exact (N.add_three _ _ _ e e₁ e₂).trans (le_add_of_nonneg_right (by positivity))
  refine (sum_le_sum fun u _ => key u).trans ?_
  have h₁ := fact3_uniform H hp one hπ σ₁ (by omega) z
  have h₂ := fact3_uniform H hp one hπ σ₂ (by omega) z'
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  calc _ ≤ Fintype.card A * (Fintype.card A * p ^ 3) + Fintype.card A * p ^ 2 * (Fintype.card A * p + Fintype.card A * p) := by gcongr
    _ = _ := by ring
/-- Three nodes have equal arguments. -/
theorem fact3_three {ρ₁ ρ₂ ρ₃ : List Bool} (n : ρ₁ ≠ ρ₂) (n₁ : ρ₁ ≠ ρ₃) (n₂ : ρ₂ ≠ ρ₃) (l : ρ₁.length = ρ₂.length)
    (l' : ρ₁.length = ρ₃.length) (d : ρ₁.length + π.length ≤ F.D) :
    ∑ u, pr (fun ω => F.arg (tab ω) π u ρ₁ = F.arg (tab ω) π u ρ₂ ∧ F.arg (tab ω) π u ρ₁ = F.arg (tab ω) π u ρ₃) ≤
      3 * (Fintype.card A * p) ^ 2 * p := by
  obtain _ | ⟨b₁, σ₁⟩ := ρ₁ <;> obtain _ | ⟨b₂, σ₂⟩ := ρ₂ <;> obtain _ | ⟨b₃, σ₃⟩ := ρ₃ <;>
    simp only [List.length_cons, List.length_nil] at l l' d <;> try omega
  · exact (n rfl).elim
  by_cases e : b₁ = b₂
  · subst e; exact fact3_side H hp one hπ (by simpa using n) n₁ n₂ (by omega) (by omega) d
  by_cases e' : b₁ = b₃
  · subst e'
    exact (sum_le_sum fun u _ => pr_mono fun ω h => h.symm).trans
      (fact3_side H hp one hπ (by simpa using n₁) n n₂.symm (by omega) (by omega) d)
  obtain rfl : b₂ = b₃ := by revert e e'; cases b₁ <;> cases b₂ <;> cases b₃ <;> simp
  exact (sum_le_sum fun u _ => pr_mono fun ω h => ⟨h.1.symm.trans h.2, h.1.symm⟩).trans
    (fact3_side H hp one hπ (by simpa using n₂) n.symm n₁.symm (by omega) (by omega) (by omega))
/-- Two nodes have given arguments. -/
theorem fact3_given {ρ ρ' : List Bool} (n : ρ ≠ ρ') (l : ρ.length = ρ'.length) (d : ρ.length + π.length ≤ F.D) (a a' : A) :
    ∑ u, pr (fun ω => F.arg (tab ω) π u ρ = a ∧ F.arg (tab ω) π u ρ' = a') ≤ 3 * (Fintype.card A * p) ^ 2 * p := by
  have := List.length_pos_iff.2 hπ
  obtain _ | ⟨b, σ⟩ := ρ <;> obtain _ | ⟨b', σ'⟩ := ρ' <;> simp only [List.length_cons, List.length_nil] at l d <;> try omega
  · exact (n rfl).elim
  have key (E : A → Tab A Com → Prop) (hE : ∀ u w y, F.arg w π u σ = F.arg w π u σ' →
      y + (F.φ b (F.arg w π u σ) + F.κ (b :: (σ ++ π))) = a → y + (F.φ b' (F.arg w π u σ) + F.κ (b' :: (σ' ++ π))) = a' → E u w)
      (s : ∑ u, pr (fun ω => E u (tab ω)) ≤ 2 * (Fintype.card A * p) ^ 2) :
      ∑ u, pr (fun ω => F.arg (tab ω) π u (b :: σ) = a ∧ F.arg (tab ω) π u (b' :: σ') = a') ≤ 3 * (Fintype.card A * p) ^ 2 * p := by
    have key (u) : pr (fun ω => F.arg (tab ω) π u (b :: σ) = a ∧ F.arg (tab ω) π u (b' :: σ') = a') ≤
        p ^ 2 + p * pr (fun ω => E u (tab ω)) := by
      rw [← expect_one]
      refine H.prG (σ.length + π.length) (E := fun w => F.arg w π u (b :: σ) = a ∧ F.arg w π u (b' :: σ') = a')
        (h := fun w => p ^ 2 + p * ind (E u w)) fun w => ?_
      simp only [F.arg_setG w π u b σ rfl, F.arg_setG w π u b' σ' (show σ.length + π.length = _ by omega)]
      have N := H.node (σ.length + π.length) (by omega) (by omega)
      by_cases e : F.arg w π u σ = F.arg w π u σ'
      · by_cases e' : E u w
        · refine le_trans (pr_mono fun ω h => eq_sub_of_add_eq h.1) ((N.one (by omega) _ _).trans ?_)
          simp [ind_pos e']; positivity
        · rw [pr_false fun ω h => e' (hE u w _ e h.1 (by rw [← e] at h; exact h.2)), ind_neg e']; positivity
      · exact le_trans (pr_mono fun ω h => ⟨eq_sub_of_add_eq h.1, eq_sub_of_add_eq h.2⟩)
          ((N.two (by omega) _ _ e).trans (le_add_of_nonneg_right (mul_nonneg hp (ind_nonneg _))))
    refine (sum_le_sum fun u _ => key u).trans ?_
    simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
    have : Fintype.card A * p ≤ (Fintype.card A * p) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left s hp, mul_le_mul_of_nonneg_left this hp]
  by_cases e : b = b'
  · subst e
    exact key (fun u w => F.arg w π u σ = F.arg w π u σ') (fun _ _ _ h _ _ => h)
      (fact3_two H hp one hπ (by simpa using n) (by omega) (by omega))
  · obtain ⟨z, hz⟩ := F.cross e (F.κ (b :: (σ ++ π)) + a') (F.κ (b' :: (σ' ++ π)) + a)
    refine key (fun u w => F.arg w π u σ = z) (fun u w y _ h h' => hz _ (by rw [← h, ← h']; abel)) ?_
    have := fact3_uniform H hp one hπ σ (by omega) z
    nlinarith
end Vrf.Vole.Aes
