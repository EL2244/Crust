import Vrf.Ring.Proof.PrfKeys
import Vrf.Ring.Proof.PrfRatio
/-! # Weak PRF: the chance of a bad transcript in the ideal world -/
noncomputable section
namespace Vrf.Ring
open Common Classical Function Finset Vrf.Ideal
open scoped ENNReal
variable {W₀ : Ideal.World} {A B K : Type} [Fintype A] [Fintype B] [AddCommGroup B] [AddCommGroup K] {U : ℕ}

theorem touched_card {Z A : Type} {R : Z → Type} [Fintype A] (pt : Z → Option A) (τ : Transcript R) :
    (touched pt τ).card ≤ τ.countP fun e => (pt e.1).isSome := by
  induction τ with
  | nil => simp [touched]
  | cons e τ ih =>
    rw [List.countP_cons]
    rcases h : pt e.1 with _ | a
    · refine le_trans (card_le_card fun x hx => ?_) (ih.trans le_self_add)
      simp only [mem_touched, List.mem_cons, exists_eq_or_imp, h, reduceCtorEq, false_or] at hx ⊢; exact hx
    · refine le_trans (card_le_card (t := insert a (touched pt τ)) fun x hx => ?_) ((card_insert_le _ _).trans (by simpa))
      simp only [mem_touched, List.mem_cons, exists_eq_or_imp, h, Option.some.injEq, mem_insert] at hx ⊢
      exact hx.imp_left Eq.symm
theorem entries_values (P : Equiv.Perm B) (τ : Tr W₀ A B U) :
    (touched (ptEntry P) τ).card + (touched ptValue τ).card ≤ τ.countP (countedOr ·.1) := by
  refine (add_le_add (touched_card _ τ) (touched_card _ τ)).trans ?_
  induction τ with
  | nil => simp
  | cons e τ ih =>
    obtain ⟨z, r⟩ := e
    rcases z with ((a | x | y) | z) | p' <;>
      simp [List.countP_cons, ptEntry, ptValue, countedOr, counted] at ih ⊢ <;> omega

/-- `t + 1` touched points agree under `φ` after the shift `s`. -/
def Meet {C A' : Type} [Fintype A'] [AddCommGroup C] (pt : Ask W₀ A B U → Option A') (φ : B →+ C) (g s : A' → B) (t : ℕ)
    (τ : Tr W₀ A B U) : Prop := ∃ c, t + 1 ≤ ((touched pt τ).filter fun a => φ (g a + s a) = c).card
theorem meet_two {A' : Type} [Fintype A'] {pt : Ask W₀ A B U → Option A'} {g s : A' → B} {τ : Tr W₀ A B U} {a a' : A'}
    (h : a ∈ touched pt τ) (h' : a' ∈ touched pt τ) (n : a ≠ a') (e : g a + s a = g a' + s a') :
    Meet pt (AddMonoidHom.id B) g s 1 τ :=
  ⟨g a + s a, one_lt_card.2 ⟨a, mem_filter.2 ⟨h, rfl⟩, a', mem_filter.2 ⟨h', e.symm⟩, n⟩⟩
theorem label_of_value {τ : Tr W₀ A B U} : ∀ p ∈ touched ptValue τ, p.2 ∈ touched ptLabel τ := fun p hp => by
  obtain ⟨⟨z, r⟩, m, c⟩ := mem_touched.1 hp
  rcases z with z | p'
  · cases c
  · cases c; exact mem_touched.2 ⟨_, m, rfl⟩

variable (i o : K →+ B) (H : A → B) (k : Fin U → K) (P : Equiv.Perm B) (f : Fin U × A → B) (τ : Tr W₀ A B U)
/-- Case 3 of the page, outside case 1. -/
def Third : Prop := ¬ Meet ptLabel (cls i) H (fun _ => 0) 4 τ ∧
  ((∃ x ∈ touched (ptEntry P) τ, ∃ p ∈ touched ptValue τ, H p.2 + i (k p.1) = x) ∨
    ∃ p' ∈ touched ptValue τ, ∃ p ∈ touched ptValue τ, p.1 ≠ p'.1 ∧ H p.2 + i (k p.1) = H p'.2 + i (k p'.1))
/-- Case 4 of the page, outside case 2. -/
def Fourth : Prop := ¬ Meet ptValue (cls o) f (fun _ => 0) 2 τ ∧
  ∃ x ∈ touched (ptEntry P) τ, ∃ p ∈ touched ptValue τ, f p - o (k p.1) = P x

theorem bad_cases : ind (¬ Good i o H k P f τ) ≤ ind (Meet ptLabel (AddMonoidHom.id B) H (fun _ => 0) 1 τ) +
    ind (Meet ptLabel (cls i) H (fun _ => 0) 4 τ) + ind (Meet ptValue (cls o) f (fun _ => 0) 2 τ) +
    ind (Third i H k P τ) + ind (Fourth o k P f τ) +
    ind (Meet ptValue (AddMonoidHom.id B) f (fun p => - o (k p.1)) 1 τ) := by
  refine le_trans (ind_mono fun h => ?_) ((ind_or_le _ _).trans (add_le_add_left ((ind_or_le _ _).trans (add_le_add_left
    ((ind_or_le _ _).trans (add_le_add_left ((ind_or_le _ _).trans (add_le_add_left (ind_or_le _ _) _)) _)) _)) _))
  by_contra n
  simp only [not_or, Third, Fourth, not_and] at n
  obtain ⟨⟨⟨⟨⟨n1, n2⟩, n3⟩, n4⟩, n5⟩, n6⟩ := n
  refine h ⟨fun p hp p' hp' e => ?_, fun p hp p' hp' e => ?_, fun p hp x hx => ⟨fun e => ?_, fun e => ?_⟩⟩
  · by_contra c
    by_cases j : p.1 = p'.1
    · simp only [j, add_left_inj] at e
      exact n1 (meet_two (label_of_value p hp) (label_of_value p' hp') (fun a => c (Prod.ext j a)) (by rw [e]))
    · exact (n4 n2).2 ⟨p', hp', p, hp, j, e⟩
  · by_contra c
    exact n6 (meet_two hp hp' c (by simpa only [sub_eq_add_neg] using e))
  · exact (n4 n2).1 ⟨x, hx, p, hp, e.symm⟩
  · exact n5 n3 ⟨x, hx, p, hp, e.symm⟩

variable [Fintype K] {q : ℕ}
theorem third_le (hq : τ.countP (countedOr ·.1) ≤ q) :
    mean (unif (Fin U → K)) (fun k => ind (Third i H k P τ)) ≤ q * (U * (4 * (Nat.card i.range : ℝ≥0∞)⁻¹)) := by
  by_cases h : Meet ptLabel (cls i) H (fun _ => 0) 4 τ
  · exact le_trans (mean_le _ fun k _ => (ind_neg fun c => c.1 h).le) zero_le
  · refine (mean_ind_mono _ fun k _ c => c.2).trans
      (inputs_meet i H _ _ _ label_of_value (fun c => ?_) ((entries_values P τ).trans hq))
    by_contra n; exact h ⟨c, by convert Nat.succ_le_of_lt (not_le.1 n) using 3⟩
theorem fourth_le (hq : τ.countP (countedOr ·.1) ≤ q) :
    mean (unif (Fin U → K)) (fun k => ind (Fourth o k P f τ)) ≤ q * (2 * (Nat.card o.range : ℝ≥0∞)⁻¹) := by
  by_cases h : Meet ptValue (cls o) f (fun _ => 0) 2 τ
  · exact le_trans (mean_le _ fun k _ => (ind_neg fun c => c.1 h).le) zero_le
  · refine (mean_ind_mono _ fun k _ c => c.2).trans
      (outputs_meet o f P _ _ (fun c => ?_) (le_self_add.trans ((entries_values P τ).trans hq)))
    by_contra n; exact h ⟨c, by convert Nat.succ_le_of_lt (not_le.1 n) using 3⟩

variable {D : PrfAdv (ideal W₀ A B) U A B} (hD : D.Calls countedOr q) (w : W₀.Ω)
include hD
omit [AddCommGroup K] [Fintype K] in
theorem labels_meet {C : Type} [AddCommGroup C] (φ : B →+ C) (t : ℕ) :
    mean (unif (A → B)) (fun H => mean (run (answers (W := ideal W₀ A B) ((H, P), w) f) D []) fun r =>
      ind (Meet ptLabel φ H (fun _ => 0) t r.2)) ≤ q.choose (t + 1) * (Nat.card φ.range : ℝ≥0∞)⁻¹ ^ t := by
  refine multicollision (pt := ptLabel) (g := fun H => answers (W := ideal W₀ A B) ((H, P), w) f) (fun z a h => ?_)
    (fun z H H' h => ?_) hD φ (fun _ => 0) t
  · rcases z with ((a | x | y) | z) | p' <;> first | rfl | cases h
  · rcases z with ((a | x | y) | z) | p' <;> first | rfl | exact h a rfl (by simp)
omit [AddCommGroup K] [Fintype K] in
theorem values_meet {C : Type} [AddCommGroup C] (φ : B →+ C) (s : Fin U × A → B) (t : ℕ) :
    mean (unif (Fin U × A → B)) (fun f => mean (run (answers (W := ideal W₀ A B) ((H, P), w) f) D []) fun r =>
      ind (Meet ptValue φ f s t r.2)) ≤ q.choose (t + 1) * (Nat.card φ.range : ℝ≥0∞)⁻¹ ^ t := by
  refine multicollision (pt := ptValue) (g := fun f => answers (W := ideal W₀ A B) ((H, P), w) f) (fun z a h => ?_)
    (fun z f f' h => ?_) hD φ s t
  · rcases z with z | p' <;> first | rfl | cases h
  · rcases z with z | p
    exacts [rfl, h p rfl (by simp)]

/-- The five cases together. -/
theorem bad_le : (mean (unif (A → B)) fun H => mean W₀.μ fun w => mean (unif (Fin U → K)) fun k =>
      mean (unif (Equiv.Perm B)) fun P => mean (unif (Fin U × A → B)) fun f =>
      mean (run (answers (W := ideal W₀ A B) ((H, P), w) f) D []) fun r => ind (¬ Good i o H k P f r.2)) ≤
    q.choose 2 * (Nat.card (AddMonoidHom.id B).range : ℝ≥0∞)⁻¹ ^ 1 + q.choose 5 * (Nat.card (cls i).range : ℝ≥0∞)⁻¹ ^ 4 +
    q.choose 3 * (Nat.card (cls o).range : ℝ≥0∞)⁻¹ ^ 2 + q * (U * (4 * (Nat.card i.range : ℝ≥0∞)⁻¹)) +
    q * (2 * (Nat.card o.range : ℝ≥0∞)⁻¹) + q.choose 2 * (Nat.card (AddMonoidHom.id B).range : ℝ≥0∞)⁻¹ ^ 1 := by
  refine le_trans (mean_mono _ fun H _ => mean_mono _ fun w _ => mean_mono _ fun k _ => mean_mono _ fun P _ =>
    mean_mono _ fun f _ => mean_mono _ fun r _ => bad_cases i o H k P f r.2) ?_
  simp only [mean_add]
  have cnt : ∀ g, ∀ r ∈ (run g D []).support, r.2.countP (countedOr ·.1) ≤ q := fun g r hr => by
    simpa using run_count g hD [] r hr
  gcongr
  · simp only [mean_const, mean_comm (unif (A → B))]
    exact mean_le _ fun w _ => mean_le _ fun P _ => mean_le _ fun f _ => labels_meet P f hD w _ _
  · simp only [mean_const, mean_comm (unif (A → B))]
    exact mean_le _ fun w _ => mean_le _ fun P _ => mean_le _ fun f _ => labels_meet P f hD w _ _
  · exact mean_le _ fun H _ => mean_le _ fun w _ => mean_le _ fun k _ => mean_le _ fun P _ => values_meet H P hD w _ _ _
  · refine mean_le _ fun H _ => mean_le _ fun w _ => ?_
    simp only [mean_comm (unif (Fin U → K))]
    exact mean_le _ fun P _ => mean_le _ fun f _ => mean_le _ fun r hr => third_le i H P _ (cnt _ r hr)
  · refine mean_le _ fun H _ => mean_le _ fun w _ => ?_
    simp only [mean_comm (unif (Fin U → K))]
    exact mean_le _ fun P _ => mean_le _ fun f _ => mean_le _ fun r hr => fourth_le o P f _ (cnt _ r hr)
  · exact mean_le _ fun H _ => mean_le _ fun w _ => mean_le _ fun k _ => mean_le _ fun P _ => values_meet H P hD w _ _ _

end Vrf.Ring
