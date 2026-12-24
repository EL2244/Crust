import MaskedHiding.InverseQueryHops
import MaskedHiding.BackwardQueryDefs
import MaskedHiding.QuantumExtractionTools
open Finset Classical
noncomputable section
namespace MaskedHiding
theorem first_change {Pt : Type} [LinearOrder Pt] [Finite Pt] (p p' : Pt → Prop) (h : first p' ≠ first p) :
    ∃ x, (first p = some x ∧ p x ∧ ¬ p' x) ∨ (p' x ∧ ¬ p x) := by
  by_contra n
  push Not at n
  apply h
  unfold first at n ⊢
  split_ifs at n ⊢ with b a a
  · have s := a.choose_spec; have s' := b.choose_spec
    rcases lt_trichotomy b.choose a.choose with l | e | l
    · exact (s.2 _ l ((n _).2 s'.1)).elim
    · rw [e]
    · exact (s'.2 _ l ((n _).1 rfl s.1)).elim
  · obtain ⟨x, m, w⟩ := (wellFounded_lt (α := Pt)).has_min {x | p x} ⟨_, (n _).2 b.choose_spec.1⟩
    exact a ⟨x, m, fun ν l c => w ν c l⟩
  · have s := a.choose_spec
    exact b ⟨_, (n _).1 rfl s.1, fun ν l c => s.2 ν l ((n _).2 c)⟩
  · rfl

open Reproofs Law
variable {B Pt Pd Val Y α Rq Rc : Type} [Fintype B]
theorem QAlg.law [Nonempty α] {d T C : ℕ} {F : (Pt → Val) → (α → ℝ) → Vec B → ℝ} (h : QAlg d T C F) :
    ∀ H ψ, ∃ L : Law α, ∀ f, F H f ψ = ‖ψ‖ ^ 2 * L.E f := by
  induction h with
  | done d T C a => intro H ψ; exact ⟨ret a, fun f => by simp⟩
  | call d T C x k _ ih => intro H ψ; exact ih _ H ψ
  | coin d T C μ k _ ih =>
    intro H ψ
    choose L hL using fun b => ih b H ψ
    exact ⟨μ.bind L, fun f => by simp only [hL, E_mul, E_bind]⟩
  | query d T C Q k _ ih =>
    intro H ψ
    simpa only [LinearIsometryEquiv.norm_map] using ih H (Q.U H ψ)
  | meas d T C n M hM k _ ih =>
    intro H ψ
    choose L hL using fun i => ih i H (M i ψ)
    by_cases c : ∑ i, ‖M i ψ‖ ^ 2 = 0
    · refine ⟨ret (Classical.arbitrary α), fun f => ?_⟩
      have := (sum_eq_zero_iff_of_nonneg fun i _ => by positivity).mp c
      simp only [hL]
      rw [sum_eq_zero fun i m => by rw [this i m, zero_mul], ← hM ψ, c, zero_mul]
    · refine ⟨(mLaw (fun i => ‖M i ψ‖ ^ 2) (fun _ => by positivity) c).bind L, fun f => ?_⟩
      simp only [hL]
      rw [E_bind, E_fin, mul_sum, ← hM ψ]
      refine sum_congr rfl fun i _ => ?_
      simp only [mLaw, Finsupp.equivFunOnFinite_symm_apply_apply]
      field_simp

theorem red_compQ (h : Pt → Val) (ρ : Rq → Pd ⊕ Y) (ans : Rq → Y → Rc) (A : QAdv B Pt Val Rq Rc α) :
    ∀ d T C n, A.Total d T C n → QAlg 0 0 n fun (H : Pd → Y) f ψ => A.val (fun _ : Unit => h) (fun s _ => s)
      (fun _ q => ret (ans q (Sum.elim H id (ρ q)), ())) (fun o _ => f o) () ψ := by
  unfold QAdv.Total
  induction A with
  | done o => intros; exact .done _ _ _ o
  | call x k ih => intro d T C n ⟨_, _, b⟩; exact ih _ _ _ _ n (b _)
  | req q k ih =>
    intro d T C n ⟨n', e, b⟩
    simp only [if_true] at e
    simp only [QAdv.val, E_ret]
    cases ρ q with
    | inl x => exact (QAlg.call _ _ _ x _ fun y => ih (ans q y) _ _ _ _ (b _)).mono _ _ _ le_rfl le_rfl e
    | inr y => exact (ih (ans q y) _ _ _ _ (b _)).mono _ _ _ le_rfl le_rfl (by omega)
  | query Q k ih =>
    intro d T C n ⟨_, _, _, _, b⟩
    have := QAlg.meas 0 0 n 1 (fun _ => (Q.U h).toLinearEquiv.toLinearMap) (fun v => by simp) _
      fun _ => ih _ _ _ _ b
    simpa [QAdv.val] using this
  | meas m M hM k ih => intro d T C n b; exact QAlg.meas _ _ _ m M hM _ fun i => ih i _ _ _ _ (b i)
end MaskedHiding
