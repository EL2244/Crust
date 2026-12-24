import MaskedHiding.QuantumTreeTools
/-! the law of a quantum run; relative entropy adds over requests -/
open Finset Classical
noncomputable section
namespace MaskedHiding
open Reproofs Law
variable {B Pt Val Rq Rc Out σ : Type} [Fintype B]

def mLaw {n : ℕ} (w : Fin n → ℝ) (h0 : ∀ i, 0 ≤ w i) (h : ∑ i, w i ≠ 0) : Law (Fin n) where
  w := Finsupp.equivFunOnFinite.symm fun i => w i / ∑ j, w j
  nonneg i := by simpa using div_nonneg (h0 i) (sum_nonneg fun j _ => h0 j)
  total := by simp [Finsupp.linearCombination_apply, Finsupp.sum_fintype, ← sum_div, h]

namespace QAdv
def law (rd : σ → Pt → Val) (tick : σ → Option ℕ → σ) (O : σ → Rq → Law (Rc × σ)) :
    QAdv B Pt Val Rq Rc Out → σ → Vec B → Law (Option (Out × σ))
  | done o, s, _ => ret (some (o, s))
  | call x k, s, ψ => law rd tick O (k (rd s x)) (tick s none) ψ
  | req q k, s, ψ => (O s q).bind fun a => law rd tick O (k a.1) a.2 ψ
  | query Q k, s, ψ => law rd tick O k (tick s (some Q.s)) (Q.U (rd s) ψ)
  | meas _ M _ k, s, ψ => if h : ∑ i, ‖M i ψ‖ ^ 2 = 0 then ret none else
      (mLaw (fun i => ‖M i ψ‖ ^ 2) (fun _ => by positivity) h).bind fun i => law rd tick O (k i) s (M i ψ)

theorem val_law (rd : σ → Pt → Val) (tick) (O : σ → Rq → Law (Rc × σ)) (f : Out → σ → ℝ)
    (A : QAdv B Pt Val Rq Rc Out) : ∀ s ψ, A.val rd tick O f s ψ
      = ‖ψ‖ ^ 2 * (A.law rd tick O s ψ).E fun o => o.elim 0 fun a => f a.1 a.2 := by
  induction A with
  | done o => intro s ψ; simp [val, law]
  | call x k ih => intro s ψ; exact ih _ _ _
  | req q k ih => intro s ψ; simp only [val, law, ih, E_mul, E_bind]
  | query Q k ih => intro s ψ; simp only [val, law, ih, LinearIsometryEquiv.norm_map]
  | meas n M hM k ih =>
    intro s ψ
    simp only [val, law, ih]
    split_ifs with c
    · have := (sum_eq_zero_iff_of_nonneg fun i _ => by positivity).mp c
      rw [sum_eq_zero fun i m => by rw [this i m, zero_mul]]; simp
    · rw [E_bind, E_fin, mul_sum, ← hM ψ]
      refine sum_congr rfl fun i _ => ?_
      simp only [mLaw, Finsupp.equivFunOnFinite_symm_apply_apply]
      field_simp

theorem law_dv (rd : σ → Pt → Val) (tick) {O O' : σ → Rq → Law (Rc × σ)} {η : ℝ} (h0 : 0 ≤ η)
    (h : ∀ s q, DV (O s q) (O' s q) η) (A : QAdv B Pt Val Rq Rc Out) :
    ∀ (d T C N : ℕ) s ψ, A.Total d T C N → DV (A.law rd tick O s ψ) (A.law rd tick O' s ψ) (N * η) := by
  unfold Total
  induction A with
  | done o => intro d T C N s ψ _; exact (DV.refl _).mono (by positivity)
  | call x k ih => intro d T C N s ψ ⟨c, _, b⟩; exact ih _ _ _ _ _ _ _ (b _)
  | req q k ih =>
    intro d T C N s ψ ⟨n, e, b⟩
    refine ((h s q).bind (e := fun _ => (n : ℝ) * η) fun a _ => ih _ _ _ _ _ _ _ (b _)).mono ?_
    have : (n : ℝ) + 1 ≤ N := by simp only [if_true] at e; exact_mod_cast e
    rw [E_const]; nlinarith
  | query Q k ih => intro d T C N s ψ ⟨_, _, _, _, b⟩; exact ih _ _ _ _ _ _ b
  | meas n M hM k ih =>
    intro d T C N s ψ b
    simp only [law]
    split_ifs
    · exact (DV.refl _).mono (by positivity)
    · exact (DV.bindR _ (e := fun _ => (N : ℝ) * η) fun i _ => ih _ _ _ _ _ _ _ (b i)).mono (E_const _ _).le

theorem val_dv (rd : σ → Pt → Val) (tick) {O O' : σ → Rq → Law (Rc × σ)} {η : ℝ} (h0 : 0 ≤ η)
    (h : ∀ s q, DV (O s q) (O' s q) η) {f : Out → σ → ℝ} (hf : ∀ o s, 0 ≤ f o s ∧ f o s ≤ 1)
    (A : QAdv B Pt Val Rq Rc Out) {d T C N : ℕ} (b : A.Total d T C N) (s) {ψ} (h1 : ‖ψ‖ = 1) :
    |A.val rd tick O f s ψ - A.val rd tick O' f s ψ| ≤ √(N * η / 2) := by
  rw [val_law, val_law, h1, one_pow, one_mul, one_mul]
  exact (law_dv rd tick h0 h A d T C N s ψ b).pinsker _ (fun o => by cases o <;> simp [(hf _ _).1])
    fun o => by cases o <;> simp [(hf _ _).2]
end QAdv
end MaskedHiding
