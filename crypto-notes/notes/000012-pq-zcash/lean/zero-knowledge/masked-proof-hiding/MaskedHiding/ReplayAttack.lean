import MaskedHiding.BrokenVariants
import MaskedHiding.TrueCoinLifting
/-! Theorem 15 has to exclude simulated statements. -/
open Finset Classical
noncomputable section
namespace MaskedHiding
open Reproofs Law

/-- with C classical calls, the output names a point that holds its target with chance at most (C + 1) / |values| -/
theorem QAlg.target {B Pt Val α : Type} [Fintype B] [Finite Pt] [Finite Val] [Nonempty Val] [Nonempty α] (pt : α → Pt) (tg : Pt → Val)
    {d T C : ℕ} {F : (Pt → Val) → (α → ℝ) → Vec B → ℝ} (h : QAlg d T C F) : d = 0 → ∀ (Q : Finset Pt) g ψ, (∀ x ∈ Q, g x ≠ tg x) →
    ((unif (Pt → Val)).E fun O => F (pw Q g O) (fun a => if pw Q g O (pt a) = tg (pt a) then 1 else 0) ψ) ≤ (C + 1) * (Nat.card Val : ℝ)⁻¹ * ‖ψ‖ ^ 2 := by
  induction h with
  | done d T C a =>
    intro _ Q g ψ n
    rw [E_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    by_cases e : pt a ∈ Q
    · simp only [pw, if_pos e, if_neg (n _ e), E_const]; positivity
    · simp only [pw, if_neg e]
      rw [E_at (pt a) fun y => if y = tg (pt a) then (1 : ℝ) else 0, ← Pr, Pr_eq]
      exact le_mul_of_one_le_left (by positivity) (by simp)
  | call d T C x k hk ih =>
    intro z Q g ψ n
    by_cases e : x ∈ Q
    · simp only [show ∀ O, pw Q g O x = g x from fun O => if_pos e]
      refine (ih _ z Q g ψ n).trans ?_
      push_cast; gcongr; simp
    · rw [E_pw g e fun H => k (H x) H (fun a => if H (pt a) = tg (pt a) then 1 else 0) ψ]
      simp only [pw_ins]
      refine (E_mono _ (g := fun y => (C + 1) * (Nat.card Val : ℝ)⁻¹ * ‖ψ‖ ^ 2 + ‖ψ‖ ^ 2 * if y = tg x then 1 else 0) fun y => ?_).trans (le_of_eq ?_)
      · split_ifs with c
        · refine (E_le _ fun O => ?_).trans (le_add_of_nonneg_left (by positivity))
          obtain ⟨L, hL⟩ := (hk y).law (pw (insert x Q) (Function.update g x y) O) ψ
          rw [hL]
          exact mul_le_mul_of_nonneg_left (E_le _ fun a => by split_ifs <;> norm_num) (by positivity)
        · rw [mul_zero, add_zero]
          refine ih y z _ _ ψ fun w m => ?_
          rcases mem_insert.mp m with rfl | m'
          · simpa using c
          · rw [Function.update_of_ne fun a : w = x => e (a ▸ m')]; exact n w m'
      · rw [E_add, E_const, E_mul, ← Pr, Pr_eq]; push_cast; ring
  | coin d T C μ k _ ih =>
    intro z Q g ψ n
    rw [E_comm]; exact E_le _ fun b => ih b z Q g ψ n
  | query => exact fun z => by omega
  | meas d T C n M hM k _ ih =>
    intro z Q g ψ n
    rw [E_sum, ← hM ψ, mul_sum]; exact sum_le_sum fun i _ => ih i z Q g _ n

namespace HidingStatements
open Echo
/-- The echo system meets the hypotheses of Theorem 15, with ε = (C + 1) / |values| against C classical calls, and no statement has a witness.
An adversary that makes no query and returns Sim's proof is accepted under H' with certainty, and no collision occurs. -/
theorem replay_accepted {B X Val α : Type} [Fintype B] [Finite X] [Finite Val] [Nonempty Val] [Nonempty α] (x : X) (ψ : Vec B) (h1 : ‖ψ‖ = 1) :
    let 𝒜 : QAdv B (Pts Empty (X ⊕ Val) Val Unit Unit) Val X Val (X × Val) := .req x fun π => .done (x, π)
    let run := fun H f => 𝒜.val (fun s => rdH H s.1.1) (fun s _ => s) (simL iop layout H) f ((fun _ => none, []), []) ψ
    Chains (iop (X := X) (Val := Val)) layout verifier .inr (fun _ x => x) (fun _ _ _ => True) ∧
    (∀ (out : α → X × Val) C, ∃ Ext, KSQ (unif _) (Acc iop layout verifier) (fun _ (_ : Unit) => False) out ψ Ext 0 0 C 0 ((C + 1) * (Nat.card Val : ℝ)⁻¹)) ∧
    𝒜.Total 0 0 0 1 ∧ ∀ H, (run H fun o s => if Acc iop layout verifier (rdH H s.1.1) o then 1 else 0) = 1 ∧
      (run H fun o s => if Col iop layout verifier .inr (fun _ x => x) H o s then 1 else 0) = 0 := by
  intro 𝒜 run
  have acc : ∀ H (o : X × Val), Acc iop layout verifier H o ↔ H (.inr ((.inl o.1, o.2, ()), ())) = o.2 := fun H o => by
    simp [Acc, vans, vpt, iop, layout, verifier]
  refine ⟨⟨fun _ => rfl, fun _ _ i (a : i < 1) j (b : j < 1) _ => by omega, fun _ _ _ _ _ _ => trivial, fun _ _ _ => trivial,
    fun _ _ _ _ e _ _ => Sum.inl.inj e⟩, fun out C => ?_, ⟨0, by simp, fun _ => trivial⟩, fun H => ?_⟩
  · refine ⟨fun F => if hF : QAlg 0 0 C F then ((unif _).bind fun H => (hF.law H ψ).choose).map fun a => (a, ()) else ret (Classical.arbitrary _), fun F hF => ?_⟩
    have s : ∀ H f, F H f ψ = (hF.law H ψ).choose.E f := fun H f => ((hF.law H ψ).choose_spec f).trans (by
      generalize Exists.choose _ = L; rw [h1, one_pow, one_mul])
    simp only [dif_pos hF, Pr, E_map, E_bind]
    refine ⟨fun f _ => (abs_eq_zero.mpr (sub_eq_zero.mpr (E_congr _ fun H => (s H f).symm))).le, fun flag z => ?_⟩
    have := hF.target (fun a => .inr ((.inl (out a).1, (out a).2, ()), ())) (Sum.elim Empty.elim fun p => p.1.2.1) rfl ∅ (fun _ => Classical.arbitrary _) ψ (by simp)
    simp only [pw_empty, h1, one_pow, mul_one] at this
    rw [E_congr _ fun H => s H _] at this
    refine le_trans (E_mono _ fun H => ?_) this
    have z := (s H _).symm.trans (z H)
    refine le_trans (E_mono _ fun a => ?_) ((E_add _ _ _).trans ((congrArg (_ + ·) z).trans (add_zero _))).le
    by_cases u : flag a <;> by_cases v : Acc iop layout verifier H (out a) <;> simp [u, v, ← acc]
  · simp only [run, 𝒜, QAdv.val, simL, attempt, det, exe, iop, layout, loop, pt, Prover.view, Iop.simG, Iop.search, first_unit, h1, E_bind, E_map, E_ret, acc, Col]
    constructor
    · simp [rdH, vw]
    · simp [vans, vpt, verifier, layout]
end HidingStatements
end MaskedHiding
