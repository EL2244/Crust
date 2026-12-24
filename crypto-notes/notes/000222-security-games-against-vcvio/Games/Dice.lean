import Faest.Spec.Prob
import Games.Layer
/-! The programs of note 000006 roll fair dice and ask one oracle. They are VCVio's programs over `unifSpec` and that oracle
(`Games/VCVio/Dice.lean`), and serve all notes as the class of VCVio's adversaries. -/
open Sylvanite
namespace Games
variable {S S' : Faest.Sig} {α β σ : Type}

/-- Programs with dice over the oracle `R`. -/
abbrev Dice (Q : Type) (R : Q → Type) := Faest.Prog ⟨Q, R⟩

/-- A program with dice as a program of note 000005. -/
noncomputable def dice : Faest.Prog S α → Comp S.Q S.R α
  | .pure a => .pure a
  | .unif n k => .sample (PMF.uniformOfFintype (Fin (n + 1))) fun i => dice (k i)
  | .query q k => .query q fun r => dice (k r)

theorem dice_bind (p : Faest.Prog S α) (f : α → Faest.Prog S β) : dice (p.bind f) = (dice p).bind fun a => dice (f a) := by
  induction p <;> simp_all [dice, Faest.Prog.bind, Comp.bind]

theorem dice_sim (h : (q : S.Q) → σ → Faest.Prog S' (S.R q × σ)) (p : Faest.Prog S α) (s : σ) :
    dice (p.simulate h s) = (dice p).sim (fun q s => dice (h q s)) s := by
  induction p generalizing s <;> simp_all [dice, Faest.Prog.simulate, Comp.sim, dice_bind]

theorem dice_lift (g : (q : S.Q) → Faest.Prog S' (S.R q)) (p : Faest.Prog S α) :
    dice (p.lift g) = (dice p).subst fun q => dice (g q) := by
  induction p <;> simp_all [dice, Faest.Prog.lift, Comp.subst, dice_bind]

theorem sumFin_eq (n) (f : Fin n → ℚ) : Faest.Prog.sumFin n f = ∑ i, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Faest.Prog.sumFin, ih, Fin.sum_univ_castSucc]

/-- `prob` is the mass of `true`. -/
theorem dice_prob (p : Faest.Prog Faest.Sig.empty Bool) : (((dice p).eval (fun e => nomatch e)) true).toReal = (p.prob : ℝ) := by
  unfold Faest.Prog.prob
  induction p with
  | pure a => cases a <;> simp [dice, Comp.eval, Faest.Prog.expect]
  | query q => exact nomatch q
  | unif n k ih =>
    simp only [dice, Comp.eval, Faest.Prog.expect, PMF.bind_apply, tsum_fintype, sumFin_eq, PMF.uniformOfFintype_apply]
    rw [ENNReal.toReal_sum fun i _ => ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _)]
    simp only [ENNReal.toReal_mul, ih]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [div_eq_inv_mul, ENNReal.toReal_add]

/-- `AtMost` is `Cost`. -/
theorem dice_cost (w : S.Q → Bool) (p : Faest.Prog S α) (n : ℕ) : p.AtMost w n ↔ (dice p).Cost (fun q => (w q).toNat) n := by
  induction p generalizing n with
  | pure a => exact ⟨fun _ => .pure _ _, fun _ => trivial⟩
  | unif m k ih =>
    exact ⟨fun h => .sample _ _ _ fun b => (ih b _).1 (h b), fun h => by cases h with | sample _ _ _ h => exact fun b => (ih b _).2 (h b)⟩
  | query x k ih =>
    have e : (Faest.Prog.query x k).AtMost w n ↔ (w x).toNat ≤ n ∧ ∀ r, (k r).AtMost w (n - (w x).toNat) := by
      cases h : w x <;> simp [Faest.Prog.AtMost, h]
    rw [e]
    constructor
    · rintro ⟨h0, h⟩
      rw [show n = (w x).toNat + (n - (w x).toNat) by omega]; exact .query _ _ _ fun r => (ih r _).1 (h r)
    · intro h
      simp only [dice] at h
      generalize hc : Comp.query x (fun i => dice (k i)) = c at h
      cases h with
      | pure => cases hc
      | sample => cases hc
      | query q' k' n' h => cases hc; exact ⟨by simp, fun u => by simpa using (ih u _).2 (h u)⟩

end Games
