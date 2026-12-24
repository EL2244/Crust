import Vrf.Vole.Sound.Proof.Calls
import Vrf.Nizk.Proof.Basic
/-! # A cheat that wins on every table without a rare answer -/
noncomputable section
namespace Vrf.Vole
open Classical Common Nizk
open scoped ENNReal
variable {G S W Z P K α : Type} {RG : G → Type} {V : Z → Type} {rel : S → W → Prop}

theorem lawWith_own (E : Env G RG) (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) (s : E.σ) (T : Tab V) :
    lawWith (rom E ν).answer (own p) (s, T) = (lawWith (ro ν) p T).map fun r => (r.1, s, r.2) := by
  induction p generalizing T with
  | ret a => exact (PMF.pure_map (fun r : α × Tab V => (r.1, s, r.2)) (a, T)).symm
  | draw q k ih => exact (congrArg q.bind (funext fun b => ih b T)).trans (PMF.map_bind ..).symm
  | ask z k ih =>
    exact (PMF.bind_map (ro ν z T) _ _).trans ((congrArg (ro ν z T).bind (funext fun r => ih r.1 r.2)).trans (PMF.map_bind ..).symm)
theorem pr_own (E : Env G RG) (ν : (z : Z) → PMF (V z)) (p : Prog Z V Prop) :
    (rom E ν).Pr (own p) = (mean (lawWith (ro ν) p fun _ => none) fun r => ind r.1).toReal := by
  rw [Env.Pr, ← mean_ind_true, Env.law]
  show (mean ((E.start.map _).bind _) _).toReal = _
  simp only [mean_bind, mean_map]
  refine congrArg _ ((mean_map E.start _ _).trans ((mean_congr _ fun s _ => ?_).trans (mean_const _ _)))
  exact (congrArg (mean · _) (lawWith_own E ν p s _)).trans (mean_map ..)
theorem beats (Γ : System rel V P K) (E : Env G RG) (ν : (z : Z) → PMF (V z)) (B : Prog Z V (S × P)) {k n : ℕ} {ε : ℝ}
    (hB : Brief B k) (hv : ∀ s π, Brief (Γ.verify s π) n) (bad : (z : Z) → V z → Prop) (h0 : 0 ≤ ε) (h1 : ε < 1)
    (rare : ∀ z, mean (ν z) (fun v => ind (bad z v)) ≤ .ofReal ε)
    (win : ∀ g, (∀ z, ¬ bad z (g z)) → val g (Γ.verify (val g B).1 (val g B).2) = true ∧ ¬ ∃ w, rel (val g B).1 w) :
    1 - (k + n) * ε ≤ Γ.sound (rom E ν) (own B) := by
  let p : Prog Z V Prop := B >>= fun x => Γ.verify x.1 x.2 >>= fun ok => pure (ok = true ∧ ¬ ∃ w, rel x.1 w)
  have hp : Brief p (k + (n + 0)) := hB.bind fun x => (hv ..).bind fun _ => .pure _ 0
  have e : Γ.sound (rom E ν) (own B) = (rom E ν).Pr (own p) := by simp only [System.sound, p, own_bind]; rfl
  have good : ∀ z, ∃ v, ¬ bad z v := fun z => by
    by_contra! h
    have := rare z
    simp only [ind_pos (h _), mean_const, ENNReal.one_le_ofReal] at this
    linarith
  choose d hd using good
  have lose : mean (lawWith (ro ν) p fun _ => none) (fun r => ind (¬ r.1)) ≤ .ofReal ((k + n) * ε) := by
    refine (mean_ind_mono _ fun r hr h => ?_).trans ((ro_rare ν rare p hp.2.law _).trans_eq ?_)
    · by_contra! c
      have x : Extends (fun z => (r.2 z).getD (d z)) r.2 := fun z v h => by simp [h]
      refine h ((eq_val_of_ro ν hp.1 hr x).symm ▸ ?_)
      simpa [p] using win _ fun z => by
        cases h : r.2 z with
        | none => simpa [h] using hd z
        | some v => simpa [h] using c z v h
    · simp [ind, ENNReal.ofReal_mul, ← Nat.cast_add]
  have := toReal_le_add_ofReal (mean_ind_ne_top _ _) (by positivity)
    ((mean_ind_add_not (lawWith (ro ν) p fun _ => none) (·.1)).ge.trans (add_le_add le_rfl lose))
  rw [e, pr_own]
  simp at this; linarith
end Vrf.Vole
