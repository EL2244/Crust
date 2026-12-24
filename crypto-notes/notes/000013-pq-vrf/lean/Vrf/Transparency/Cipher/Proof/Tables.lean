import Vrf.Transparency.Cipher.Statement.Shared
import Vrf.Math.Tables
import Vrf.Math.Tape
import Vrf.Math.Piecewise
import Vrf.Core.Proof.Tables
import Vrf.Nizk.Proof.Basic
/-! Oracles as mixtures of simpler ones, beside other oracles. -/
noncomputable section
namespace Vrf.Transparency.Post.Ctr
open Classical Common Common.Subgaussian Vrf.Nizk Vrf.Core Function
open scoped ENNReal
variable {G Z Z' Ω α : Type} {RG : G → Type} {V : Z → Type} {V' : Z' → Type}

/-- `X` acts as `X'` read through `h ω`, for a draw `ω`. -/
def Mix (X : Env Z V) (μ : PMF Ω) (X' : Env Z' V') (h : Ω → (z : Z) → Prog Z' V' (V z)) : Prop :=
  ∀ (α : Type) (p : Prog Z V α) φ, mean (X.law p) φ = mean μ fun ω => mean (X'.law (p.via (h ω))) φ
def onRight (h : (z : Z) → Prog Z' V' (V z)) : (c : G ⊕ Z) → Prog (G ⊕ Z') (Two RG V') (Two RG V c)
  | .inl g => call (R := Two RG V') (.inl g) | .inr z => own (h z)
theorem own_onRight (h : (z : Z) → Prog Z' V' (V z)) (p : Prog Z V α) : (own p : World RG V α).via (onRight h) = own (p.via h) := by
  simp only [own, via_via, via_call]; rfl
theorem Mix.beside {X : Env Z V} {μ : PMF Ω} {X' : Env Z' V'} {h} (m : Mix X μ X' h) (E : Env G RG) :
    Mix (beside E X) μ (beside E X') fun ω => onRight (h ω) := fun α p φ => by
  rw [Core.Proof.law_swap, ← Core.Proof.law_inline, m]
  refine congrArg _ (funext fun ω => ?_)
  rw [Core.Proof.inline_via, Core.Proof.law_inline, Core.Proof.law_swap E X', via_via, via_via]
  congr 3; funext c
  rcases c with c | c
  · simp only [Core.Proof.swap, onRight, via_call, Core.Proof.onLeft]
  · simp only [Core.Proof.swap, onRight, via_call, Core.Proof.onLeft, own, via_via, left]
theorem Mix.pr {X : Env Z V} {μ : PMF Ω} {X' : Env Z' V'} {h} (m : Mix X μ X' h) (p : Prog Z V Prop) :
    X.Pr p = (mean μ fun ω => mean (X'.law (p.via (h ω))) ind).toReal := by rw [← m, Env.Pr, mean_ind_true]
theorem pr_mean (X : Env Z V) (p : Prog Z V Prop) : X.Pr p = (mean (X.law p) ind).toReal := by rw [Env.Pr, mean_ind_true]
theorem Mix.le {X : Env Z V} {μ : PMF Ω} {X' : Env Z' V'} {h} (m : Mix X μ X' h) {p : Prog Z V Prop} {ε : ℝ}
    (H : ∀ ω, X'.Pr (p.via (h ω)) ≤ ε) : X.Pr p ≤ ε := by
  have e0 : 0 ≤ ε := ENNReal.toReal_nonneg.trans (H μ.support_nonempty.some)
  rw [m.pr]
  exact ENNReal.toReal_le_of_le_ofReal e0 (mean_le _ fun ω _ => (ENNReal.le_ofReal_iff_toReal_le (mean_ind_ne_top _ id) e0).2
    ((pr_mean ..).symm.trans_le (H ω)))
theorem Mix.gap {X : Env Z V} {μ : PMF Ω} {X' : Env Z' V'} {h} (m : Mix X μ X' h) {p p' : Prog Z V Prop} {ε : ℝ}
    (H : ∀ ω, |X'.Pr (p.via (h ω)) - X'.Pr (p'.via (h ω))| ≤ ε) : |X.Pr p - X.Pr p'| ≤ ε := by
  have e0 : 0 ≤ ε := (abs_nonneg _).trans (H μ.support_nonempty.some)
  have one {p p' : Prog Z V Prop} (H : ∀ ω, X'.Pr (p.via (h ω)) - X'.Pr (p'.via (h ω)) ≤ ε) : X.Pr p - X.Pr p' ≤ ε := by
    have n : (mean μ fun ω => mean (X'.law (p'.via (h ω))) ind) ≠ ⊤ := mean_ne_top _ fun _ => mean_ind_le_one ..
    rw [m.pr, m.pr, sub_le_iff_le_add', ← ENNReal.toReal_ofReal e0, ← ENNReal.toReal_add n ENNReal.ofReal_ne_top]
    refine ENNReal.toReal_mono (by finiteness) ?_
    rw [← mean_add_const]
    refine mean_mono _ fun ω _ => ?_
    have := H ω
    rw [pr_mean, pr_mean] at this
    have n (q : Prog Z' V' Prop) : mean (X'.law q) ind ≠ ⊤ := mean_ind_ne_top _ id
    rw [← ENNReal.ofReal_toReal (n (p.via (h ω))), ← ENNReal.ofReal_toReal (n (p'.via (h ω))),
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg e0]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  exact abs_sub_le_iff.2 ⟨one fun ω => (abs_sub_le_iff.1 (H ω)).1, one fun ω => (abs_sub_le_iff.1 (H ω)).2⟩
/-- Off a set of points, finite random oracles may be read from a second table. -/
theorem mix_mask [Fintype Z] (ν : (z : Z) → PMF (V z)) (S : Set Z) :
    Mix (.random ν) (pi ν) (.random ν) fun g z => if z ∈ S then call z else pure (g z) := fun α p φ => by
  simp only [Env.law_random, Tape.lazy_eq_pi, mean_bind]
  rw [Math.mean_piecewise ν S, mean_comm]
  refine congrArg _ (funext fun g => congrArg _ (funext fun a => congrArg (mean · φ) (Math.fixed_via _ _ _ (fun z => ?_) p).symm))
  by_cases h : z ∈ S <;> simp [h]
/-- A program that reads a part of the random oracles. -/
theorem mix_part (ν : (z : Z) → PMF (V z)) {f : Z' → Z} (hf : Injective f) :
    ∀ (α : Type) (p : Prog Z' (fun x => V (f x)) α), (Env.random ν).law (p.via fun x => call (f x)) = (Env.random fun x => ν (f x)).law p :=
  fun _ p => by simpa using Math.law_relabel (ν := fun x => ν (f x)) (ν' := ν) f hf (fun _ => id) (fun _ => PMF.map_id _) p
theorem beside_congr {X X' : Env Z V} (e : ∀ (α : Type) (p : Prog Z V α), X.law p = X'.law p) (E : Env G RG) (p : World RG V α) :
    (beside E X).law p = (beside E X').law p := by
  rw [Core.Proof.law_swap, ← Core.Proof.law_inline, e, Core.Proof.law_inline, ← Core.Proof.law_swap]
theorem beside_via {X : Env Z V} {X' : Env Z' V'} {h : (z : Z') → Prog Z V (V' z)}
    (e : ∀ (α : Type) (p : Prog Z' V' α), X.law (p.via h) = X'.law p) (E : Env G RG) (α : Type) (p : World RG V' α) :
    (beside E X).law (p.via (onRight h)) = (beside E X').law p := ext_mean fun φ => by
  have : Mix X' (.pure ()) X fun _ => h := fun α p φ => by rw [mean_pure, e]
  rw [this.beside E, mean_pure]
end Vrf.Transparency.Post.Ctr
