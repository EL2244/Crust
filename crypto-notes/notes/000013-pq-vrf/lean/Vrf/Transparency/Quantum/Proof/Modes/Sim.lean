import Vrf.Transparency.Quantum.Proof.Modes.Seals
import Vrf.Transparency.Quantum.Proof.Modes.Doubles
import Vrf.Symmetric.Proof.Rename
/-! # One program under two hosts, on tables -/
noncomputable section
namespace Vrf.Transparency.Post
open Classical Common Vrf.Core Vrf.Qrom Fintype Function
open Vrf.Symmetric.Ideal (mean_fixed mean_fixed_sample mean_fixed_map law_sample_true)
open Vrf.Symmetric (Via)
open Quantum (Tabled)
open scoped ENNReal
variable {C Q Q' X σ τ α Ω : Type} {RC : C → Type} {R : Q → Type} {R' : Q' → Type} {U : X → Type}

/-- The steps of two hosts give the same replies and keep `Rel`. -/
def Steps (T : Table R) (t : Table R') (h : (c : C) → σ → Prog Q R (RC c × σ)) (h' : (c : C) → τ → Prog Q' R' (RC c × τ))
    (Rel : σ → τ → Prop) : Prop := ∀ c s s', Rel s s' → ∀ (ψ : _ → ℝ≥0∞) ψ', (∀ r u u', Rel u u' → ψ (r, u) = ψ' (r, u')) →
  mean (fixed T (h c s)) ψ = mean (fixed t (h' c s')) ψ'
variable {T : Table R} {t : Table R'} {h : (c : C) → σ → Prog Q R (RC c × σ)}
theorem Steps.run {h' : (c : C) → τ → Prog Q' R' (RC c × τ)} {Rel} (H : Steps T t h h' Rel) (D : Prog C RC α) (φ : α → ℝ≥0∞) {s s'}
    (e : Rel s s') : mean (fixed T (D.serve h s)) (fun r => φ r.1) = mean (fixed t (D.serve h' s')) fun r => φ r.1 := by
  induction D generalizing s s' with
  | ret a => exact (mean_pure _ _).trans (mean_pure (a, s') fun r => φ r.1).symm
  | draw d f ih => exact (mean_bind _ _ _).trans ((mean_congr _ fun b _ => ih b e).trans (mean_bind _ _ _).symm)
  | ask c f ih => exact (mean_fixed ..).trans ((H c s s' e _ _ fun r u u' e => ih r e).trans (mean_fixed ..).symm)
/-- A draw at the first use, or at the start. -/
theorem eager {h' : Ω → (c : C) → τ → Prog Q' R' (RC c × τ)} {Rel : Ω → σ → τ → Prop} (H : ∀ a, Steps T t h (h' a) (Rel a)) (μ : PMF Ω)
    {s₀ s₀'} (first : ∀ c, (∃ r, fixed T (h c s₀) = .pure (r, s₀) ∧ ∀ a, fixed t (h' a c s₀') = .pure (r, s₀')) ∨
      ∀ (ψ : _ → ℝ≥0∞) (ψ' : Ω → _ → ℝ≥0∞), (∀ a r u u', Rel a u u' → ψ (r, u) = ψ' a (r, u')) →
        mean (fixed T (h c s₀)) ψ = mean μ fun a => mean (fixed t (h' a c s₀')) (ψ' a)) (D : Prog C RC α) (φ : α → ℝ≥0∞) :
    mean (fixed T (D.serve h s₀)) (fun r => φ r.1) = mean μ fun a => mean (fixed t (D.serve (h' a) s₀')) fun r => φ r.1 := by
  induction D with
  | ret a => exact (mean_pure _ _).trans ((mean_const μ _).symm.trans (mean_congr _ fun _ _ => (mean_pure (a, s₀') fun r => φ r.1).symm))
  | draw d f ih =>
    refine (mean_bind _ _ _).trans ((mean_congr _ fun b _ => ih b).trans ((mean_comm ..).trans (mean_congr _ fun _ _ => ?_)))
    exact (mean_bind _ _ _).symm
  | ask c f ih =>
    refine (mean_fixed ..).trans (.trans ?_ (mean_congr _ fun _ _ => (mean_fixed ..).symm))
    rcases first c with ⟨r, e, e'⟩ | e
    · simp only [e, e', mean_pure]; exact ih r
    · exact e _ _ fun a r u u' e => (H a).run (f r) φ e
theorem pr_sample [Fintype Ω] [Nonempty Ω] (E : Env Q R) (p : Ω → Prog Q R Prop) :
    E.Pr (sample (unif Ω) >>= p) = ∑ w, E.Pr (p w) / card Ω := by
  rw [Env.Pr, law_sample_true, mean_unif_toReal _ fun _ => PMF.coe_le_one _ _]
  exact Finset.sum_congr rfl fun _ _ => by rw [Env.Pr]; ring
theorem avg_le [Fintype Ω] [Nonempty Ω] (E : Env Q R) (p p' : Ω → Prog Q R Prop) {c : ℝ} (h : ∀ w, |E.Pr (p w) - E.Pr (p' w)| ≤ c) :
    |E.Pr (sample (unif Ω) >>= p) - E.Pr (sample (unif Ω) >>= p')| ≤ c := by
  have N : (0 : ℝ) < card Ω := by exact_mod_cast card_pos
  rw [pr_sample, pr_sample, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (c / card Ω) fun w _ => ?_).trans (le_of_eq ?_))
  · rw [← sub_div, abs_div, abs_of_pos N]; gcongr; exact h w
  · simp; field_simp
/-- No further oracle. -/
abbrev nothing : Env Empty fun _ => Unit := .fixed fun _ => ()
/-- A bound at each table of the other oracles holds beside them. -/
theorem at_tables {E : Env Q R} (hE : Tabled E all) (ν : (x : X) → PMF (U x)) (p p' : Prog (Q ⊕ X) (Two R U) Prop) {c : ℝ}
    (h : ∀ g, let f (x) := (Math.fill g x).via fun x => call (R := Two U fun _ : Empty => Unit) (.inl x)
      |(beside (.random ν) nothing).Pr (p.via f) - (beside (.random ν) nothing).Pr (p'.via f)| ≤ c) :
    |(beside E (.random ν)).Pr p - (beside E (.random ν)).Pr p'| ≤ c := by
  have one (p p' : Prog (Q ⊕ X) (Two R U) Prop) (h : ∀ g, (beside (.fixed g) (.random ν)).Pr p - (beside (.fixed g) (.random ν)).Pr p' ≤ c) :
      (beside E (.random ν)).Pr p - (beside E (.random ν)).Pr p' ≤ c := by
    have := Proof.linear Finset.univ (fun b : Bool => cond b 1 (-1)) (fun b => Proof.inline (.random ν) (cond b p p')) c hE fun g => by
      simpa [Env.Pr, Proof.law_inline, sub_eq_add_neg] using h g
    simpa [Env.Pr, Proof.law_inline, sub_eq_add_neg] using this
  have e (g : Table R) := ((Via.fill (E' := .random ν) g).trans (Via.left (E' := nothing))).pr
  exact abs_sub_le_iff.2 ⟨one _ _ fun g => by rw [e, e]; exact (abs_sub_le_iff.1 (h g)).1,
    one _ _ fun g => by rw [e, e]; exact (abs_sub_le_iff.1 (h g)).2⟩
/-- A uniform `c` and a shifted permutation that fits it, or a uniform permutation and the `c` that fits it. -/
theorem mean_fit {F : Type} [AddCommGroup F] [Fintype F] (y : Equiv.Perm F → F ≃ F) (f : Equiv.Perm F → F)
    (hf : ∀ P c, f (Seal.shift P (y P c)) = c) (ψ : F → Equiv.Perm F → ℝ≥0∞) :
    mean (unif F) (fun c => mean (unif _) fun P => ψ c (Seal.shift P (y P c))) = mean (unif _) fun P => ψ (f P) P := by
  have e (P) : mean (unif F) (fun c => ψ c (Seal.shift P (y P c))) = mean (unif F) fun a => ψ (f (Seal.shift P a)) (Seal.shift P a) := by
    rw [← mean_unif_equiv (y P) fun a => ψ (f (Seal.shift P a)) (Seal.shift P a)]; simp only [hf]
  rw [mean_comm]; simp only [e]; rw [mean_comm]
  exact (mean_congr _ fun a _ => mean_unif_equiv (Equiv.mulLeft (Equiv.subRight a)) fun P => ψ (f P) P).trans (mean_const _ _)
end Vrf.Transparency.Post
