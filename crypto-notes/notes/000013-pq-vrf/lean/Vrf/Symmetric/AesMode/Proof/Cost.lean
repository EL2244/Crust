import Vrf.Math.Tape
import Vrf.Symmetric.AesSum.Proof.Tables
/-! # Guessing at a cost that depends on the record, and tables averaged over the draw -/
noncomputable section
namespace Vrf.Symmetric.AesMode
open Classical Common Function Vrf.Tape Vrf.Core AesSum
open scoped ENNReal
variable {Q Q' Z α β σ Ω : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

/-- A call meets B on a share at most c ε of the tapes that meet W and fit the record, where c is paid from a budget M. -/
theorem cost_from (μ : PMF Ω) (h : Ω → Host R) (W : Ω → Prop) (B : Ω → Rec R → Q → Prop) (c : Rec R → Q → ℕ)
    (spent : Rec R → ℕ) (ε : ℝ≥0∞) (M : ℕ) (pay : ∀ l x r, spent l + c l x ≤ spent (⟨x, r⟩ :: l))
    (H : ∀ l x, mean μ (fun ω => ind (W ω ∧ Fits (h ω) l) * ind (B ω l x)) ≤ c l x * ε * mean μ fun ω => ind (W ω ∧ Fits (h ω) l))
    (p : Prog Q R α) (l : Rec R) :
    mean μ (fun ω => ind (W ω ∧ Fits (h ω) l) * mean (run (h ω) p l) fun u =>
      ind (Ever (fun l x => B ω l x ∧ spent l + c l x ≤ M) l.length u.2)) ≤
      (M - spent l : ℕ) * ε * mean μ fun ω => ind (W ω ∧ Fits (h ω) l) := by
  induction p generalizing l with
  | ret a => simp [mean_run_ret, ind_neg (not_ever_self _ l _ le_rfl)]
  | draw d k ih =>
    simp only [mean_run_draw, ← mean_mul]
    rw [mean_comm μ]
    refine mean_le _ fun b _ => ?_
    simpa only [mean_mul] using ih b l
  | ask x k ih =>
    have sp (ω) (F : R x → ℝ≥0∞) : ind (W ω ∧ Fits (h ω) l) * F (h ω l x) = ∑' r, ind (W ω ∧ Fits (h ω) (⟨x, r⟩ :: l)) * F r := by
      simp only [ind_and, mul_assoc, split, ENNReal.tsum_mul_left]
    have step : ∀ ω, ind (W ω ∧ Fits (h ω) l) * mean (run (h ω) (.ask x k) l)
        (fun u => ind (Ever (fun l x => B ω l x ∧ spent l + c l x ≤ M) l.length u.2)) ≤
        ind (W ω ∧ Fits (h ω) l) * ind (B ω l x ∧ spent l + c l x ≤ M) + ∑' r, ind (W ω ∧ Fits (h ω) (⟨x, r⟩ :: l)) *
          mean (run (h ω) (k r) (⟨x, r⟩ :: l)) fun u =>
            ind (Ever (fun l x => B ω l x ∧ spent l + c l x ≤ M) (l.length + 1) u.2) := fun ω => by
      rw [← sp ω (fun r => mean (run (h ω) (k r) (⟨x, r⟩ :: l)) _), ← mul_add, run_ask]
      by_cases f : W ω ∧ Fits (h ω) l
      · refine mul_le_mul_right ?_ _
        rw [add_comm, ← mean_add_const]
        refine mean_mono _ fun u hu => ?_
        rw [add_comm]
        exact (ind_mono (ever_cons (mem_run hu ⟨rfl, f.2⟩).1.suffix)).trans (ind_or_le _ _)
      · simp [ind_neg f]
    refine (mean_mono μ fun ω _ => step ω).trans ?_
    rw [mean_add, mean_tsum]
    have tot : ∑' r, mean μ (fun ω => ind (W ω ∧ Fits (h ω) (⟨x, r⟩ :: l))) = mean μ fun ω => ind (W ω ∧ Fits (h ω) l) := by
      rw [← mean_tsum]; congr 1; funext ω; simpa using (sp ω fun _ => 1).symm
    have rest := ENNReal.tsum_le_tsum fun r => (ih r (⟨x, r⟩ :: l)).trans (mul_le_mul_left (mul_le_mul_left
      (Nat.cast_le.2 (Nat.sub_le_sub_left (pay l x r) M)) ε) _)
    rw [ENNReal.tsum_mul_left, tot] at rest
    by_cases b : spent l + c l x ≤ M
    · simp only [b, and_true]
      refine (add_le_add (H l x) rest).trans_eq ?_
      rw [← add_mul, ← add_mul, ← Nat.cast_add]; congr 3; omega
    · simp only [b, and_false, ind_neg not_false, mul_zero, mean_const, zero_add]
      refine rest.trans ?_
      gcongr; omega

/-- Code on fixed tables whose state is a function of the record of all calls. -/
theorem fixed_record {G : (x : Q') → R' x} {H : (x : Q) → σ → Prog Q' R' (R x × σ)} {h : Host R} (st : Rec R → σ)
    (e : ∀ x l, fixed G (H x (st l)) = .pure (h l x, st (⟨x, h l x⟩ :: l))) (p : Prog Q R α) (l) :
    fixed G (p.serve H (st l)) = (run h p l).map fun u => (u.1, st u.2) := by
  induction p generalizing l with
  | ret a => exact (PMF.pure_map (fun u : α × Rec R => (u.1, st u.2)) (a, l)).symm
  | draw d k ih => exact (congrArg d.bind (funext fun b => ih b l)).trans (PMF.map_bind ..).symm
  | ask x k ih => exact (Hop.fixed_bind G (H x _) _).trans (by rw [e, PMF.pure_bind, run_ask]; exact ih _ _)

/-- The first family answered from a table. -/
def known₁ (t : (x : Q) → R x) : (x : Q ⊕ Z) → Prog (Q ⊕ Z) (Two R V) (Two R V x) | .inl x => pure (t x) | .inr z => call (R := Two R V) (.inr z)
theorem redraw (τ : PMF Ω) (tab : Ω → (x : Q) → R x) (ν : (z : Z) → PMF (V z)) (p : Prog (Q ⊕ Z) (Two R V) α) (φ : α → ℝ≥0∞) :
    mean ((Core.beside (table τ tab) (.random ν)).law p) φ =
      mean ((Core.beside (table τ tab) (.random ν)).law (sample τ >>= fun ω => p.via (known₁ (tab ω)))) φ := by
  have one (ω e : Ω) (T) : mean (lawWith (next (table τ tab) ν) (p.via (known₁ (tab ω))) (e, T)) (fun r => φ r.1) =
      mean (lawWith (next (table τ tab) ν) p (ω, T)) fun r => φ r.1 := by
    induction p generalizing T with
    | ret a => simp only [Prog.via, lawWith, mean_pure]
    | draw d k ih => simp only [Prog.via, lawWith, mean_bind, ih]
    | ask x k ih =>
      cases x with
      | inl y =>
        refine (ih (tab ω y) T).trans ?_
        have : next (table τ tab) ν (.inl y) (ω, T) = .pure (tab ω y, ω, T) := PMF.pure_map _ _
        rw [lawWith, this, PMF.pure_bind]
      | inr z =>
        show mean ((next (table τ tab) ν (.inr z) (e, T)).bind fun r => lawWith _ ((k r.1).via _) r.2) _ = _
        rw [lawWith, mean_bind, mean_bind, next, next, mean_map, mean_map]
        exact mean_congr _ fun r _ => ih _ _
  rw [mean_beside, mean_beside]
  simp only [mean_lawWith_sample_seq]
  exact ((mean_congr _ fun e _ => mean_congr _ fun ω _ => one ω e _).trans (mean_const _ _)).symm
/-- An inequality that holds on each table of the random oracle, in the mean over the draw, holds in the world. -/
theorem transfer_mean (τ : PMF Ω) (tab : Ω → (x : Q) → R x) (ν : (z : Z) → PMF (V z))
    (p₀ : Prog (Q ⊕ Z) (Two R V) α) (φ₀ : α → ℝ≥0∞) (p : Prog (Q ⊕ Z) (Two R V) β) (φ : β → ℝ≥0∞) (c : ℝ≥0∞)
    (h : ∀ g, mean τ (fun ω => mean (fixed (both (tab ω) g) p₀) φ₀) ≤ mean τ (fun ω => mean (fixed (both (tab ω) g) p) φ) + c) :
    mean ((Core.beside (table τ tab) (.random ν)).law p₀) φ₀ ≤ mean ((Core.beside (table τ tab) (.random ν)).law p) φ + c := by
  rw [redraw, redraw τ tab ν p]
  refine transfer_one τ tab ν _ _ _ _ c fun ω g => ?_
  have e {δ : Type} (u : Prog (Q ⊕ Z) (Two R V) δ) (ψ) : mean (fixed (both (tab ω) g) (sample τ >>= fun w => u.via (known₁ (tab w)))) ψ =
      mean τ fun w => mean (fixed (both (tab w) g) u) ψ :=
    (mean_bind _ _ _).trans (mean_congr _ fun w _ => congrArg (mean · ψ) (fixed_via (fun x => by cases x <;> rfl) u))
  rw [e, e]; exact h g
end Vrf.Symmetric.AesMode
