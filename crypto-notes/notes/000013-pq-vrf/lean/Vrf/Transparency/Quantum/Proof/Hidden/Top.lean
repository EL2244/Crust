import Vrf.Transparency.Quantum.Proof.Hidden.Ends
import Vrf.Transparency.Quantum.Proof.Rounds
import Vrf.Transparency.Proof.Hidden.Ends
/-! # Theorem 4 against quantum queries -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Vrf.Transparency.Post.Entries
open Classical Common Vrf.Nizk Vrf.Core Vrf.Early Alternating Function Anchored
open scoped ENNReal
variable {X Key S F Sh C Sd Z P α : Type} [Field F] [Fintype F] [AddCommGroup Sh] {V : Z → Type} {N : ℕ}
variable [Fintype Key] [Nonempty Key] [Fintype S] [Nonempty S] [Fintype Sd] [Nonempty Sd] (c : Cipher Key F Sh)
  (T : Tester (Anchored.Says S F Sh) (Key × Key) P V) (keep : Bool) (hidden : X → Prop) (E₀ : Env Z V)
theorem pins : Pins (Anchored.labelling (S := S) (C := C) (P := P) (Sd := Sd) c.E) c.rel Anchored.Says.pubs := by
  have one {p : Pub S F} {k k'} (n : ¬ Double (Anchored.labelling (C := C) (P := P) (Sd := Sd) c.E).opens p) (h : c.opens p k) (h' : c.opens p k') :
    k = k' := by_contra fun e => n ⟨k, k', e, h, h'⟩
  rintro (⟨p, l⟩ | ⟨p, l⟩ | ⟨p, p', γ, l⟩) ⟨k, k'⟩ ⟨r, r'⟩ h h' n
  iterate 2 (obtain rfl : k = r := one (n p (by simp [Anchored.Says.pubs])) h.1 h'.1; exact Prod.ext rfl (h.2.1.trans h'.2.1.symm))
  exact Prod.ext (one (n p (by simp [Anchored.Says.pubs])) h.1 h'.1) (one (n p' (by simp [Anchored.Says.pubs])) h.2.1 h'.2.1)
def worth (B : Below X Key S F Sh C P Sd V N Prop) (φ : Prop → ℝ≥0∞) : ℝ≥0∞ := mean (anchoredWorld (X := X) (S := S) (F := F) (C := C) (P := P) (Sd := Sd) E₀).start
  fun w => out (under' c T keep hidden (anchoredWorld E₀).answer) B (Base.first T, w) φ
theorem pr_worth {B : Below X Key S F Sh C P Sd V N Prop} (hB : (orderB Key V hidden).Keeps (fun _ _ => True) B ([], [])) :
    (anchoredWorld E₀).Pr (Prod.fst <$> B.serve (base (Anchored.labelling c.E) T keep) (Base.first T)) =
    (worth c T keep hidden E₀ B ind).toReal := by
  simp only [pr_eq_out, out_serve, worth, ← flat_loosen hidden c T keep _ hB]
theorem worth_sum (B : Below X Key S F Sh C P Sd V N Prop) :
    (worth c T keep hidden E₀ B ind).toReal + (worth c T keep hidden E₀ B fun r => ind ¬ r).toReal = 1 := by
  have top φ (h : ∀ r, φ r ≤ 1) : worth c T keep hidden E₀ B φ ≠ ⊤ := mean_ne_top _ fun _ => mean_le_one _ fun _ => h _
  rw [← ENNReal.toReal_add (top _ ind_le_one) (top _ fun _ => ind_le_one _), worth, worth, ← mean_add]
  exact (congrArg _ ((mean_congr _ fun w _ => mean_ind_add_not _ Prod.fst).trans (mean_const ..))).trans ENNReal.toReal_one
variable (dig : Placed S F C → F) (le : F → F → Bool) (cutA : List (AnchorRow F) → List (List (AnchorRow F)))
  (cut : List (CarryRow F Sh) → List (List (CarryRow F Sh))) (first : ℕ) [Inhabited C] [NeZero N] (A : Anchored.Attacker X Key S F Sh C P Sd V N)
def last (b : Bool) : ℝ := (worth c T keep hidden E₀ (Prod.fst <$> (Anchored.run c dig le cutA cut first hidden b A).serve
  (quiet c fun _ => sample (unif _)) []) ind).toReal
theorem late_sub (hc : (unif F).map c.cut = unif Key) (b) :
    (anchoredWorld E₀).Pr (late (Anchored.labelling c.E) T (stored keep (sealed c (Anchored.run c dig le cutA cut first hidden b A)))) -
      last c T keep hidden E₀ dig le cutA cut first A b =
    sealing (anchoredWorld E₀) further (fun k => c.E k) (sealer c T keep (Anchored.run c dig le cutA cut first hidden b A)) := by
  have o := run_once c dig le cutA cut first (hidden := hidden) (b := b) A
  rw [sealing_eq, late_stored, pr_worth c T keep hidden E₀ (keeps_sealed c _ o ⟨fun _ => id, fun _ => id⟩)]
  conv_rhs => rw [← wipe_run c dig le cutA cut first hidden A]
  rw [sealer_play c T keep _ (keyedAt c) (fun z s => by simp [keyedAt, points, base, further]),
    sealer_play c T keep _ (fun _ => sample (unif _)) fun z s => serve_sample ..,
    pr_worth c T keep hidden E₀ (keeps_quiet c hidden (g := keyedAt c) (fun _ _ => ⟨trivial, fun _ _ => rfl⟩) o),
    pr_worth c T keep hidden E₀ (keeps_quiet c hidden (g := fun _ => sample (unif _)) (fun _ _ _ => rfl) o), last]
  simp only [worth, ← real_end c T keep hidden (calm_world E₀) hc, wipe_run]
theorem last_step (set : Setting F Sh) {a} (hq : Law.Calls (· matches .put ..) A a) :
    |last c T keep hidden E₀ dig le cutA cut first A false - last c T keep hidden E₀ dig le cutA cut first A true| ≤
    2 * (a * N) ^ 2 / Fintype.card F := by
  obtain ⟨S', h⟩ := ideal_ends c T keep hidden (calm_world E₀) dig le cutA cut first set A hq
  have top : ((a * N : ℕ) * ((a * N : ℕ) / Fintype.card F) : ℝ≥0∞) ≠ ⊤ := by finiteness [Fintype.card_ne_zero (α := F)]
  have k b φ (h1 : ∀ r, φ r ≤ 1) : (worth c T keep hidden E₀ (Prod.fst <$> (Anchored.run c dig le cutA cut first hidden b A).serve
      (quiet c fun _ => sample (unif _)) []) φ).toReal ≤ (worth c T keep hidden E₀ S' φ).toReal + (a * N) ^ 2 / Fintype.card F := by
    refine (toReal_le_add (mean_ne_top _ fun _ => mean_le_one _ fun _ => h1 _) top
      ((mean_mono _ fun w _ => h b φ h1 _).trans_eq (mean_add_const ..))).trans_eq ?_
    simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_natCast, ← mul_div_assoc]; push_cast; rw [sq]; rfl
  have := k false _ ind_le_one; have := k true _ ind_le_one
  have := k false (fun r => ind ¬ r) fun _ => ind_le_one _; have := k true (fun r => ind ¬ r) fun _ => ind_le_one _
  have := worth_sum c T keep hidden E₀ S'
  have e b := worth_sum c T keep hidden E₀ (Prod.fst <$> (Anchored.run c dig le cutA cut first hidden b A).serve (quiet c fun _ => sample (unif _)) [])
  have := e false; have := e true
  rw [mul_div_assoc]; unfold last
  exact abs_le.2 ⟨by linarith, by linarith⟩
end Entries
open Entries Anchored in
theorem hidden : Hidden := by
  intro X Key S F Sh C Sd Z P K _ _ _ _ _ _ _ _ _ _ V N _ c Γ T keep dig le cutA cut first hidden E₀ a A M B L W set hc hA hC hq
  have one b := first_round L Γ T (.random oraLaw) argLaw E₀ sup_law (pins c) (run_true c dig le cutA cut first hidden (b := b) set hA hC A) keep
  have w : world (.random oraLaw) argLaw E₀ = W := by unfold W anchoredWorld; congr 1
  simp only [w] at one
  have two b := late_sub c T keep hidden E₀ dig le cutA cut first A hc b
  have three := abs_le.1 (last_step c T keep hidden E₀ dig le cutA cut first A set hq)
  have a := abs_le.1 (one false); have b := abs_le.1 (one true)
  have d := abs_le.1 (congrArg abs (two false)).le; have e := abs_le.1 (congrArg abs (two true)).le
  simp only [Fintype.sum_bool, M, B, L, W] at a b d e ⊢
  rw [abs_le]
  constructor <;> linarith [a.1, a.2, b.1, b.2, d.1, d.2, e.1, e.2, three.1, three.2]
end Vrf.Transparency.Post
