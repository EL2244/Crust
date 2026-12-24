import Common.Tools.Law
import Seed.Statement.Prob
/-! # The worst mean of a program

`worst p g` is the mean of g over the draws of p when each call gets the answer that makes it largest. It bounds the mean
under any host, so a potential that no answer of a host raises bounds a whole run. `Can p a` says that some draws and
answers give the result a. -/
noncomputable section
namespace Vrf.Math
open Classical Common
open scoped ENNReal
variable {Q Q' α β σ τ : Type} {R : Q → Type} {R' : Q' → Type}

def worst : Prog Q R α → (α → ℝ≥0∞) → ℝ≥0∞
  | .ret a, g => g a
  | .draw p k, g => mean p fun b => worst (k b) g
  | .ask _ k, g => ⨆ r, worst (k r) g
def Can : Prog Q R α → α → Prop
  | .ret a, b => a = b
  | .draw _ k, a => ∃ b, Can (k b) a
  | .ask _ k, a => ∃ r, Can (k r) a

@[simp] theorem worst_pure (a : α) (g : α → ℝ≥0∞) : worst (pure a : Prog Q R α) g = g a := rfl
theorem worst_bind (p : Prog Q R α) (f : α → Prog Q R β) (g : β → ℝ≥0∞) :
    worst (p >>= f) g = worst p fun a => worst (f a) g := by
  change worst (p.bind f) g = _
  induction p with
  | ret a => rfl
  | draw p k ih => simp only [Prog.bind, worst, ih]
  | ask x k ih => simp only [Prog.bind, worst, ih]
theorem worst_map (f : α → β) (p : Prog Q R α) (g : β → ℝ≥0∞) : worst (f <$> p) g = worst p fun a => g (f a) :=
  worst_bind p _ g
theorem worst_sample_seq (l : PMF α) (f : α → Prog Q R β) (g : β → ℝ≥0∞) :
    worst (sample l >>= f) g = mean l fun a => worst (f a) g := rfl
@[simp] theorem can_pure {a b : α} : Can (pure a : Prog Q R α) b ↔ a = b := Iff.rfl
theorem can_bind {p : Prog Q R α} {f : α → Prog Q R β} {b : β} : Can (p >>= f) b ↔ ∃ a, Can p a ∧ Can (f a) b := by
  change Can (p.bind f) b ↔ _
  induction p with
  | ret a => simp [Prog.bind, Can]
  | draw p k ih => simp only [Prog.bind, Can, ih]; tauto
  | ask x k ih => simp only [Prog.bind, Can, ih]; tauto
theorem can_map {f : α → β} {p : Prog Q R α} {b : β} : Can (f <$> p) b ↔ ∃ a, Can p a ∧ f a = b := can_bind
@[simp] theorem can_sample (l : PMF α) (a : α) : Can (sample l : Prog Q R α) a := ⟨a, rfl⟩
@[simp] theorem can_call (x : Q) (a : R x) : Can (call x : Prog Q R (R x)) a := ⟨a, rfl⟩
theorem can_via {h : (x : Q) → Prog Q' R' (R x)} {p : Prog Q R α} {a : α} (c : Can (p.via h) a) : Can p a := by
  induction p with
  | ret a => exact c
  | draw p k ih => exact c.imp fun b => ih b
  | ask x k ih => obtain ⟨r, -, c⟩ := can_bind.1 c; exact ⟨r, ih r c⟩
theorem leaves_iff {P : α → Prop} {p : Prog Q R α} : Leaves P p ↔ ∀ a, Can p a → P a := by
  induction p with
  | ret a => simp [Leaves, Can]
  | draw p k ih => simp only [Leaves, Can, ih]; tauto
  | ask x k ih => simp only [Leaves, Can, ih]; tauto
theorem can_of_mem {h : (x : Q) → σ → PMF (R x × σ)} {p : Prog Q R α} {s : σ} {r : α × σ}
    (hr : r ∈ (lawWith h p s).support) : Can p r.1 := lawWith_leaves (leaves_iff.2 fun _ c => c) s r hr

theorem worst_mono {p : Prog Q R α} {g g' : α → ℝ≥0∞} (h : ∀ a, Can p a → g a ≤ g' a) : worst p g ≤ worst p g' := by
  induction p with
  | ret a => exact h a rfl
  | draw p k ih => exact mean_mono _ fun b _ => ih b fun a c => h a ⟨b, c⟩
  | ask x k ih => exact iSup_mono fun r => ih r fun a c => h a ⟨r, c⟩
theorem worst_le {p : Prog Q R α} {g : α → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ a, Can p a → g a ≤ c) : worst p g ≤ c := by
  induction p with
  | ret a => exact h a rfl
  | draw p k ih => exact mean_le _ fun b _ => ih b fun a c => h a ⟨b, c⟩
  | ask x k ih => exact iSup_le fun r => ih r fun a c => h a ⟨r, c⟩
theorem worst_add (p : Prog Q R α) (g g' : α → ℝ≥0∞) : worst p (fun a => g a + g' a) ≤ worst p g + worst p g' := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact (mean_mono _ fun b _ => ih b).trans_eq (mean_add _ _ _)
  | ask x k ih =>
    exact iSup_le fun r => (ih r).trans (add_le_add (le_iSup (fun r => worst (k r) g) r) (le_iSup (fun r => worst (k r) g') r))
theorem worst_via (h : (x : Q) → Prog Q' R' (R x)) (p : Prog Q R α) (g : α → ℝ≥0∞) : worst (p.via h) g ≤ worst p g := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact mean_mono _ fun b _ => ih b
  | ask x k ih =>
    exact (worst_bind _ _ _).trans_le (worst_le fun r _ => (ih r).trans (le_iSup (fun r => worst (k r) g) r))
/-- No host does better than the worst answers. -/
theorem mean_le_worst (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog Q R α) (s : σ) (g : α → ℝ≥0∞) :
    mean (lawWith h p s) (fun r => g r.1) ≤ worst p g := by
  induction p generalizing s with
  | ret a => simp [lawWith, worst]
  | draw p k ih => simp only [lawWith, mean_bind]; exact mean_mono _ fun b _ => ih b s
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    exact mean_le _ fun r _ => (ih r.1 r.2).trans (le_iSup (fun r => worst (k r) g) r.1)
theorem law_le_worst (E : Env Q R) (p : Prog Q R α) (g : α → ℝ≥0∞) : mean (E.law p) g ≤ worst p g := by
  rw [Env.mean_law]; exact mean_le _ fun s _ => mean_le_worst _ p s g
theorem pr_le_worst (E : Env Q R) (p : Prog Q R α) (W : α → Prop) {e : ℝ} (he : 0 ≤ e)
    (h : worst p (fun a => ind (W a)) ≤ .ofReal e) : E.Pr (W <$> p) ≤ e := by
  refine E.pr_le_ofReal he ?_
  rw [← mean_ind_true, Env.law_map, mean_map]
  exact (law_le_worst E p _).trans h
/-- A potential that no answer of the host raises is not raised by a run. -/
theorem worst_serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {Ψ : σ → ℝ≥0∞}
    (hh : ∀ x s, worst (h x s) (fun r => Ψ r.2) ≤ Ψ s) (p : Prog Q R α) (s : σ) :
    worst (p.serve h s) (fun r => Ψ r.2) ≤ Ψ s := by
  induction p generalizing s with
  | ret a => rfl
  | draw p k ih => exact mean_le _ fun b _ => ih b s
  | ask x k ih => exact (worst_bind _ _ _).trans_le ((worst_mono fun r _ => ih r.1 r.2).trans (hh x s))
/-- An invariant that each answer keeps unless the event L comes, and a potential Φ that pays for L while the invariant
holds. Then the invariant fails at the end with a chance of at most the first potential. -/
theorem worst_serve_inv {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {Inv L : σ → Prop} {Φ : σ → ℝ≥0∞}
    (keep : ∀ x s r, Inv s → Can (h x s) r → ¬ L r.2 → Inv r.2)
    (pay : ∀ x s, Inv s → worst (h x s) (fun r => ind (L r.2) + Φ r.2) ≤ Φ s) (p : Prog Q R α) {s : σ} (hs : Inv s) :
    worst (p.serve h s) (fun r => ind (¬ Inv r.2)) ≤ Φ s := by
  let Ψ (s : σ) : ℝ≥0∞ := min 1 (ind (¬ Inv s) + Φ s)
  have := worst_serve (h := h) (Ψ := Ψ) (fun x s => ?_) p s
  · refine (worst_mono fun r _ => le_min (ind_le_one _) le_self_add).trans (this.trans ((min_le_right _ _).trans_eq ?_))
    rw [ind_neg (not_not.2 hs), zero_add]
  · refine le_min (worst_le fun r _ => min_le_left _ _) ?_
    by_cases hs : Inv s
    · rw [ind_neg (not_not.2 hs), zero_add]
      refine (worst_mono fun r c => (min_le_right _ _).trans (add_le_add_left (ind_mono fun n => ?_) _)).trans (pay x s hs)
      exact by_contra fun l => n (keep x s r hs c l)
    · rw [ind_pos hs]; exact (worst_le fun r _ => min_le_left _ _).trans le_self_add

theorem mean_unif_share [Fintype α] [Nonempty α] (E : α → Prop) :
    mean (unif α) (fun a => ind (E a)) = .ofReal (Seed.share E) := by
  rw [mean_unif, Seed.share, ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos), ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast, Finset.card_filter]
  simp [ind]
end Vrf.Math
