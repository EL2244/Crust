import Common.Tools.Law
/-! # Small facts on runs and uniform tables: identical until bad, and drawing one entry again -/
noncomputable section
namespace Vrf.Math
open Common Classical Function
open scoped ENNReal
variable {Q α σ ι β : Type} {R : Q → Type}

/-- Once a state is bad, all later states are. -/
theorem mean_lawWith_bad {g : (x : Q) → σ → PMF (R x × σ)} {Bad : σ → Prop} (keep : ∀ x s, Bad s → ∀ r ∈ (g x s).support, Bad r.2)
    (p : Prog Q R α) {s : σ} (b : Bad s) {φ : α × σ → ℝ≥0∞} (z : ∀ r, Bad r.2 → φ r = 0) : mean (lawWith g p s) φ = 0 :=
  le_antisymm (mean_le _ fun r hr => (z r (lawWith_inv keep p b r hr)).le) zero_le
/-- **Identical until bad.** Two hosts give the same law to answers that leave the state good. -/
theorem mean_lawWith_until {g g' : (x : Q) → σ → PMF (R x × σ)} {Bad : σ → Prop}
    (keep : ∀ x s, Bad s → ∀ r ∈ (g x s).support, Bad r.2) (keep' : ∀ x s, Bad s → ∀ r ∈ (g' x s).support, Bad r.2)
    (same : ∀ x s, ¬Bad s → ∀ ψ : R x × σ → ℝ≥0∞, (∀ r, Bad r.2 → ψ r = 0) → mean (g x s) ψ = mean (g' x s) ψ)
    (p : Prog Q R α) (s : σ) {φ : α × σ → ℝ≥0∞} (z : ∀ r, Bad r.2 → φ r = 0) :
    mean (lawWith g p s) φ = mean (lawWith g' p s) φ := by
  induction p generalizing s with
  | ret a => rfl
  | draw l k ih => simp only [lawWith, mean_bind, ih]
  | ask x k ih =>
    by_cases b : Bad s
    · rw [mean_lawWith_bad keep _ b z, mean_lawWith_bad keep' _ b z]
    · simp only [lawWith, mean_bind, ih]
      exact same x s b _ fun r hr => mean_lawWith_bad keep' _ hr z
/-- The same, where the hosts agree only on states that meet an invariant of the second. -/
theorem mean_lawWith_until_inv {g g' : (x : Q) → σ → PMF (R x × σ)} {Bad Inv : σ → Prop}
    (keep : ∀ x s, Bad s → ∀ r ∈ (g x s).support, Bad r.2) (keep' : ∀ x s, Bad s → ∀ r ∈ (g' x s).support, Bad r.2)
    (inv : ∀ x s, Inv s → ∀ r ∈ (g' x s).support, Inv r.2)
    (same : ∀ x s, Inv s → ∀ ψ : R x × σ → ℝ≥0∞, (∀ r, Bad r.2 → ψ r = 0) → mean (g x s) ψ = mean (g' x s) ψ)
    (p : Prog Q R α) {s : σ} (hs : Inv s) {φ : α × σ → ℝ≥0∞} (z : ∀ r, Bad r.2 → φ r = 0) :
    mean (lawWith g p s) φ = mean (lawWith g' p s) φ := by
  induction p generalizing s with
  | ret a => rfl
  | draw l k ih => simp only [lawWith, mean_bind]; exact mean_congr _ fun b _ => ih b hs
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    rw [same x s hs _ fun r hr => mean_lawWith_bad keep _ hr z]
    exact mean_congr _ fun r hr => ih _ (inv x s hs r hr)
/-- Drawing one entry of a uniform table again changes nothing. -/
theorem mean_unif_update [Fintype ι] [DecidableEq ι] [Fintype β] [Nonempty β] (i : ι) (φ : (ι → β) → ℝ≥0∞) :
    mean (unif (ι → β)) (fun s => mean (unif β) fun z => φ (update s i z)) = mean (unif (ι → β)) φ := by
  let e : (ι → β) × β → (ι → β) × β := fun p => (update p.1 i p.2, p.1 i)
  have inv : Involutive e := fun p => by simp [e]
  rw [← mean_unif_prod (g := fun p : (ι → β) × β => φ (update p.1 i p.2)), ← mean_const (unif β) (mean _ φ), mean_comm,
    ← mean_unif_prod (g := fun p : (ι → β) × β => φ p.1), ← mean_unif_equiv inv.toPerm fun p => φ p.1]
  rfl
/-- A union bound over a finite set is its size times the chance at a uniform guess. -/
theorem mean_exists_le_card [Fintype ι] [Nonempty ι] (p : PMF α) (E : ι → α → Prop) :
    mean p (fun a => ind (∃ i, E i a)) ≤ Fintype.card ι * mean (unif ι) fun i => mean p fun a => ind (E i a) := by
  rw [mean_unif, ENNReal.mul_div_cancel (by simp) (by simp)]
  simpa using mean_ind_exists_le Finset.univ p E
theorem _root_.Common.Env.mean_seq_pure (E : Env Q R) (p : Prog Q R α) (f : α → β) (φ : β → ℝ≥0∞) :
    mean (E.law (p >>= fun a => pure (f a))) φ = mean (E.law p) fun a => φ (f a) := by
  rw [bind_pure_comp, Env.law_map, mean_map]

end Vrf.Math
