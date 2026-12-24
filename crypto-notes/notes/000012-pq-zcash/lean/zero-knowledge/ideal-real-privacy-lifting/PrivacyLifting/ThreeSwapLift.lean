import PrivacyLifting.FailingEntryStatements
import PrivacyLifting.HoeffdingHaltedRuns
import PrivacyLifting.MeetingCount
open Finset Classical
noncomputable section
namespace SearchSampler
variable {S Y : Type} [Fintype Y]

def pl (next : S → Y → S) (halt flag out : S → Prop) (K : S → Y → ℝ) : ℕ → S → ℝ :=
  run (fun s y => if halt s ∨ flag s then s else next s y) ⊥ (fun s => ¬ halt s ∧ (flag s ∨ out s)) K
variable (next : S → Y → S) (halt flag out fail : S → Prop) {K D : S → Y → ℝ}
theorem pl_mem (hK : ∀ s, IsLaw (K s)) (n : ℕ) (s : S) : 0 ≤ pl next halt flag out K n s ∧ pl next halt flag out K n s ≤ 1 :=
  run_mem _ _ _ K hK n s
theorem pl_halt {s : S} (h : halt s) (n : ℕ) : pl next halt flag out K n s = 0 := by
  induction n with
  | zero => simp [pl, run, h]
  | succ n ih => unfold pl at ih ⊢; rw [run]; simp [h, ih]
theorem pl_flag (hK : ∀ s, IsLaw (K s)) {s : S} (h : ¬ halt s) (f : flag s) (n : ℕ) : pl next halt flag out K n s = 1 := by
  induction n with
  | zero => simp [pl, run, h, f]
  | succ n ih => unfold pl at ih ⊢; rw [run]; simp [f, ih, (hK s).2]
theorem pl_succ {s : S} (h : ¬ halt s) (f : ¬ flag s) (n : ℕ) :
    pl next halt flag out K (n + 1) s = ∑ y, K s y * pl next halt flag out K n (next s y) := by
  unfold pl; rw [run]; simp [h, f]
theorem pl_irrel (hK : ∀ s, IsLaw (K s)) (hD : ∀ s, IsLaw (D s)) (e : ∀ s, ¬ halt s → ¬ flag s → K s = D s) (n : ℕ) :
    ∀ s, pl next halt flag out K n s = pl next halt flag out D n s := by
  induction n with
  | zero => intro s; simp [pl, run]
  | succ n ih =>
    intro s
    by_cases h : halt s
    · rw [pl_halt _ _ _ _ h, pl_halt _ _ _ _ h]
    by_cases f : flag s
    · rw [pl_flag _ _ _ _ hK h f, pl_flag _ _ _ _ hD h f]
    rw [pl_succ _ _ _ _ h f, pl_succ _ _ _ _ h f, e s h f]; simp only [ih]
theorem selfKL (p : Y → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) : (∀ y, p y = 0 → p y = 0) ∧ ∑ y, p y * Real.log (p y / p y) ≤ δ :=
  ⟨fun _ e => e, le_of_eq_of_le (sum_eq_zero fun y _ => by by_cases e : p y = 0 <;> simp [e]) hδ⟩
theorem pl_swap {δ : ℝ} (hδ : 0 ≤ δ) (hK : ∀ s, IsLaw (K s)) (hD : ∀ s, IsLaw (D s))
    (hc : ∀ s, ¬ halt s → ¬ flag s → (∀ y, D s y = 0 → K s y = 0) ∧ ∑ y, K s y * Real.log (K s y / D s y) ≤ δ) (n : ℕ) (s : S) :
    |pl next halt flag out K n s - pl next halt flag out D n s| ≤ √(n * δ / 2) := by
  have hK' : ∀ s, IsLaw (if halt s ∨ flag s then D s else K s) := fun s => by split_ifs; exacts [hD s, hK s]
  rw [pl_irrel next halt flag out hK hK' (fun s h f => by simp [h, f])]
  have := swapKL (fun s y => if halt s ∨ flag s then s else next s y) (fun s => ¬ halt s ∧ (flag s ∨ out s)) ⊥
    (fun s => if halt s ∨ flag s then D s else K s) D hδ hK' hD (fun s _ => by
      by_cases c : halt s ∨ flag s
      · simp only [if_pos c]; exact selfKL _ hδ
      · simp only [if_neg c]; exact hc s (fun d => c (Or.inl d)) (fun d => c (Or.inr d))) n s
  rw [run_bot, add_zero] at this
  exact this
theorem add_step {p f g k : Y → ℝ} (hp : IsLaw p) (h : ∀ y, f y ≤ g y + k y) : ∑ y, p y * f y ≤ ∑ y, p y * g y + ∑ y, p y * k y := by
  rw [← sum_add_distrib]; simp only [← mul_add]; exact avg_le hp h
theorem pl_fail (hK : ∀ s, IsLaw (K s)) (n : ℕ) :
    ∀ s, pl next halt flag out K n s ≤ pl next (halt ⊔ fail) flag out K n s + pl next halt fail ⊥ K n s := by
  induction n with
  | zero => intro s; by_cases h : halt s <;> by_cases g : fail s <;> by_cases f : flag s <;> by_cases o : out s <;> simp [pl, run, h, g, f, o]
  | succ n ih =>
    intro s
    have a := pl_mem next halt flag out hK (n + 1) s
    have b := pl_mem next (halt ⊔ fail) flag out hK (n + 1) s
    have c := pl_mem next halt fail ⊥ hK (n + 1) s
    by_cases h : halt s
    · rw [pl_halt _ _ _ _ h]; linarith
    by_cases g : fail s
    · rw [pl_flag _ _ _ ⊥ hK h g]; linarith
    have hg : ¬ (halt ⊔ fail) s := fun d => d.elim h g
    by_cases f : flag s
    · rw [pl_flag _ _ _ _ hK hg f]; linarith
    rw [pl_succ _ _ _ _ h f, pl_succ _ _ _ _ hg f, pl_succ _ _ _ _ h g]
    exact add_step (hK s) fun y => ih _
theorem pl_pay (hK : ∀ s, IsLaw (K s)) (n : ℕ) :
    ∀ s, pl next halt flag out K n s ≤ pl next halt ⊥ out K n s + pl next halt flag ⊥ K n s := by
  induction n with
  | zero => intro s; by_cases h : halt s <;> by_cases f : flag s <;> by_cases o : out s <;> simp [pl, run, h, f, o]
  | succ n ih =>
    intro s
    have a := pl_mem next halt flag out hK (n + 1) s
    have b := pl_mem next halt ⊥ out hK (n + 1) s
    have c := pl_mem next halt flag ⊥ hK (n + 1) s
    by_cases h : halt s
    · rw [pl_halt _ _ _ _ h]; linarith
    by_cases f : flag s
    · rw [pl_flag _ _ _ ⊥ hK h f]; linarith
    rw [pl_succ _ _ _ _ h f, pl_succ _ _ ⊥ _ h not_false, pl_succ _ _ _ _ h f]
    exact add_step (hK s) fun y => ih _
theorem pl_drop (hK : ∀ s, IsLaw (K s)) (n : ℕ) : ∀ s, pl next halt ⊥ out K n s ≤ pl next ⊥ ⊥ out K n s := by
  induction n with
  | zero => intro s; by_cases h : halt s <;> by_cases o : out s <;> simp [pl, run, h, o]
  | succ n ih =>
    intro s
    by_cases h : halt s
    · rw [pl_halt _ _ _ _ h]; exact (pl_mem next ⊥ ⊥ out hK (n + 1) s).1
    rw [pl_succ _ _ ⊥ _ h not_false, pl_succ _ ⊥ ⊥ _ not_false not_false]
    exact avg_le (hK s) fun y => ih _

theorem lift3 : Lift3 := by
  intro S X Y _ _ μ μ' next next' halt flag out fail up halt' flag' out' hdr hdr' D K KS K' δ ξ R hδ hμ hμ' hD hK C G G' h1 h2 hop
  have k1 := fun s => (hK s).1
  have k2 := fun s => (hK s).2.1
  have k3 := fun s => (hK s).2.2
  have hM : ∀ s, IsLaw (if up s then D (hdr s) else K s) := fun s => by split_ifs; exacts [hD _, k1 s]
  have h1' := fun s (a : ¬ (halt ⊔ fail) s) (b : ¬ flag s) =>
    h1 s (fun d => d.elim (fun e => a (Or.inl e)) fun e => e.elim (fun e => a (Or.inr e)) b)
  have A : ∀ s, pl next halt flag out K R s ≤ pl next (halt ⊔ fail) flag out KS R s + (pl next halt fail ⊥ K R s + 2 * √(R * δ / 2)) := fun s => by
    have a := abs_le.mp (pl_swap next (halt ⊔ fail) flag out hδ k1 hM (fun s a b => by
      have := h1' s a b
      by_cases u : up s
      · simp only [if_pos u] at this ⊢; exact this.1
      · simp only [if_neg u]; exact selfKL _ hδ) R s)
    have b := abs_le.mp (pl_swap next (halt ⊔ fail) flag out hδ k2 hM (fun s a b => by
      have := h1' s a b
      by_cases u : up s
      · simp only [if_pos u] at this ⊢; exact this.2
      · simp only [if_neg u] at this ⊢; rw [this]; exact selfKL _ hδ) R s)
    linarith [a.2, b.1, pl_fail next halt flag out fail k1 R s]
  have B : ∀ s, pl next' halt' flag' out' K' R s ≤
      pl next' ⊥ ⊥ out' (fun s => D (hdr' s)) R s + (pl next' halt' flag' ⊥ K' R s + √(R * δ / 2)) := fun s => by
    have a := abs_le.mp (pl_swap next' halt' ⊥ out' hδ k3 (fun s => hD (hdr' s)) (fun s a _ => h2 s a) R s)
    linarith [a.2, pl_pay next' halt' flag' out' k3 R s, pl_drop next' halt' out' (fun s => hD (hdr' s)) R s]
  have A' := avg_le hμ A
  have B' := avg_le hμ' B
  simp only [mul_add, sum_add_distrib, ← sum_mul, hμ.2, hμ'.2, one_mul] at A' B'
  simp only [G, G', play] at hop ⊢
  unfold pl at A' B'
  linarith
end SearchSampler
