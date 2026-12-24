import ConcreteGap.Chain.Induction

/-!
# A circuit that takes turns does not learn the key

The induction is run over all stages, first for fixed messages, and then on average over uniform messages.
-/

noncomputable section
namespace ConcreteGap.SeedChain
open Complexity Finset Classical Chain

variable {T : Type} [Fintype T] {a b : ℕ → ℕ}

section FixedMessages
variable {c : SeedChain T a b} {I : ℕ → Finset T} {gift : ℕ → Seed a b 0 → (T → F2) → ℕ} {K j : ℕ} {g : ℕ → ℝ}
  {A : Seed a b 0 → (T → F2) → F2} {ι : ℝ}

variable (c I gift) in
/-- The probability that the cell of the waiting half has fewer than `2 ^ H` elements, for a uniform next sample. -/
def smallCell (j : ℕ) (H : ℝ) : ℝ :=
  (unif _).ex fun σ => (unif _).ex fun π' =>
    (unif _).pr fun t => (#(c.unseen j (I j) (c.sampled (j + 1) π') (gift j σ) σ t) : ℝ) < 2 ^ H

/-- With an independent seed, the next seed is rarely too likely. -/
theorem Extracts.mean_surplus_le {H ε : ℝ} (h : c.Extracts j ι H ε) (stages : c.HasStages K) (hj : j < K) (hι : 0 ≤ ι) :
    mean (fun σ t => (unif _).ex fun u => (unif _).ex fun u' => max (c.nextDensity I gift j σ t u u' - (1 + ι)) 0) ≤
      ε + c.smallCell I gift j H := by
  refine le_of_le_of_eq (Law.ex_mono _ fun σ => le_of_eq_of_le ?_ (Law.ex_mono (unif _) fun π' =>
    h.ex_unevenness_le (I := I j) (J := c.sampled (j + 1) π') (gift := gift j σ) (σ := σ) stages hj hι))
    (by simp only [smallCell, Law.ex_add, Law.ex_const])
  refine .trans (Law.ex_congr _ fun t => ?_) (Law.ex_comm _ _ _)
  refine (Law.ex_congr _ fun u => ex_unif_pair _).trans ((Law.ex_comm _ _ _).trans (Law.ex_congr _ fun π' => ?_))
  exact ex_offset (fun x => max (x - (1 + ι)) 0) (c.unseen j (I j) (c.sampled (j + 1) π') (gift j σ) σ t) _ t π'

/-- With an independent seed for the last stage, a given key `k` is rarely too unlikely. -/
theorem Extracts.mean_deficit_le {H ε : ℝ} (h : c.Extracts j ι H ε) (stages : c.HasStages (j + 1)) (hι : 0 ≤ ι)
    (k : Seed a b (j + 1)) :
    mean (fun σ t => (unif _).ex fun u => max (1 - c.nextDensity I gift j σ t u k) 0) ≤
      ι + (ε + c.smallCell I gift j H) := by
  have only (rest) : (k.1, rest) = k :=
    Prod.ext rfl (Prod.ext (funext fun i => (i.cast stages.seed_last.1).elim0)
      (funext fun i => (i.cast stages.seed_last.2).elim0))
  have each (σ t) : (unif _).ex (fun u => max (1 - c.nextDensity I gift j σ t u k) 0) ≤ ι + (unif _).ex fun π =>
      (unif _).ex fun h => unevenness ι (c.unseen j (I j) ∅ (gift j σ) σ t) (c.digest j (c.state j σ t) π h) t := by
    have offset := ex_offset (fun x => max (1 - x) 0) (c.unseen j (I j) ∅ (gift j σ) σ t) (c.state j σ t) t k.1
    simp only [only, Law.ex_const] at offset
    simp only [nextDensity, stages.sampled_last, offset]
    exact le_of_le_of_eq (Law.ex_mono _ fun π => Law.ex_mono _ fun h => ex_deficit_le hι (unseen_nonempty t) _ t)
      (by simp only [Law.ex_add, Law.ex_const])
  refine (Law.ex_mono _ fun σ => Law.ex_mono _ (each σ)).trans ?_
  have extracts := Law.ex_mono (unif _) fun σ =>
    h.ex_unevenness_le (I := I j) (J := ∅) (gift := gift j σ) (σ := σ) stages j.lt_succ_self hι
  simp only [smallCell, Law.ex_add, Law.ex_const, stages.sampled_last] at extracts ⊢
  exact add_le_add le_rfl extracts

/-- The paper's theorem that the halves take turns, for fixed messages: the answer is `y` together with any given key `k`
nearly as often as if the key were independent. -/
theorem answer_nearly_independent {ι' : ℝ} {H ε : ℕ → ℝ} (stages : c.HasStages (K + 1))
    (turns : TakesTurns (K + 1) I g gift A) (hι : 0 ≤ ι) (hι' : 0 ≤ ι')
    (extracts : ∀ j < K + 1, c.Extracts j (if j < K then ι else ι') (H j) (ε j)) (k : Seed a b (K + 1)) (y : F2) :
    mean (fun σ t => if A σ t = y then 1 else 0) ≤ Fintype.card (Seed a b (K + 1)) *
      mean (fun σ t => if c.seed (K + 1) σ t = k then if A σ t = y then 1 else 0 else 0) +
        (1 + ι) * (ι' + ∑ j ∈ range (K + 1), (ε j + c.smallCell I gift j (H j))) := by
  have fresh (j) (hj : j ≤ K) : c.Fresh I gift ι j ((1 + ι) * ∑ i ∈ range j, (ε i + c.smallCell I gift i (H i))) := by
    induction j with
    | zero => simpa using fresh_zero turns hι
    | succ j ih =>
      have this_stage := extracts j (by omega)
      rw [ite_eq_left (by omega)] at this_stage
      rw [sum_range_succ_comm, mul_add]
      exact (ih (by omega)).succ stages turns (by omega) hι (this_stage.mean_surplus_le stages (by omega) hι)
  have last_stage := extracts K K.lt_succ_self
  rw [ite_eq_right (lt_irrefl K)] at last_stage
  refine ((fresh K le_rfl).answer stages turns hι k y
    (last_stage.mean_deficit_le stages hι' k)).trans_eq ?_
  rw [sum_range_succ]
  ring

/-- The cell is small only if the next sample is large or many bits are excluded. -/
theorem smallCell_le {H X s : ℝ} (stages : c.HasStages K) (turns : TakesTurns K I g gift A) (hj : j < K)
    (enough : H + 60 + X + s ≤ #(I j) - g j) :
    c.smallCell I gift j H ≤ 1 / 2 ^ 60 +
      ((unif _).ex fun σ => (unif _).pr fun t => X < #(I j ∩ c.excluded j (c.state j σ t))) +
      (unif _).pr fun π' => s < #(c.sampled (j + 1) π') := by
  have each (σ : Seed a b 0) : ((unif _).ex fun π' =>
        (unif _).pr fun t => (#(c.unseen j (I j) (c.sampled (j + 1) π') (gift j σ) σ t) : ℝ) < 2 ^ H) ≤
      1 / 2 ^ 60 + ((unif _).pr fun t => X < #(I j ∩ c.excluded j (c.state j σ t))) +
        (unif _).pr fun π' => s < #(c.sampled (j + 1) π') :=
    Law.ex_le_add_pr _ (add_nonneg (by positivity) (Law.pr_nonneg _ _)) (fun _ => Law.pr_le_one _ _) fun π' few =>
      stages.pr_unseen_small hj (turns.short j hj σ) (by linarith [not_lt.1 few])
  simpa only [smallCell, Law.ex_add, Law.ex_const] using Law.ex_mono (unif _) each

end FixedMessages

variable {M : Type} [Fintype M] [Nonempty M]

/-- Stage `j` of the chains `c m`, for uniform messages `m`, works with error `ε` if `E` bits stay hidden after a fraction
`δ` is given away. The entropy pays for extraction (`H`), for the excess of excluded bits over their mean (`Δ`), and for
the next sample (`s`). -/
def StageWorks (c : M → SeedChain T a b) (j : ℕ) (ι δ E ε : ℝ) : Prop :=
  ∃ H Δ s ε₁ ε₂ ε₃ : ℝ, H + 60 + Δ + s ≤ E ∧ ε₁ + 1 / 2 ^ 60 + ε₂ + ε₃ ≤ ε ∧
    (∀ m, (c m).Extracts j ι H ε₁) ∧
    (∀ σ t (J : Finset T), (unif M).pr (fun m => δ * #J + Δ < #(J ∩ (c m).excluded j ((c m).state j σ t))) ≤ ε₂) ∧
    ∀ m, (unif _).pr (fun π' => s < #((c m).sampled (j + 1) π')) ≤ ε₃

/-- **A circuit that takes turns cannot tell the key from a uniform string.** The circuit `A m k` may depend in any way on
the messages `m` and on the string `k` that it is offered. It gives the answer `y k` nearly as often when `k` is the key. -/
theorem secure_of_turns {c : M → SeedChain T a b} {K : ℕ} {ι ι' : ℝ} {δ E ε g : ℕ → ℝ} {I : ℕ → Finset T} (pos : 0 < K)
    (stages : ∀ m, (c m).HasStages K) (hι : 0 ≤ ι) (hι' : 0 ≤ ι')
    (works : ∀ j < K, StageWorks c j (if j + 1 < K then ι else ι') (δ j) (E j) (ε j))
    (hidden : ∀ j < K, E j ≤ (1 - δ j) * #(I j) - g j) {A : M → Seed a b K → Seed a b 0 → (T → F2) → F2}
    (turns : ∀ m k, ∃ gift, TakesTurns K I g gift (A m k)) (y : Seed a b K → F2) :
    ((unif M).ex fun m => mean fun σ t => (unif _).pr fun k => A m k σ t = y k) ≤
      ((unif M).ex fun m => mean fun σ t => if A m ((c m).seed K σ t) σ t = y ((c m).seed K σ t) then 1 else 0) +
      (1 + ι) * (ι' + ∑ j ∈ range K, ε j) := by
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le' pos
  simp only [Nat.succ_eq_add_one, zero_add, Nat.add_lt_add_iff_right] at *
  choose gift turns using turns
  choose! H Δ s ε₁ ε₂ ε₃ entropy error extracts excluded sampled using works
  have small (k j) (hj : j < K + 1) : ε₁ j + (unif M).ex (fun m => (c m).smallCell I (gift m k) j (H j)) ≤ ε j := by
    have enough : H j + 60 + (δ j * #(I j) + Δ j) + s j ≤ #(I j) - g j := by linarith [entropy j hj, hidden j hj]
    have bound := Law.ex_mono (unif M) fun m =>
      (smallCell_le (stages m) (turns m k) hj enough).trans (add_le_add le_rfl (sampled j hj m))
    simp only [Law.ex_add, Law.ex_const] at bound
    rw [Law.ex_comm] at bound
    have few : ((unif _).ex fun σ => (unif M).ex fun m => (unif _).pr fun t =>
        δ j * #(I j) + Δ j < #(I j ∩ (c m).excluded j ((c m).state j σ t))) ≤ ε₂ j := by
      refine Law.ex_le_const _ fun σ => ?_
      simp only [Law.pr_eq]
      rw [Law.ex_comm]
      exact Law.ex_le_const _ fun t => by rw [← Law.pr_eq]; exact excluded j hj σ t (I j)
    linarith [error j hj]
  have each (k) : ((unif M).ex fun m => mean fun σ t => if A m k σ t = y k then 1 else 0) ≤
      Fintype.card (Seed a b (K + 1)) * ((unif M).ex fun m =>
        mean fun σ t => if (c m).seed (K + 1) σ t = k then if A m k σ t = y k then 1 else 0 else 0) +
      (1 + ι) * (ι' + ∑ j ∈ range (K + 1), ε j) := by
    refine (Law.ex_mono _ fun m => answer_nearly_independent (stages m) (turns m k) hι hι'
      (fun j hj => extracts j hj m) k (y k)).trans ?_
    simp only [Law.ex_add, Law.ex_const_mul, Law.ex_const, Law.ex_sum]
    gcongr with j hj
    exact small k j (mem_range.1 hj)
  have total := Law.ex_mono (unif _) each
  rw [Law.ex_add, Law.ex_const, Law.ex_const_mul, ← sum_eq_card_mul_ex_unif, Law.ex_comm] at total
  simp only [mean, ← Law.ex_sum, sum_ite_eq, mem_univ, ite_true] at total
  refine le_of_eq_of_le (Law.ex_congr _ fun m => ?_) total
  simp only [mean, Law.pr_eq]
  exact (Law.ex_congr _ fun σ => Law.ex_comm _ _ _).trans (Law.ex_comm _ _ _)

end ConcreteGap.SeedChain
