import SemiHonest.Short.Phase.Counts
import SemiHonest.Short.Phase.Oracle

/-!
# Eve's groups are hard to find

Someone who has not seen Eve's work, and knows the oracle only on a table `D`, names a point `z₀`. It is unlikely to lie in a new
group that avoids `D` (Lemma 9.11(c)). The candidates that would give such a group start with weight at most `q`. The answers in
`D` do not favour them, so their weight stays a martingale, and each of them has only `k` chances to be sampled.
-/

noncomputable section
namespace SemiHonest.Short.Phase
open Classical Finset

variable {Z I S : Type} (ph : Phase Z I S) (D : Table Z Bool) (z₀ : Z) {k : ℕ} {γ : ℝ}

/-- A group of this phase contains `z₀` and avoids `D`. -/
def Found (τ : Notes Z) : Prop := ∃ z, τ.group z ≠ ph.start.group z ∧ z₀ ∈ τ.reach z ∧ ∀ z' ∈ τ.reach z, D z' = none

variable [Fintype Z]

/-- The sample `v` would give such a group. -/
def Findable (v : View Z I S) : Prop := z₀ ∈ v.2.dom.filter ph.start.Free ∧ ∀ z ∈ v.2.dom.filter ph.start.Free, D z = none

theorem found_defer {τ : Notes Z} {z : Z} {v : View Z I S} (mem : z ∈ v.2.dom.filter ph.start.Free) :
    ph.Found D z₀ (τ.defer z (v.2.dom.filter ph.start.Free)) → ph.Found D z₀ τ ∨ ph.Findable D z₀ v := by
  rintro ⟨y, new, found⟩
  by_cases e : y = z
  · rw [e, Notes.reach_defer_self mem] at found
    exact .inr found
  · rw [Notes.reach_defer_of_ne e] at found
    exact .inl ⟨y, by simpa [Notes.defer, e] using new, found⟩

variable [Fintype I] [Fintype S]

/-- The weight of those samples, each counted once for every chance that it has left. -/
def chances (τ : Notes Z) : ℝ := (ph.remaining τ).integral τ.table fun v => ind (ph.Findable D z₀ v) * freeIn τ v.2.dom

theorem chances_nonneg (τ : Notes Z) : 0 ≤ ph.chances D z₀ τ := Side.integral_nonneg _ _ fun _ => by positivity

positivity_lemma chances_nonneg

theorem chances_release {τ : Notes Z} {z : Z} (release : ph.Releasable τ z) (c : Bool) :
    ph.chances D z₀ ((τ.ban z).record z c) ≤ ph.chances D z₀ τ := by
  simp only [chances, freeIn_release release.2.1]
  exact ph.integral_release_le release.1 c fun _ => by positivity

theorem chances_query {τ : Notes Z} {z : Z} (wasFree : ph.start.Free z) (free : τ.Free z) :
    ((D.answer z).ex fun c => ph.chances D z₀ (τ.record z c)) ≤ ph.chances D z₀ τ := by
  have fewer (c) : ph.chances D z₀ (τ.record z c) ≤
      (ph.remaining τ).integral (τ.table.set z c) fun v => ind (ph.Findable D z₀ v) * freeIn τ v.2.dom :=
    (ph.remaining τ).integral_mono _ fun v _ => by grw [freeIn_record free, sub_le_self _ (ind_nonneg _)]
  refine (Law.ex_mono _ fewer).trans_eq ?_
  cases known : D z <;> simp only [Table.answer, known, Option.elim, Law.ex_pure]
  · exact Side.ex_integral_set _ free.1 _
  · refine Side.integral_set_of_unasked _ free.1 _ fun v hz => ?_
    rw [ind_neg fun h : ph.Findable D z₀ v => by simp [h.2 z (mem_filter.2 ⟨hz, wasFree⟩)] at known, zero_mul]

variable {ph}

/-- A deferral is no more likely to give such a group than the chances that it uses up allow. -/
theorem Ready.chances_defer (h : ph.Ready k γ) {τ : Notes Z} {z : Z} (wasFree : ph.start.Free z) (free : τ.Free z)
    (steady : ¬ph.Drifted τ) (risky : ¬ph.Safe τ z) :
    ((ph.sampleGroup τ z).ex fun K =>
        ind (ph.Found D z₀ (τ.defer z K)) + ph.chances D z₀ (τ.defer z K) / (ph.params.p * ph.scale)) ≤
      ind (ph.Found D z₀ τ) + ph.chances D z₀ τ / (ph.params.p * ph.scale) := by
  have sampled := h.ex_sampleGroup_le wasFree steady risky (φ := fun K => ind (ph.Found D z₀ (τ.defer z K)))
    (ind (ph.Found D z₀ τ)) (fun v => ind (ph.Findable D z₀ v)) (fun _ => ind_nonneg _)
    fun v _ hz => (ind_mono (ph.found_defer D z₀ (mem_filter.2 ⟨hz, wasFree⟩))).trans ind_or_le
  have used (K) : ph.chances D z₀ (τ.defer z K) =
      ph.chances D z₀ τ - (ph.remaining τ).integral τ.table fun v => ind (ph.Findable D z₀ v) * ind (z ∈ v.2.dom) := by
    simp only [chances, freeIn_defer free, mul_sub, Side.integral_sub]; rfl
  simp only [used, Law.ex_add, Law.ex_const, sub_div]
  linarith

theorem Ready.chances_initial (h : ph.Ready k γ) : ph.chances D z₀ ph.initial ≤ ph.params.q * ph.scale * k := by
  have rare : ph.receiver.mass ph.initial.table (ph.Findable D z₀) ≤ ph.params.q * ph.scale := by
    by_cases free : ph.start.Free z₀
    · exact (Side.mass_mono _ _ fun v hv => (mem_filter.1 hv.1).1).trans (h.massAt_start free)
    · exact (sum_eq_zero fun v _ => ite_eq_right fun hv => free (mem_filter.1 hv.1).2).trans_le (by positivity [h.suit.q_pos])
  grw [← rare, ← Side.integral_ind, ← Side.integral_mul_const, chances, remaining_initial]
  gcongr with v hv
  exact freeIn_le _ (h.receiver_few v hv)

/-- **Lemma 9.11(c).** -/
theorem Ready.pr_group_le (h : ph.Ready k γ) (D : Table Z Bool) (z₀ : Z) :
    (D.law.ex fun H => (ph.against H).pr fun τ =>
      ∃ z, τ.group z ≠ ph.start.group z ∧ z₀ ∈ τ.reach z ∧ ∀ z' ∈ τ.reach z, D z' = none) ≤ k * ph.params.q / ph.params.p := by
  have := h.suit.q_pos
  have := h.p_pos
  have key := ph.ex_run_le D.answer (fun τ => ind (ph.Found D z₀ τ) + ph.chances D z₀ τ / (ph.params.p * ph.scale)) (fun _ _ => 0)
    (fun τ z release => Law.ex_le_const _ fun c => add_le_add le_rfl (by grw [ph.chances_release D z₀ release c]))
    (fun τ z wasFree _ heavy _ => by
      grw [add_zero, Law.ex_add, Law.ex_div_const, ph.chances_query D z₀ wasFree heavy.1]
      gcongr
      exact Law.ex_le_const _ fun _ => le_rfl)
    fun τ z wasFree steady heavy risky => (h.chances_defer D z₀ wasFree heavy.1 steady risky).trans (add_zero _).ge
  rw [overHeavy_zero, add_zero, ind_neg (P := ph.Found D z₀ ph.initial) fun ⟨_, new, _⟩ => new rfl, zero_add] at key
  calc _ = (ph.run D.answer).ex fun τ => ind (ph.Found D z₀ τ) := ph.ex_against_table D _
    _ ≤ ph.chances D z₀ ph.initial / (ph.params.p * ph.scale) :=
      (Law.ex_mono _ fun τ => le_add_of_nonneg_right (by positivity)).trans key
    _ ≤ _ := div_le_of_le_mul₀ (by positivity) (by positivity) ((h.chances_initial D z₀).trans_eq (by field))

end SemiHonest.Short.Phase
