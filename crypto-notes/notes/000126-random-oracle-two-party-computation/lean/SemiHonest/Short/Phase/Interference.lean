import SemiHonest.Short.Phase.Counts

/-!
# A phase costs little potential

This is Lemma 9.15 of the paper, with the first half of Lemma 9.17. A release discards weight, but a fraction `r` of it was
interfering, so the fine that is saved makes up for it. A query matters only to the pairs in which both views contain the point.
A deferral makes a pair interfere only if both views meet the new group, and for the sender that means that the sample shared a
point with her view from the start.
-/

noncomputable section
namespace SemiHonest.Short.Phase
open Classical Finset

variable {Z I S : Type} [Fintype Z] {τ : Notes Z} {z : Z} {k : ℕ} {γ : ℝ}

/-- What a pair of unit weight takes from the potential, when `r = 1 / 4k`. -/
def fine (k : ℕ) (τ : Notes Z) (u v : View Z I S) : ℝ := 4 * k * ind (τ.Interfere u.2.dom v.2.dom) - 1

/-- The view contains a point of `K`. -/
def Meets (K : Finset Z) (u : View Z I S) : Prop := ∃ z ∈ K, z ∈ u.2.dom

/-- The views have a point in common that was free at the start of the phase. -/
def Share (ph : Phase Z I S) (u v : View Z I S) : Prop := Meets (v.2.dom.filter ph.start.Free) u

theorem fine_record_le (τ : Notes Z) (c : Bool) (u v : View Z I S) : fine k (τ.record z c) u v ≤ fine k τ u v := by
  unfold fine
  gcongr
  exact fun ⟨z', hu, hv⟩ => ⟨z', ⟨Notes.table_of_record hu.1, hu.2⟩, Notes.table_of_record hv.1, hv.2⟩

theorem fine_defer_le {K : Finset Z} (mem : z ∈ K) (u v : View Z I S) :
    fine k (τ.defer z K) u v ≤ fine k τ u v + 4 * k * (ind (Meets K u) * ind (Meets K v)) := by
  have : (τ.defer z K).Interfere u.2.dom v.2.dom → τ.Interfere u.2.dom v.2.dom ∨ Meets K u ∧ Meets K v := by
    rintro ⟨z', ⟨new, hu⟩, -, hv⟩
    by_cases e : z' = z
    · rw [e, Notes.reach_defer_self mem] at hu hv
      exact .inr ⟨hu, hv⟩
    · rw [Notes.reach_defer_of_ne e] at hu hv
      exact .inl ⟨z', ⟨new, hu⟩, new, hv⟩
  unfold fine
  grw [ind_mono this, ind_or_le, ind_and]
  linarith

variable [Fintype I] [Fintype S] {ph : Phase Z I S}

theorem mass_meets_le (A : Side Z I S) {σ : Table Z Bool} {K : Finset Z} {c : ℝ} (few : #K ≤ k) (nonneg : 0 ≤ c)
    (light : ∀ z ∈ K, A.massAt σ z ≤ c) : A.mass σ (Meets K) ≤ k * c :=
  calc A.mass σ (Meets K) ≤ ∑ z ∈ K, A.massAt σ z := A.mass_exists_le σ K fun z u => z ∈ u.2.dom
    _ ≤ k * c := by grw [sum_le_card_nsmul _ _ _ light, nsmul_eq_mul, few]

namespace Ready
variable (h : ph.Ready k γ)
include h

theorem potential_eq (τ : Notes Z) : potential ph.params ph.sender (ph.remaining τ) τ = -ph.pairs τ (fine k τ) := by
  simp only [potential, pairs, Side.integral, dotProduct, mul_sum, ← sum_neg_distrib, h.suit.r_eq, one_div, inv_inv]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  unfold fine ind
  split_ifs <;> ring

theorem fine_release (release : ph.Releasable τ z) :
    ((unif Bool).ex fun c => ph.pairs ((τ.ban z).record z c) (fine k ((τ.ban z).record z c))) ≤ ph.pairs τ (fine k τ) := by
  refine le_trans (Law.ex_mono _ fun c => ph.pairs_mono (ψ' := fine k τ) (fine_record_le (τ.ban z) c)) ?_
  rw [ph.ex_pairs_release release.1, pairs_comm, pairs_comm]
  refine Side.integral_mono _ _ fun v _ => ?_
  by_cases hv : τ.Covers v.2.dom z
  · have likely := release.2.2
    rw [h.suit.r_eq, div_mul_eq_mul_div, div_lt_iff₀ (by linarith [h.one_le])] at likely
    have saved : (ph.sender.integral τ.table fun u => 4 * k * ind (τ.Covers u.2.dom z) - 1) ≤
        ph.sender.integral τ.table (fine k τ · v) := by
      unfold fine
      gcongr
      exact fun hu => ⟨z, hu, hv⟩
    rw [Side.integral_sub, Side.integral_const_mul, Side.integral_ind, Side.integral_const] at saved
    rw [Side.integral_const_mul, ind_neg (not_not.2 hv)]
    linarith
  · simp only [ind_pos hv, one_mul, le_rfl]

theorem fine_query (new : τ.table z = none) (safe : ph.Safe τ z) :
    ((unif Bool).ex fun c => ph.pairs (τ.record z c) (fine k (τ.record z c))) ≤
      ph.pairs τ (fine k τ) + 4 * k * ph.params.p * ph.scale * ph.sender.massAt τ.table z := by
  refine (Law.ex_mono _ fun c => ph.pairs_mono (fine_record_le τ c)).trans
    (h.ex_pairs_query new safe (by positivity) fun u v _ => ?_)
  have := h.one_le
  rw [abs_le, fine, ind]
  split_ifs <;> constructor <;> linarith

theorem fine_defer (free : ph.start.Free z) (steady : ¬ph.Drifted τ) (risky : ¬ph.Safe τ z) :
    ((ph.sampleGroup τ z).ex fun K => ph.pairs (τ.defer z K) (fine k (τ.defer z K))) ≤ ph.pairs τ (fine k τ) +
      8 * k ^ 2 * ph.params.β / ph.params.p * ph.pairs τ fun u v => ind (ph.Share u v) * ind (z ∈ v.2.dom) := by
  have := h.β_pos
  have := h.p_pos
  have := h.scale_pos free steady risky
  refine (h.ex_sampleGroup_le free steady risky (ph.pairs τ (fine k τ))
    (fun v => 8 * k ^ 2 * ph.params.β * ph.scale * ph.sender.mass τ.table (ph.Share · v))
    (fun v => by positivity) fun v few hz => ?_).trans_eq ?_
  · have new := ph.pairs_mono (τ := τ) (fine_defer_le (τ := τ) (k := k) (mem_filter.2 ⟨hz, free⟩))
    have rare := mass_meets_le (ph.remaining τ) ((card_filter_le _ ph.start.Free).trans few) (by positivity)
      fun z' mem => h.massAt_le (mem_filter.1 mem).2 steady
    grw [pairs_add, pairs_const_mul, pairs_mul, Side.integral_ind, Side.integral_ind, rare] at new
    refine le_trans new ?_
    simp only [Share]
    linarith
  · rw [ph.pairs_comm fun u v => ind (ph.Share u v) * ind (z ∈ v.2.dom)]
    simp only [mul_assoc _ (ph.sender.mass _ _), Side.integral_const_mul, Side.integral_mul_const, Side.integral_ind]
    congr 1
    field_simp

/-- At the start no free point is likely for the receiver, so few pairs share one. -/
theorem share_rare : (ph.pairs ph.initial fun u v => ind (ph.Share u v)) ≤ k * ph.params.q * ph.startWeight := by
  refine (Side.integral_mono _ _ (ψ := fun _ => k * (ph.params.q * ph.scale)) fun u hu => ?_).trans_eq ?_
  · rw [Side.integral_ind, remaining_initial]
    refine (Side.mass_mono _ _ ?_).trans (mass_meets_le _ ((card_filter_le _ ph.start.Free).trans (h.sender_few u hu))
      (by positivity [h.suit.q_pos]) fun z mem => h.massAt_start (mem_filter.1 mem).2)
    exact fun v ⟨z, mem, hz⟩ => ⟨z, mem_filter.2 ⟨hz, (mem_filter.1 mem).2⟩, (mem_filter.1 mem).1⟩
  · rw [Side.integral_const, startWeight, initial]; ring

/-- Before any failed phase is written off, the potential falls by at most a fraction `γ / 5` of the weight. -/
theorem ex_potential_ge : potential ph.params ph.sender ph.receiver ph.start - γ / 5 * ph.startWeight ≤
    ph.lazily.ex fun τ => potential ph.params ph.sender (ph.remaining τ) τ := by
  have := h.β_pos
  have := h.p_pos
  let loss (τ : Notes Z) (z : Z) := 4 * k * ph.params.p * ph.scale * ph.sender.massAt τ.table z +
    8 * k ^ 2 * ph.params.β / ph.params.p * ph.pairs τ fun u v => ind (ph.Share u v) * ind (z ∈ v.2.dom)
  have key := ph.ex_run_le (fun _ => unif Bool) (fun τ => ph.pairs τ (fine k τ)) loss (fun τ z => h.fine_release)
    (fun τ z _ _ heavy safe => (h.fine_query heavy.1.1 safe).trans <| add_le_add le_rfl <|
      le_add_of_nonneg_right (mul_nonneg (by positivity) (ph.pairs_nonneg fun _ _ => by positivity)))
    fun τ z free steady _ risky => (h.fine_defer free steady risky).trans <| add_le_add le_rfl <|
      le_add_of_nonneg_left (by positivity)
  have small : ph.overHeavy (fun _ => unif Bool) loss ≤ γ / 5 * ph.startWeight := by
    simp only [loss, overHeavy_add, overHeavy_const_mul]
    grw [h.sum_sender, h.sum_receiver, h.share_rare, h.suit.q_le]
    calc _ = (4 * (k ^ 2 * ph.params.p) + 16 * (k ^ 4 * ph.params.β)) * ph.startWeight := by rw [startWeight]; field
      _ ≤ _ := by gcongr; linarith [h.p_small (n := 2) (by omega), h.β_small le_rfl]
  have start : potential ph.params ph.sender ph.receiver ph.start = -ph.pairs ph.initial (fine k ph.initial) := by
    rw [← h.potential_eq, remaining_initial]; rfl
  simp only [h.potential_eq, Law.ex_neg, start, lazily]
  linarith

end Ready
end SemiHonest.Short.Phase
