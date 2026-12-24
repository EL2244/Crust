import SemiHonest.Short.Phase.Pairs

/-!
# Every view runs out of free points

A step at a heavy point `z` takes a free point away from every view that contains `z`, and a view has only `k` points to lose. So
however many steps there are, the weights at the heavy points sum to `O(k)`. This bounds the number of steps, and every loss
that is proportional to those weights (Lemma 9.11(b)).
-/

noncomputable section
namespace SemiHonest.Short.Phase
open Classical Finset

variable {Z I S : Type} {τ τ' : Notes Z} {z : Z} {k : ℕ} {γ : ℝ}

/-- The number of free points in `d`. -/
def freeIn (τ : Notes Z) (d : Finset Z) : ℝ := #(d.filter τ.Free)

theorem freeIn_nonneg (τ : Notes Z) (d : Finset Z) : 0 ≤ freeIn τ d := Nat.cast_nonneg _

positivity_lemma freeIn_nonneg

theorem freeIn_le (τ : Notes Z) {d : Finset Z} (few : #d ≤ k) : freeIn τ d ≤ k :=
  Nat.cast_le.2 ((card_filter_le _ _).trans few)

theorem freeIn_of_spend (free : τ.Free z) (h : ∀ {z'}, τ'.Free z' ↔ τ.Free z' ∧ z' ≠ z) (d : Finset Z) :
    freeIn τ' d = freeIn τ d - ind (z ∈ d) := by
  have : d.filter τ'.Free = (d.filter τ.Free).erase z := by ext; simp only [mem_filter, mem_erase, h]; tauto
  rw [freeIn, freeIn, this]
  by_cases hz : z ∈ d
  · rw [ind_pos hz, cast_card_erase_of_mem (mem_filter.2 ⟨hz, free⟩)]
  · simp [hz]

theorem freeIn_record (free : τ.Free z) (c : Bool) (d : Finset Z) : freeIn (τ.record z c) d = freeIn τ d - ind (z ∈ d) :=
  freeIn_of_spend free Notes.free_record d

theorem freeIn_defer (free : τ.Free z) (K d : Finset Z) : freeIn (τ.defer z K) d = freeIn τ d - ind (z ∈ d) :=
  freeIn_of_spend free Notes.free_defer d

theorem freeIn_release (deferred : τ.group z ≠ none) (c : Bool) (d : Finset Z) :
    freeIn ((τ.ban z).record z c) d = freeIn τ d := by
  have : ((τ.ban z).record z c).Free = τ.Free := funext fun z' =>
    propext (Notes.free_record.trans ⟨fun h => h.1, fun h => ⟨h, fun e => deferred (e ▸ h.2)⟩⟩)
  simp only [freeIn, this]

variable [Fintype Z]

theorem spent_eq (τ : Notes Z) : (τ.spent : ℝ) = Fintype.card Z - freeIn τ univ := by
  rw [← card_univ, ← card_filter_add_card_filter_not (s := univ) τ.Free, freeIn, Notes.spent]
  push_cast; ring

variable [Fintype I] [Fintype S] {ph : Phase Z I S}

namespace Ready
variable (h : ph.Ready k γ)
include h

/-- The sender's weights at the heavy points sum to at most `k` times her total. -/
theorem sum_sender :
    (ph.overHeavy (fun _ => unif Bool) fun τ z => ph.sender.massAt τ.table z) ≤ k * ph.sender.total ph.start.table := by
  have key := ph.ex_run_le (fun _ => unif Bool) (fun τ => ph.sender.integral τ.table fun u => freeIn τ u.2.dom)
    (fun τ z => -ph.sender.massAt τ.table z) (fun τ z release => ?_) (fun τ z _ _ heavy _ => ?_) fun τ z _ _ heavy _ => ?_
  · have start := ph.sender.integral_mono ph.initial.table fun u hu => freeIn_le ph.initial (h.sender_few u hu)
    have finish := (ph.run fun _ => unif Bool).ex_nonneg _ fun τ =>
      ph.sender.integral_nonneg τ.table fun u => freeIn_nonneg τ u.2.dom
    rw [overHeavy_neg] at key
    rw [Side.integral_const, show ph.sender.total ph.initial.table = ph.sender.total ph.start.table from rfl] at start
    linarith
  · simp only [freeIn_release release.2.1]
    exact (ph.sender.ex_integral_set release.1 _).le
  · simp only [freeIn_record heavy.1]
    refine (ph.sender.ex_integral_set heavy.1.1 _).trans_le ?_
    rw [Side.integral_sub, Side.integral_ind, Side.massAt, sub_eq_add_neg]
  · simp only [freeIn_defer heavy.1]
    refine Law.ex_le_const _ fun K => ?_
    rw [Side.integral_sub, Side.integral_ind, sub_eq_add_neg]
    exact le_rfl

/-- Among the pairs that have a property `E`, the weights of those in which the receiver has the heavy point sum to little more
than `k` times the initial weight of `E`. The excess comes from the at most `k` answers that the sender's view dictates. -/
theorem sum_receiver (E : View Z I S → View Z I S → Prop) :
    (ph.overHeavy (fun _ => unif Bool) fun τ z => ph.pairs τ fun u v => ind (E u v) * ind (z ∈ v.2.dom)) ≤
      k * (ph.pairs ph.initial fun u v => ind (E u v)) + k ^ 2 * ph.params.p * ph.startWeight := by
  have := h.p_pos
  have nonneg (τ : Notes Z) (u v : View Z I S) : 0 ≤ ind (E u v) * freeIn τ v.2.dom := by positivity
  have key := ph.ex_run_le (fun _ => unif Bool) (fun τ => ph.pairs τ fun u v => ind (E u v) * freeIn τ v.2.dom)
    (fun τ z => k * ph.params.p * ph.scale * ph.sender.massAt τ.table z + -ph.pairs τ fun u v => ind (E u v) * ind (z ∈ v.2.dom))
    (fun τ z release => ?_) (fun τ z _ _ heavy safe => ?_) fun τ z _ _ heavy _ => ?_
  · have start : (ph.pairs ph.initial fun u v => ind (E u v) * freeIn ph.initial v.2.dom) ≤
        ph.pairs ph.initial fun u v => k * ind (E u v) := by
      dsimp only [pairs]
      gcongr 2 with u _ v hv
      grw [freeIn_le _ (h.remaining_few _ v hv), mul_comm]
    have finish := (ph.run fun _ => unif Bool).ex_nonneg _ fun τ => ph.pairs_nonneg (τ := τ) (nonneg τ)
    grw [overHeavy_add, overHeavy_neg, overHeavy_const_mul, h.sum_sender, start, pairs_const_mul] at key
    rw [startWeight]
    linarith
  · simp only [freeIn_release release.2.1]
    exact ph.ex_pairs_release_le release.1 (nonneg τ)
  · have := h.ex_pairs_query heavy.1.1 safe (ψ := fun u v => ind (E u v) * freeIn (τ.record z true) v.2.dom)
      (Nat.cast_nonneg k) fun u v few => by grw [abs_of_nonneg (nonneg _ u v), ind_le_one, one_mul, freeIn_le _ few]
    simp only [freeIn_record heavy.1, mul_sub, pairs_sub] at this ⊢
    linarith
  · refine Law.ex_le_const _ fun K => ?_
    have : 0 ≤ k * ph.params.p * ph.scale * ph.sender.massAt τ.table z := by positivity
    simp only [freeIn_defer heavy.1, mul_sub, pairs_sub, show ph.pairs (τ.defer z K) = ph.pairs τ from rfl]
    linarith

/-- Each heavy point is worth a fraction `q` of the sender's weight, so about `k / q` of them are used up. -/
theorem ex_spent_le :
    (ph.lazily.ex fun τ => ph.sender.total τ.table * (ph.params.q * (τ.spent - ph.start.spent))) ≤
      k * ph.sender.total ph.start.table := by
  refine (ph.ex_run_le _ _ (fun τ z => ph.sender.massAt τ.table z) (fun τ z release => ?_) (fun τ z _ _ heavy _ => ?_)
    fun τ z _ _ heavy _ => ?_).trans ?_
  · simp only [spent_eq, freeIn_release release.2.1, Law.ex_mul_const]
    exact (congrArg (· * _) (ph.sender.ex_total_set release.1)).le
  · simp only [spent_eq, freeIn_record heavy.1, Law.ex_mul_const, ind_pos (mem_univ z)]
    rw [show ((unif Bool).ex fun c => ph.sender.total (τ.record z c).table) = _ from ph.sender.ex_total_set heavy.1.1]
    linarith [heavy.2]
  · refine Law.ex_le_const _ fun K => ?_
    simp only [spent_eq, freeIn_defer heavy.1, ind_pos (mem_univ z), show (τ.defer z K).table = τ.table from rfl]
    linarith [heavy.2]
  · rw [show ph.initial.spent = ph.start.spent from rfl, sub_self, mul_zero, mul_zero, zero_add]
    exact h.sum_sender

/-- A phase hardly raises the total weight of the pairs. -/
theorem total_le :
    (ph.lazily.ex fun τ => ph.sender.total τ.table * (ph.receiver.without τ.banned).total τ.table) ≤
      (1 + γ) * (ph.sender.total ph.start.table * ph.receiver.total ph.start.table) := by
  have := h.p_pos
  have key := ph.ex_run_le (fun _ => unif Bool) (fun τ => ph.pairs τ fun _ _ => 1)
    (fun τ z => ph.params.p * ph.scale * ph.sender.massAt τ.table z)
    (fun τ z release => ph.ex_pairs_release_le release.1 fun _ _ => zero_le_one)
    (fun τ z _ _ heavy safe => (h.ex_pairs_query heavy.1.1 safe zero_le_one fun _ _ _ => abs_one.le).trans_eq (by ring))
    fun τ z _ _ _ _ => Law.ex_le_const _ fun K => le_add_of_nonneg_right (a := ph.pairs τ fun _ _ => 1) (by positivity)
  simp only [pairs_one, overHeavy_const_mul, remaining_initial] at key
  grw [h.sum_sender] at key
  calc _ ≤ ph.startWeight + ph.params.p * ph.scale * (k * ph.sender.total ph.start.table) := key
    _ = (1 + k * ph.params.p) * ph.startWeight := by rw [startWeight]; ring
    _ ≤ (1 + γ) * ph.startWeight := by gcongr; linarith [h.p_small (n := 1) (by omega), h.γ_pos]

end Ready
end SemiHonest.Short.Phase
