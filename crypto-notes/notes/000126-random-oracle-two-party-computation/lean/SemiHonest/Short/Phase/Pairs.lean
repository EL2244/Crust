import SemiHonest.Short.Phase.Answers
import SemiHonest.Short.Phase.Steps

/-!
# What each rule does to the pairs of candidates

A release only discards candidates of the receiver, because those that are left have not queried the point. Under a query, the
weight of a pair is a martingale unless both views contain the point, and such pairs are few because the point is safe. A
deferral changes no weight, and its sample is at most `1 / p` times as likely as a random candidate to be any given view.
-/

noncomputable section
namespace SemiHonest.Short.Phase
open Classical Finset

variable {Z I S : Type} [Fintype Z] [Fintype I] [Fintype S] (ph : Phase Z I S) {τ : Notes Z} {z : Z} {k : ℕ} {γ : ℝ}

omit [Fintype I] [Fintype S] in
@[simp] theorem remaining_initial : ph.remaining ph.initial = ph.receiver := by simp [remaining, initial, Side.without]

theorem scale_nonneg : 0 ≤ ph.scale := Side.total_nonneg ..

/-- The weight of all pairs of candidates at the start of the phase. -/
def startWeight : ℝ := ph.sender.total ph.start.table * ph.scale

theorem startWeight_nonneg : 0 ≤ ph.startWeight := mul_nonneg (Side.total_nonneg ..) ph.scale_nonneg

positivity_lemma scale_nonneg startWeight_nonneg

/-- The sum of `ψ` over the pairs of candidates, each with its weight. -/
def pairs (τ : Notes Z) (ψ : View Z I S → View Z I S → ℝ) : ℝ :=
  ph.sender.integral τ.table fun u => (ph.remaining τ).integral τ.table (ψ u)

theorem pairs_add (ψ ψ' : View Z I S → View Z I S → ℝ) :
    (ph.pairs τ fun u v => ψ u v + ψ' u v) = ph.pairs τ ψ + ph.pairs τ ψ' := by simp only [pairs, Side.integral_add]

theorem pairs_sub (ψ ψ' : View Z I S → View Z I S → ℝ) :
    (ph.pairs τ fun u v => ψ u v - ψ' u v) = ph.pairs τ ψ - ph.pairs τ ψ' := by simp only [pairs, Side.integral_sub]

theorem pairs_const_mul (c : ℝ) (ψ : View Z I S → View Z I S → ℝ) :
    (ph.pairs τ fun u v => c * ψ u v) = c * ph.pairs τ ψ := by simp only [pairs, Side.integral_const_mul]

theorem pairs_mul (f g : View Z I S → ℝ) :
    (ph.pairs τ fun u v => f u * g v) = ph.sender.integral τ.table f * (ph.remaining τ).integral τ.table g := by
  simp only [pairs, Side.integral_const_mul, Side.integral_mul_const]

theorem pairs_one : (ph.pairs τ fun _ _ => 1) = ph.sender.total τ.table * (ph.remaining τ).total τ.table := by
  simp only [pairs, Side.integral_const, mul_one]

theorem pairs_comm (ψ : View Z I S → View Z I S → ℝ) :
    ph.pairs τ ψ = (ph.remaining τ).integral τ.table fun v => ph.sender.integral τ.table (ψ · v) := by
  simp only [pairs, Side.integral, dotProduct, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun v _ => sum_congr rfl fun u _ => mul_left_comm ..

theorem pairs_nonneg {ψ : View Z I S → View Z I S → ℝ} (h : ∀ u v, 0 ≤ ψ u v) : 0 ≤ ph.pairs τ ψ :=
  Side.integral_nonneg _ _ fun u => Side.integral_nonneg _ _ (h u)

@[gcongr] theorem pairs_mono {ψ ψ' : View Z I S → View Z I S → ℝ} (h : ∀ u v, ψ u v ≤ ψ' u v) : ph.pairs τ ψ ≤ ph.pairs τ ψ' :=
  Side.integral_mono _ _ fun u _ => Side.integral_mono _ _ fun v _ => h u v

/-! ## A release -/

theorem integral_release (new : τ.table z = none) (c : Bool) (φ : View Z I S → ℝ) :
    (ph.remaining ((τ.ban z).record z c)).integral ((τ.ban z).record z c).table φ =
      (ph.remaining τ).integral τ.table fun v => ind (¬τ.Covers v.2.dom z) * φ v := by
  rw [← (ph.remaining τ).integral_set_of_unasked new c (φ := fun v => ind (¬τ.Covers v.2.dom z) * φ v) fun v hv => by
    rw [ind_neg (not_not.2 ⟨new, z, mem_insert_self .., hv⟩), zero_mul]]
  refine sum_congr rfl fun v _ => ?_
  have : (∃ z' ∈ τ.banned ∪ τ.reach z, z' ∈ v.2.dom) ↔ (∃ z' ∈ τ.banned, z' ∈ v.2.dom) ∨ τ.Covers v.2.dom z := by
    simp only [Notes.Covers, new, true_and, mem_union, or_and_right, exists_or]
  simp only [Side.weight, remaining, Side.without, Notes.record, Notes.ban, this]
  by_cases h : τ.Covers v.2.dom z <;> simp [h]

theorem integral_release_le (new : τ.table z = none) (c : Bool) {φ : View Z I S → ℝ} (h : ∀ v, 0 ≤ φ v) :
    (ph.remaining ((τ.ban z).record z c)).integral ((τ.ban z).record z c).table φ ≤ (ph.remaining τ).integral τ.table φ :=
  (ph.integral_release new c φ).trans_le (Side.integral_mono _ _ fun v _ => mul_le_of_le_one_left (h v) (ind_le_one _))

theorem ex_pairs_release (new : τ.table z = none) (ψ : View Z I S → View Z I S → ℝ) :
    ((unif Bool).ex fun c => ph.pairs ((τ.ban z).record z c) ψ) = ph.pairs τ fun u v => ind (¬τ.Covers v.2.dom z) * ψ u v := by
  simp only [pairs, ph.integral_release new]
  exact ph.sender.ex_integral_set new _

theorem ex_pairs_release_le (new : τ.table z = none) {ψ : View Z I S → View Z I S → ℝ} (h : ∀ u v, 0 ≤ ψ u v) :
    ((unif Bool).ex fun c => ph.pairs ((τ.ban z).record z c) ψ) ≤ ph.pairs τ ψ :=
  (ph.ex_pairs_release new ψ).trans_le (ph.pairs_mono fun u v => mul_le_of_le_one_left (h u v) (ind_le_one _))

namespace Ready
variable {ph} (h : ph.Ready k γ)
include h

theorem one_le : (1 : ℝ) ≤ k := by exact_mod_cast h.suit.one_le

theorem p_pos : 0 < ph.params.p := h.suit.q_pos.trans_le h.suit.q_le

theorem β_pos : 0 < ph.params.β := h.p_pos.trans_le h.suit.p_le

theorem β_small {n : ℕ} (le : n ≤ 4) : k ^ n * ph.params.β ≤ γ / 100 := by
  have := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one_le le) h.β_pos.le
  linarith [h.suit.β_small]

theorem p_small {n : ℕ} (le : n ≤ 4) : k ^ n * ph.params.p ≤ γ / 100 := by grw [h.suit.p_le, h.β_small le]

theorem γ_pos : 0 < γ := by linarith [h.β_pos, h.β_small (n := 0) (by omega)]

theorem remaining_few (τ : Notes Z) : (ph.remaining τ).QueriesAtMost k := fun v hv =>
  h.receiver_few v fun zero => hv (by simp [remaining, Side.without, zero])

/-! ## A query -/

theorem ex_pairs_query (new : τ.table z = none) (safe : ph.Safe τ z) {ψ : View Z I S → View Z I S → ℝ} {M : ℝ} (nonneg : 0 ≤ M)
    (bound : ∀ u v, #v.2.dom ≤ k → |ψ u v| ≤ M) :
    ((unif Bool).ex fun c => ph.pairs (τ.record z c) ψ) ≤
      ph.pairs τ ψ + M * ph.params.p * ph.scale * ph.sender.massAt τ.table z := by
  have both := (le_abs_self _).trans <| ph.sender.abs_step_le τ.table z fun u _ =>
    ((ph.remaining τ).abs_step_le τ.table z fun v hv => bound u v (h.remaining_few τ v hv)).trans
      (mul_le_mul_of_nonneg_right safe nonneg)
  change ((unif Bool).ex fun c =>
    ph.sender.integral (τ.table.set z c) fun u => (ph.remaining τ).integral (τ.table.set z c) (ψ u)) ≤ _
  simp only [(ph.remaining τ).integral_set new, Side.integral_add, Side.integral_const_mul]
  simp only [ph.sender.integral_set new, ex_unif_bool, pairs, bitSign_true, bitSign_false]
  linarith

/-! ## A deferral -/

theorem massAt_start (free : ph.start.Free z) : ph.receiver.massAt ph.start.table z ≤ ph.params.q * ph.scale := by
  have := h.light z
  simp only [free.covers_iff_mem, ite_eq_left free.2] at this
  exact this

/-- Until Eve gives up, no point that was free at the start becomes likely for the receiver. -/
theorem massAt_le (free : ph.start.Free z) (steady : ¬ph.Drifted τ) :
    (ph.remaining τ).massAt τ.table z ≤ 2 * ph.params.β * ph.scale := by
  have drift : (ph.remaining τ).massAt τ.table z - ph.receiver.massAt ph.start.table z ≤ ph.params.β * ph.scale :=
    not_lt.1 fun lt => steady ⟨.inr z, lt⟩
  grw [h.massAt_start free, h.suit.q_le, h.suit.p_le] at drift
  linarith

theorem scale_pos (free : ph.start.Free z) (steady : ¬ph.Drifted τ) (risky : ¬ph.Safe τ z) : 0 < ph.scale :=
  ph.scale_nonneg.lt_of_ne fun zero => risky (by simpa [Safe, ← zero] using h.massAt_le free steady)

/-- The sample of a deferral is not much more likely than a random candidate to be any given view; this is (9.6). -/
theorem ex_sampleGroup_le (free : ph.start.Free z) (steady : ¬ph.Drifted τ) (risky : ¬ph.Safe τ z)
    {φ : Finset Z → ℝ} (c : ℝ) (ψ : View Z I S → ℝ) (nonneg : ∀ v, 0 ≤ ψ v)
    (bound : ∀ v : View Z I S, #v.2.dom ≤ k → z ∈ v.2.dom → φ (v.2.dom.filter ph.start.Free) ≤ c + ψ v) :
    (ph.sampleGroup τ z).ex φ ≤
      c + ((ph.remaining τ).integral τ.table fun v => ψ v * ind (z ∈ v.2.dom)) / (ph.params.p * ph.scale) := by
  have pos := mul_pos h.p_pos (h.scale_pos free steady risky)
  have heavy : ph.params.p * ph.scale < (ph.remaining τ).mass τ.table (z ∈ ·.2.dom) := not_le.1 risky
  rw [← sub_le_iff_le_add', ← (ph.sampleGroup τ z).ex_const c, ← Law.ex_sub, sampleGroup, Law.ex_map,
    Side.ex_sampleQueries _ _ (pos.trans heavy)]
  refine div_le_div₀ (Side.integral_nonneg _ _ fun v => by positivity [nonneg v]) (Side.integral_mono _ _ fun v hv => ?_)
    pos heavy.le
  by_cases hz : z ∈ v.2.dom
  · rw [ind_pos hz]; linarith [bound v (h.remaining_few τ v hv) hz]
  · simp [hz]

end Ready
end SemiHonest.Short.Phase
