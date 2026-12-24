import SemiHonest.Short.Phase.Counts

/-!
# Eve learns little about the receiver

Each answer moves the weight of a feature of the receiver by at most `p`. There may be very many of these moves, but they are
the steps of a martingale, and their sizes sum to `O(k)`. So the squares of all the drifts sum to `O(k² p)`, whatever the number
of queries, and Eve rarely gives up. This second moment takes the place of the paper's exponential bound (Lemmas 9.11(a)
and 9.16).
-/

noncomputable section
namespace SemiHonest.Short.Phase
open Classical Finset

/-- A random sign moves the sender's weight `a` by `x`, and a drift `d` by `g`. -/
theorem sq_step_le {a x X d D g G P : ℝ} (down : 0 ≤ a - x) (up : 0 ≤ a + x) (hx : |x| ≤ X) (hg : |g| ≤ G) (hG : G ≤ P)
    (hd : d⁺ ≤ D) : ((a + x) * (d + g)⁺ ^ 2 + (a - x) * (d - g)⁺ ^ 2) / 2 ≤ a * d⁺ ^ 2 + (a * P + 2 * D * X) * G := by
  have shift (g : ℝ) : (d + g)⁺ ^ 2 ≤ (d⁺ + g) ^ 2 := by
    rw [← sq_abs (d⁺ + g)]
    gcongr
    exact sup_le (by linarith [le_posPart d, le_abs_self (d⁺ + g)]) (abs_nonneg _)
  have : 0 ≤ a := by linarith
  have : 0 ≤ G := (abs_nonneg g).trans hg
  have : 0 ≤ X := (abs_nonneg x).trans hx
  grw [sub_eq_add_neg d, shift g, shift (-g)]
  calc _ = a * d⁺ ^ 2 + a * |g| ^ 2 + 2 * d⁺ * (x * g) := by rw [sq_abs]; ring
    _ ≤ a * d⁺ ^ 2 + (a * G + 2 * d⁺ * X) * G := by grw [le_abs_self (x * g), abs_mul, hx, hg]; linarith
    _ ≤ _ := by gcongr

variable {Z I S : Type} [Fintype Z] [Fintype I] {τ : Notes Z} {z : Z} {k : ℕ} {γ : ℝ}

/-- A view has one input, and one more feature for each of its queries. -/
theorem sum_feature (v : View Z I S) : ∑ j, ind (Feature j v) = 1 + #v.2.dom := by
  simp only [Fintype.sum_sum_type, Feature]
  simp [ind_eq]

variable [Fintype S] (ph : Phase Z I S)

/-- The sum of the squares of the upward drifts, weighted by the sender's total. -/
def energy (τ : Notes Z) : ℝ := ph.sender.total τ.table * ∑ j, (ph.drift τ j)⁺ ^ 2

theorem energy_release (new : τ.table z = none) : ((unif Bool).ex fun c => ph.energy ((τ.ban z).record z c)) ≤ ph.energy τ := by
  rw [energy, ← ph.sender.ex_total_set new, ← Law.ex_mul_const]
  refine Law.ex_mono _ fun c => mul_le_mul_of_nonneg_left ?_ (Side.total_nonneg ..)
  gcongr with j
  refine posPart_mono (sub_le_sub_right ?_ _)
  simpa only [Side.integral_ind] using ph.integral_release_le new c fun v => ind_nonneg (Feature j v)

namespace Ready
variable {ph} (h : ph.Ready k γ)
include h

theorem energy_query (new : τ.table z = none) (steady : ¬ph.Drifted τ) (safe : ph.Safe τ z) :
    ((unif Bool).ex fun c => ph.energy (τ.record z c)) ≤ ph.energy τ + 2 * k * ph.params.p * ph.scale *
      (ph.sender.total τ.table * (ph.remaining τ).massAt τ.table z +
        2 * ph.params.β * ph.scale * ph.sender.massAt τ.table z) := by
  have := h.β_pos
  have := h.p_pos
  let x := ph.sender.integral τ.table fun u => signAt z u * 1
  let g (j) := (ph.remaining τ).integral τ.table fun v => signAt z v * ind (Feature j v)
  let G (j) := (ph.remaining τ).integral τ.table fun v => ind (z ∈ v.2.dom) * ind (Feature j v)
  have total (c) : ph.sender.total (τ.record z c).table = ph.sender.total τ.table + bitSign c * x := by
    have := ph.sender.integral_set new c fun _ => 1
    rwa [Side.integral_const, Side.integral_const, mul_one, mul_one] at this
  have moved (c j) : ph.drift (τ.record z c) j = ph.drift τ j + bitSign c * g j := by
    have := (ph.remaining τ).integral_set new c fun v => ind (Feature j v)
    rw [Side.integral_ind, Side.integral_ind] at this
    exact (congrArg (· - _) this).trans (add_sub_right_comm ..)
  have nonneg (c) : 0 ≤ ph.sender.total τ.table + bitSign c * x := total c ▸ Side.total_nonneg ..
  have sizes : ∑ j, G j ≤ (ph.remaining τ).massAt τ.table z * (2 * k) := by
    rw [← Side.integral_sum, Side.massAt, ← Side.integral_ind, ← Side.integral_mul_const]
    simp only [← mul_sum, sum_feature, two_mul]
    gcongr with v hv
    exacts [h.one_le, h.remaining_few τ v hv]
  let rate := ph.sender.total τ.table * (ph.params.p * ph.scale) + 2 * (ph.params.β * ph.scale) * ph.sender.massAt τ.table z
  calc ((unif Bool).ex fun c => ph.energy (τ.record z c))
      ≤ ∑ j, (ph.sender.total τ.table * (ph.drift τ j)⁺ ^ 2 + rate * G j) := by
        simp only [energy, mul_sum, Law.ex_sum]
        refine sum_le_sum fun j _ => ?_
        have down := nonneg true
        have up := nonneg false
        simp only [total, moved, ex_unif_bool, bitSign_true, bitSign_false, neg_mul, one_mul, ← sub_eq_add_neg] at down up ⊢
        refine sq_step_le down up ((ph.sender.abs_step_le _ z fun _ _ => abs_one.le).trans_eq (mul_one _))
          (Side.abs_integral_le _ _ fun v _ => ?_) (le_trans ?_ safe)
          (sup_le (not_lt.1 fun lt => steady ⟨j, lt⟩) (by positivity))
        · rw [abs_mul, abs_signAt, abs_of_nonneg (ind_nonneg _)]
        · rw [Side.massAt, ← Side.integral_ind]
          exact Side.integral_mono _ _ fun v _ => mul_le_of_le_one_right (ind_nonneg _) (ind_le_one _)
    _ = ph.energy τ + rate * ∑ j, G j := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, energy]
    _ ≤ ph.energy τ + rate * ((ph.remaining τ).massAt τ.table z * (2 * k)) := by gcongr
    _ ≤ _ := by
        unfold Safe at safe
        linear_combination 4 * k * ph.params.β * ph.scale * ph.sender.massAt τ.table z * safe

theorem ex_energy_le : ph.lazily.ex ph.energy ≤ 4 * k ^ 2 * ph.params.p * ph.scale * ph.startWeight := by
  have := h.β_pos
  have := h.p_pos
  refine (ph.ex_run_le _ _ _ (fun τ z release => ph.energy_release release.1)
    (fun τ z _ steady heavy safe => h.energy_query heavy.1.1 steady safe) fun τ z _ _ _ _ => ?_).trans ?_
  · exact Law.ex_le_const _ fun K => le_add_of_nonneg_right (a := ph.energy τ) (by positivity)
  have start : ph.energy ph.initial = 0 := by
    simp [energy, drift, show ph.initial.table = ph.start.table from rfl]
  have receiver := h.sum_receiver fun _ _ => True
  simp only [ind_true, pairs_one, remaining_initial] at receiver
  simp only [pairs, one_mul, Side.integral_ind, Side.integral_const] at receiver
  change (ph.overHeavy _ fun τ z => ph.sender.total τ.table * (ph.remaining τ).massAt τ.table z) ≤
    k * ph.startWeight + _ at receiver
  have small : k * ph.params.p + 2 * ph.params.β ≤ 1 := by
    linarith [h.p_small (n := 1) (by omega), h.β_small (n := 0) (by omega), h.suit.γ_le]
  grw [start, zero_add, overHeavy_const_mul, overHeavy_add, overHeavy_const_mul, receiver, h.sum_sender]
  calc _ = 2 * k ^ 2 * ph.params.p * ph.scale * ph.startWeight * (1 + (k * ph.params.p + 2 * ph.params.β)) := by
        rw [startWeight]; ring
    _ ≤ _ := by grw [small]; linarith

/-- By Markov's inequality, Eve rarely gives up. -/
theorem drifted_rare :
    ph.scale * (ph.lazily.ex fun τ => ph.sender.total τ.table * ind (ph.Drifted τ)) ≤ γ / 25 * ph.startWeight := by
  obtain zero | pos := ph.scale_nonneg.eq_or_lt
  · simp [startWeight, ← zero]
  have := h.β_pos
  have markov : (ph.params.β * ph.scale) ^ 2 * (ph.lazily.ex fun τ => ph.sender.total τ.table * ind (ph.Drifted τ)) ≤
      ph.lazily.ex ph.energy := by
    rw [← Law.ex_const_mul]
    gcongr with τ
    rw [mul_left_comm, energy]
    gcongr
    by_cases drifted : ph.Drifted τ
    · rw [ind_pos drifted, mul_one]
      obtain ⟨j, lt⟩ := drifted
      grw [lt.le.trans (le_posPart _)]
      exact single_le_sum (f := fun j => (ph.drift τ j)⁺ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)
    · rw [ind_neg drifted, mul_zero]
      positivity
  refine le_of_mul_le_mul_left ?_ (show 0 < ph.params.β ^ 2 * ph.scale by positivity)
  linear_combination markov + h.ex_energy_le + ph.scale * ph.startWeight / 25 * h.suit.p_small

/-- Since she gives up in time, the receiver's total weight never doubles. -/
theorem remaining_total_le : ∀ τ ∈ ph.lazily.support, (ph.remaining τ).total τ.table ≤ 2 * ph.scale := by
  refine ph.invariant (fun τ => (ph.remaining τ).total τ.table ≤ 2 * ph.scale) ?_
    (fun τ z c applies le => le_trans ?_ le) (fun τ z c ⟨steady, heavy, safe⟩ _ => ?_) fun _ _ _ _ _ le => le
  · rw [remaining_initial]
    exact le_mul_of_one_le_left ph.scale_nonneg (by norm_num)
  · simpa only [Side.integral_const, mul_one] using ph.integral_release_le applies.2.1 c fun _ => zero_le_one
  · have before : ∑ y, ph.drift τ (.inl y) ≤ ∑ _y : I, ph.params.β * ph.scale :=
      sum_le_sum fun y _ => not_lt.1 fun lt => steady ⟨_, lt⟩
    rw [show ∑ y, ph.drift τ (.inl y) = (ph.remaining τ).total τ.table - ph.scale from
      (sum_sub_distrib ..).trans (congrArg₂ _ (Side.sum_mass_input ..) (Side.sum_mass_input ..)), sum_const, card_univ,
      nsmul_eq_mul] at before
    have step := abs_le.1 (((ph.remaining τ).abs_step_le τ.table z fun _ _ => abs_one.le).trans ((mul_one _).trans_le safe))
    have moved := (ph.remaining τ).integral_set heavy.1.1 c fun _ => 1
    rw [Side.integral_const, Side.integral_const] at moved
    have small : Fintype.card I * ph.params.β + ph.params.p ≤ 1 := by
      linarith [h.p_small (n := 0) (by omega), h.suit.γ_le, h.suit.inputs_small]
    have := mul_le_mul_of_nonneg_right small ph.scale_nonneg
    change (ph.remaining τ).total (τ.table.set z c) ≤ _
    obtain sign | sign := bitSign_eq_or c <;> rw [sign] at moved <;> linarith [step.1, step.2]

end Ready
end SemiHonest.Short.Phase
