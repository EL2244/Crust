import OTThreshold.Background.Rates
import OTThreshold.Criterion
import OTThreshold.Threshold

/-! # Amplifying a weak OT from its outputs (Theorem 14.1 (i))

With probability `β`, Bob has Alice output the bit that he received, and otherwise the one that he did not. A perfect OT
would become an erasure channel, which is well past the threshold. An estimate of the other party's new bit gives a guess of
a secret of the weak OT, and that says how much leakage and error the margin can absorb. -/

noncomputable section
namespace OTThreshold.FromOutputs
open Complexity Cryptography

variable {k : ℕ} {e : Str k → F2} {β p q ε : ℝ} {T : Type}

/-- Bob sends `d = c + e`, and Alice outputs `m d`. Bob outputs the bit that he received if `e = 0`, and otherwise a random
one. -/
abbrev erasure (e : Str k → F2) (S : Source Sent Received) : Source F2 F2 :=
  S.prod (.coins (Str k × F2))
    |>.talk (fun _ ((c, _), r, _) => c + e r)
    |>.map (fun ((m, _), d) => m d) fun (((_, bit), r, own), _) => if e r = 0 then bit else own

/-! ## From estimates to guesses -/

section
variable {K : Type} [Field K] [LinearOrder K]

/-- A bold estimate `t` of Bob's bit is a bet that `e = 0`. This is the paper's `2w - 1`. -/
def boldness (β t : K) : K := 2 * (max (2 * |t| - t ^ 2 - β) 0 / (1 - β)) - 1

/-- The estimate `t`, moved away from zero. -/
def stretch (t : K) : K := 2 * t - t * |t|

end

theorem abs_boldness_le (lt : β < 1) (t : ℝ) : |boldness β t| ≤ 1 := by
  have nonneg := div_nonneg (le_max_right (2 * |t| - t ^ 2 - β) 0) (sub_pos.2 lt).le
  have le_one : max (2 * |t| - t ^ 2 - β) 0 / (1 - β) ≤ 1 :=
    (div_le_one (sub_pos.2 lt)).2 (max_le (by linarith [sq_nonneg (|t| - 1), sq_abs t]) (sub_pos.2 lt).le)
  exact abs_le.2 ⟨by rw [boldness]; linarith, by rw [boldness]; linarith⟩

theorem gain_le_boldness (lt : β < 1) (y : F2) (t : ℝ) :
    2 * bitSign y * t - t ^ 2 ≤ (1 + β) / 2 + (1 - β) / 2 * boldness β t := by
  have signed : bitSign y * t ≤ |t| := (le_abs_self _).trans_eq (by rw [abs_mul, abs_bitSign, one_mul])
  rw [boldness]
  linarith [le_max_left (2 * |t| - t ^ 2 - β) 0, mul_div_cancel₀ (max (2 * |t| - t ^ 2 - β) 0) (sub_pos.2 lt).ne']

theorem boldness_le_sq (nonneg : 0 ≤ β) (lt : β < 1) (t : ℝ) : β / 2 + β / 2 * boldness β t ≤ t ^ 2 := by
  have le : β * (max (2 * |t| - t ^ 2 - β) 0 / (1 - β)) ≤ t ^ 2 := by
    rw [← mul_div_assoc, div_le_iff₀ (sub_pos.2 lt), mul_max_of_nonneg _ _ nonneg]
    exact max_le (by linarith [sq_nonneg (|t| - β), sq_abs t]) (by linarith [mul_nonneg (sq_nonneg t) (sub_pos.2 lt).le])
  rw [boldness]
  linarith

theorem abs_stretch_le {t : ℝ} (le : |t| ≤ 1) : |stretch t| ≤ 1 := by
  rw [stretch, mul_comm 2, ← mul_sub, abs_mul, abs_of_nonneg (a := 2 - |t|) (by linarith)]
  linarith [sq_nonneg (|t| - 1)]

theorem gain_le_stretch (y : F2) (t : ℝ) : 2 * bitSign y * t - t ^ 2 ≤ bitSign y * stretch t := by
  have signed : bitSign y * t ≤ |t| := (le_abs_self _).trans_eq (by rw [abs_mul, abs_bitSign, one_mul])
  rw [stretch]
  linarith [mul_le_mul_of_nonneg_right signed (abs_nonneg t), sq_abs t]

/-! ## The three parameters

The estimates here are randomized, so that the bounds serve for unlimited and for efficient parties alike. -/

section
variable (rate : HasRate e (1 - β)) (S : Source Sent Received)
include rate

theorem correlation_erasure : (erasure e S).correlation = β * (1 - 2 * S.error) := by
  have right : 1 - 2 * S.error = S.views.ex fun v => bitSign (S.outB v.2).2 * bitSign (S.outA v.1 (S.outB v.2).1) := by
    rw [Law.ex_bitSign_mul, show S.error = 1 - _ from S.views.pr_not fun v => (S.outB v.2).2 = S.outA v.1 (S.outB v.2).1]
    ring
  rw [right, ← Law.ex_const_mul]
  simp only [Source.correlation, Law.ex_map, Law.ex_prod, Law.ex_const, ex_unif_pair]
  refine S.views.ex_congr fun v => (rate fun e => (unif F2).ex fun own =>
    bitSign (S.outA v.1 ((S.outB v.2).1 + e)) * bitSign (if e = 0 then (S.outB v.2).2 else own)).trans ?_
  simp [ex_unif_F2, mul_comm]

theorem alice_gain_le (nonneg : 0 ≤ β) (lt : β < 1) (F : (erasure e S).ViewA → Law T) (val : T → ℝ) :
    ((erasure e S).forAlice.ex fun p => (F p.1).ex fun t => 2 * bitSign p.2 * val t - val t ^ 2) ≤
      (unif (Str k × F2)).ex fun r => (unif F2).ex fun d => β ^ 2 + β * (1 - β) *
        S.forSender.ex fun p => (F ((p.1, r), d)).ex fun t => bitSign p.2 * (bitSign d * boldness β (val t)) := by
  have each (G : F2 → Law T) (c bit : F2) :
      ((unif (Str k × F2)).ex fun r => (G (c + e r.1)).ex fun t =>
        2 * bitSign (if e r.1 = 0 then bit else r.2) * val t - val t ^ 2) ≤
      (unif F2).ex fun d => β ^ 2 + β * (1 - β) * (G d).ex fun t => bitSign c * (bitSign d * boldness β (val t)) := by
    rw [ex_unif_pair]
    refine (rate fun e => (unif F2).ex fun own => (G (c + e)).ex fun t =>
      2 * bitSign (if e = 0 then bit else own) * val t - val t ^ 2).trans_le ?_
    have hit := mul_le_mul_of_nonneg_left ((G c).ex_mono fun t => gain_le_boldness lt bit (val t)) nonneg
    have miss := mul_le_mul_of_nonneg_left ((G (c + 1)).ex_mono fun t => boldness_le_sq nonneg lt (val t)) (sub_pos.2 lt).le
    rcases F2.eq_zero_or_one c with rfl | rfl
    all_goals
      simp only [ex_unif_F2, Law.ex_add, Law.ex_sub, Law.ex_const, Law.ex_const_mul, one_ne_zero, ite_true, ite_false,
        bitSign_zero, bitSign_one, zero_add, add_zero, CharTwo.add_self_eq_zero] at hit miss ⊢
      linarith
  refine (S.views.ex_mono fun v => (unif (Str k × F2)).ex_mono fun r =>
    each (fun d => F ((v.1, r), d)) (S.outB v.2).1 (S.outB v.2).2).trans_eq ?_
  simp only [Law.ex_comm S.views (unif (Str k × F2)), Law.ex_comm S.views (unif F2)]
  simp only [Source.forSender, Law.ex_map, Law.ex_add, Law.ex_const, Law.ex_const_mul]

omit rate in
theorem bob_gain_le (F : (erasure e S).ViewB → Law T) (val : T → ℝ) :
    ((erasure e S).forBob.ex fun p => (F p.1).ex fun t => 2 * bitSign p.2 * val t - val t ^ 2) ≤
      (unif (Str k × F2)).ex fun r => if e r.1 = 0 then 1 else
        S.forReceiver.ex fun p => (F ((p.1.1, r), (S.outB p.1.1).1 + 1)).ex fun t => bitSign p.2 * stretch (val t) := by
  simp only [Source.forBob, Source.forReceiver, Law.ex_map, Law.ex_prod, Law.ex_const]
  rw [Law.ex_comm]
  refine Law.ex_mono _ fun r => ?_
  rcases F2.eq_zero_or_one (e r.1) with h | h
  · rw [ite_eq_left h]
    refine Law.ex_le_const _ fun v => Law.ex_le_const _ fun t => ?_
    generalize S.outA _ _ = x
    linarith [sq_nonneg (bitSign x - val t), bitSign_sq x]
  · simp only [h, one_ne_zero, ite_false, show ∀ c : F2, 1 - c = c + 1 by decide]
    exact Law.ex_mono _ fun _ => Law.ex_mono _ fun _ => gain_le_stretch _ _

theorem ex_hit_or (q : ℝ) : ((unif (Str k × F2)).ex fun r => if e r.1 = 0 then 1 else q) = β + (1 - β) * q := by
  refine (ex_unif_pair _).trans (((unif _).ex_congr fun r => (unif F2).ex_const (if e r = 0 then 1 else q)).trans ?_)
  simpa [add_comm] using rate fun e => if e = 0 then 1 else q

end

/-- For some `β`, these parameters are past the threshold. Any `β` a little above `√(pq / ((1 - p)(1 - q)))` will do. -/
theorem exists_rate (hp : 0 ≤ p) (hq : 0 ≤ q) (sum : p + q < 1) (bound : √(q * (1 - p)) + √(p * (1 - q)) < 1 - 2 * ε) :
    ∃ (k : ℕ) (e : Str k → F2) (β : ℚ), HasRate e (1 - β) ∧ (0 : ℝ) < β ∧ (β : ℝ) < 1 ∧
      √((β ^ 2 + β * (1 - β) * p) * (β + (1 - β) * q)) < β * (1 - 2 * ε) := by
  have hs := Real.sq_sqrt (mul_nonneg hq (show 0 ≤ 1 - p by linarith))
  have ht := Real.sq_sqrt (mul_nonneg hp (show 0 ≤ 1 - q by linarith))
  have s0 := Real.sqrt_nonneg (q * (1 - p))
  have t0 := Real.sqrt_nonneg (p * (1 - q))
  generalize √(q * (1 - p)) = s, √(p * (1 - q)) = t, 1 - 2 * ε = γ at *
  have hA : 0 < (1 - p) * (1 - q) := mul_pos (by linarith) (by linarith)
  have gap : 0 < γ ^ 2 - (s + t) ^ 2 := sub_pos.2 (pow_lt_pow_left₀ bound (by positivity) two_ne_zero)
  have product : (s * t) ^ 2 = p * q * ((1 - p) * (1 - q)) := by rw [mul_pow, hs, ht]; ring
  obtain ⟨best, nonneg, hbest⟩ : ∃ best, 0 ≤ best ∧ s * t = best * ((1 - p) * (1 - q)) :=
    ⟨_, by positivity, (div_mul_cancel₀ _ hA.ne').symm⟩
  have square : p * q = best ^ 2 * ((1 - p) * (1 - q)) := mul_right_cancel₀ hA.ne' (by rw [← product, hbest]; ring)
  have lt_one : best < 1 := (sq_lt_one_iff₀ nonneg).1 (lt_of_mul_lt_mul_right (by linarith) hA.le)
  obtain ⟨k, e, miss, rate, above, below⟩ := exists_rate_between (le_max_left 0 (1 - best - (γ ^ 2 - (s + t) ^ 2)))
    (y := 1 - best) (max_lt (by linarith) (by linarith)) (by linarith)
  obtain ⟨β, rfl⟩ : ∃ β, miss = 1 - β := ⟨1 - miss, by ring⟩
  push_cast [max_lt_iff] at rate above below
  have pos : (0 : ℝ) < β := by linarith
  refine ⟨k, e, β, rate, pos, by linarith, (Real.sqrt_lt' (mul_pos pos (by linarith))).2 ?_⟩
  have small : (1 - p) * (1 - q) * ((β - best) * (β - best)) < β * (γ ^ 2 - (s + t) ^ 2) :=
    (mul_le_of_le_one_left (mul_self_nonneg _) (mul_le_one₀ (by linarith) (by linarith) (by linarith))).trans_lt
      (mul_lt_mul' (by linarith) (by linarith) (by linarith) pos)
  linear_combination (β : ℝ) * (small + square - β * hs - β * ht - 2 * β * hbest)

/-! ## Sources and protocols -/

variable {I : Set ℕ} {π : ℕ → Protocol Sent Received}

/-- A party's view of the weak OT, with its new coins and the message. -/
abbrev Seen (V : Type) (k : ℕ) := (V × Str k × F2) × F2

theorem adv₂_erasure_le (rate : HasRate e (1 - β)) (nonneg : 0 ≤ β) (lt : β < 1) {S : Source Sent Received}
    (weak : S.IsWeakOT p q ε) :
    adv₂ (erasure e S).forAlice ≤ β ^ 2 + β * (1 - β) * p ∧ adv₂ (erasure e S).forBob ≤ β + (1 - β) * q := by
  refine ⟨adv₂_le fun f _ => ?_, adv₂_le fun f hf => ?_⟩
  · refine (alice_gain_le rate S nonneg lt .pure f).trans (Law.ex_le_const _ fun r => Law.ex_le_const _ fun d => ?_)
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_trans ?_ weak.sender) (mul_nonneg nonneg (sub_pos.2 lt).le))
    exact le_adv S.forSender (f := fun v => bitSign d * boldness β (f ((v, r), d))) fun _ => by
      simpa [abs_mul] using abs_boldness_le lt _
  · refine (bob_gain_le S .pure f).trans (le_of_le_of_eq (Law.ex_mono _ fun r => ?_) (ex_hit_or rate q))
    split_ifs
    · exact le_rfl
    · exact (le_adv S.forReceiver fun v => abs_stretch_le (hf ((v.1, r), (S.outB v.1).1 + 1))).trans weak.receiver

theorem adv₂LE_erasure {β : ℚ} (rate : HasRate e (1 - β)) (nonneg : (0 : ℝ) ≤ β) (lt : (β : ℝ) < 1) {V : Type} [Coded V]
    (μ : ℕ → Law (V × V)) (X : ℕ → V → Sent) (Y : ℕ → V → Received) (hY : Efficient Y)
    (sender : AdvLE (V := V) I (fun κ => Source.forSender ⟨μ κ, X κ, Y κ⟩) p)
    (receiver : AdvLE (V := V × F2) I (fun κ => Source.forReceiver ⟨μ κ, X κ, Y κ⟩) q) :
    Adv₂LE (V := Seen V k) I (fun κ => (erasure e ⟨μ κ, X κ, Y κ⟩).forAlice) (β ^ 2 + β * (1 - β) * p) ∧
      Adv₂LE (V := Seen V k) I (fun κ => (erasure e ⟨μ κ, X κ, Y κ⟩).forBob) (β + (1 - β) * q) := by
  refine ⟨fun f => ?_, fun f => ?_⟩
  · have cast (d : F2) (t : Estimate) :
        bitSign d * boldness (β : ℝ) t.val = ((Estimate.ofBit d).val * boldness β t.val : ℚ) := by simp [boldness]
    have guess (r : Str k × F2) (d : F2) := sender <| Predictor.apply ⟨fun κ v => f.run κ ((v, r), d), by efficient⟩
      (fun t => (Estimate.ofBit d).val * boldness β t.val)
      (fun t => (Rat.cast_le (K := ℝ)).1 (by rw [Rat.cast_abs, ← cast]; simpa [abs_mul] using abs_boldness_le lt _))
      (by unfold boldness; ptime)
    refine (LimsupLE.ex (unif _) fun r => .ex (unif _) fun d => (LimsupLE.const ((β : ℝ) ^ 2)).add
      ((guess r d).const_mul (mul_nonneg nonneg (sub_pos.2 lt).le))).mono (fun κ => ?_) (by simp)
    refine (alice_gain_le rate ⟨μ κ, X κ, Y κ⟩ nonneg lt (f.run κ) (·.val)).trans ?_
    simp only [cast]
    exact le_rfl
  · have cast (t : Estimate) : stretch (t.val : ℝ) = (stretch t.val : ℚ) := by simp [stretch]
    have guess (r : Str k × F2) := receiver <|
      Predictor.apply ⟨fun κ v => f.run κ ((v.1, r), (Y κ v.1).1 + 1), by efficient [hY.call]⟩
        (fun t => stretch t.val) (fun t => (Rat.cast_le (K := ℝ)).1 (by simpa [cast] using abs_stretch_le t.abs_cast_le))
        (by unfold stretch; ptime)
    refine (LimsupLE.ex (unif _) fun r => ?_).mono (fun κ => bob_gain_le ⟨μ κ, X κ, Y κ⟩ (f.run κ) (·.val))
      (ex_hit_or rate q).le
    simp only [cast]
    split_ifs
    exacts [.const 1, guess r]

theorem le_correlation_erasure (rate : HasRate e (1 - β)) (nonneg : 0 ≤ β) {S : Source Sent Received} (le : S.error ≤ ε) :
    β * (1 - 2 * ε) ≤ (erasure e S).correlation :=
  (mul_le_mul_of_nonneg_left (by linarith) nonneg).trans_eq (correlation_erasure rate S).symm

theorem eventually_le_correlation (rate : HasRate e (1 - β)) (pos : 0 < β) (weak : IsWeakOTOn I π p q ε) {α : ℝ}
    (below : α < β * (1 - 2 * ε)) : ∀ᶠ κ in along I, α ≤ (erasure e (π κ).source).correlation := by
  filter_upwards [weak.error.eventually_le_add (div_pos (sub_pos.2 below) (mul_pos two_pos pos))] with κ le
  exact le_of_eq_of_le (by field_simp; ring) (le_correlation_erasure rate pos.le le)

/-- The message and the new outputs take polynomial time. -/
theorem efficient_erasure (e : Str k → F2) (hπ : IsPPT π) :
    Generated (A := fun _ => Seen (View Unit) k) (B := fun _ => Seen (View Unit) k)
      (fun κ => (erasure e (π κ).source).views) ∧
    Efficient (fun κ (v : Seen (View Unit) k) => (erasure e (π κ).source).outA v) ∧
    Efficient fun κ (v : Seen (View Unit) k) => (erasure e (π κ).source).outB v := by
  have generated := (hπ.generated.prod (generated_coins fun _ => Str k × F2)).bobSends
    (g := fun κ v => ((π κ).outB v.1).1 + e v.2.1) (by efficient [hπ.outB.call, ptime_table e])
  exact ⟨generated, by efficient [hπ.outA.call], by efficient [hπ.outB.call, ptime_table e]⟩

variable (hp : 0 ≤ p) (hq : 0 ≤ q) (sum : p + q < 1) (bound : √(q * (1 - p)) + √(p * (1 - q)) < 1 - 2 * ε)
include hp hq sum bound

theorem exists_amplifier : ∃ Amp : Amplifier Sent Received, ∀ (κ : ℕ) (S : Source Sent Received), S.IsWeakOT p q ε →
    (Amp.run κ S).IsWeakOT (1 / 2 ^ κ) (1 / 2 ^ κ) (1 / 2 ^ κ) := by
  obtain ⟨k, e, β, rate, pos, lt, past⟩ := exists_rate hp hq sum bound
  have rest := sub_pos.2 lt
  have makes : Makes enc fun _ : ℕ => erasure e :=
    ((Makes.self.prod (.coins (fun _ => Str k × F2) (.of_pspace (by ptime)))).bobSends (by ptime [ptime_table e])).map
      (by ptime) (by ptime [ptime_table e])
  obtain ⟨Amp, works, -⟩ := threshold_after makes (by positivity) (by positivity) past
  refine ⟨Amp, fun κ S weak => ?_⟩
  obtain ⟨error, sender, receiver⟩ := works κ S (le_correlation_erasure rate pos.le weak.error)
  obtain ⟨alice, bob⟩ := adv₂_erasure_le rate pos.le lt weak
  exact ⟨sender alice, receiver bob, error⟩

/-- One more message takes a weak OT protocol past the threshold. -/
theorem exists_pastThreshold (hπ : IsPPT π) (weak : IsWeakOTOn I π p q ε) : ∃ π', IsPPT π' ∧ IsPastThresholdOn I π' := by
  obtain ⟨k, e, β, rate, pos, lt, past⟩ := exists_rate hp hq sum bound
  obtain ⟨α, above, below⟩ := exists_between past
  obtain ⟨alice, bob⟩ := adv₂LE_erasure rate pos.le lt _ (fun κ => (π κ).outA) _ hπ.outB weak.sender weak.receiver
  obtain ⟨generated, hX, hY⟩ := efficient_erasure e hπ
  obtain ⟨π', φ, ψ, hπ', hφ, hψ, image⟩ := generated.exists_protocol_with_outputs hX hY
  refine ⟨π', hπ', α, _, _, above, ?_, fun f => ?_, fun f => ?_⟩
  · exact (eventually_le_correlation rate pos weak below).mono fun κ le =>
      le.trans_eq (congrArg (Law.ex · id) (image (fun _ _ x y => bitSign x * bitSign y) κ)).symm
  · simp only [Source.forAlice, image fun v _ _ y => (v, y)]
    exact alice ⟨fun κ v => f.run κ (φ κ v), by efficient [hφ.call]⟩
  · simp only [Source.forBob, image fun _ v x _ => (v, x)]
    exact bob ⟨fun κ v => f.run κ (ψ κ v), by efficient [hψ.call]⟩

/-- That message does not depend on the attacker, whose advice is just a part of its view. -/
theorem otExistsAgainst {Z : Set (ℕ → Advice)} (h : WeakOTExistsAgainst Z I p q ε) : OTExistsAgainst Z I := by
  obtain ⟨π, hπ, weak, resists⟩ := h
  obtain ⟨k, e, β, rate, pos, lt, past⟩ := exists_rate hp hq sum bound
  obtain ⟨α, above, below⟩ := exists_between past
  have knows (z) (hz : z ∈ Z) := adv₂LE_erasure (V := View Unit × Advice) rate pos.le lt
    (fun κ => ((π κ).source.withAdvice (z κ)).views) (fun κ v => (π κ).outA v.1) (fun κ v => (π κ).outB v.1)
    (by efficient [hπ.outB.call]) (resists z hz).1 (resists z hz).2
  let reorder (f : Predictor (Seen (View Unit) k × Advice)) : Predictor (Seen (View Unit × Advice) k) :=
    ⟨fun κ v => f.run κ (((v.1.1.1, v.1.2), v.2), v.1.1.2), by efficient⟩
  obtain ⟨generated, hX, hY⟩ := efficient_erasure e hπ
  exact generated.threshold hX hY above (eventually_le_correlation rate pos weak below)
    (fun z hz f => (knows z hz).1 (reorder f)) fun z hz f => (knows z hz).2 (reorder f)

end FromOutputs

theorem weak_ot_from_outputs : WeakOTFromOutputs := fun _ _ _ hp hq sum bound =>
  ⟨FromOutputs.exists_amplifier hp hq sum bound, fun _ hπ I weak =>
    let ⟨π', hπ', past⟩ := FromOutputs.exists_pastThreshold hp hq sum bound hπ weak
    threshold_for_protocols π' hπ' I past⟩

theorem weak_ot_against_advice : WeakOTAgainstAdvice := fun _ _ _ hp hq sum bound _ _ =>
  FromOutputs.otExistsAgainst hp hq sum bound

end OTThreshold
