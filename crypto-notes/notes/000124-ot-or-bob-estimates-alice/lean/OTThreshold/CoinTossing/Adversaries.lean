import OTThreshold.CoinTossing.Forecasts

/-! # Four adversaries (Step 4 of Theorem 13.2)

There is an adversary for each party and each outcome that it may favour. Before sending a message it computes its forecasts,
and quits if the plan says that this favours its outcome. Each forecast has its own part of the adversary's tape, and so
comes out the same every time. The plan is a finite table, so the adversary is efficient. -/

noncomputable section
namespace OTThreshold.Coins
open Complexity Cryptography Filter

theorem efficient_sideBySide {V Z : Type} [Coded V] [Coded Z] {m : ℕ} {f : Fin m → ℕ → V → Z} (hf : ∀ i, Efficient (f i)) :
    Efficient fun κ v i => f i κ v :=
  efficient_iff.2 <| .lam (by ptime) <| PTime.finiteCases (f := fun (q : Σ _ : Σ _ : ℕ, V, Fin m) i => f i q.1.1 q.1.2) .var
    fun i => by ptime [(hf i).call]

/-- Several PPT algorithms can draw independent coins from one tape. -/
theorem exists_shared_tape {V Z : Type} [Coded V] [Coded Z] {m : ℕ} {f : Fin m → ℕ → V → Law Z} (hf : ∀ i, PPT (f i))
    {ν : Fin m → ℕ → Law V} (hν : ∀ i, Samplable (ν i)) :
    ∃ (n : ℕ → ℕ) (g : Fin m → ℕ → V × Tape → Z), PolyTime n ∧ (∀ i, Efficient (g i)) ∧
      ∀ κ (v : Fin m → V), (∀ i, v i ∈ (ν i κ).support) →
        ((randomTape (n κ)).map fun r i => g i κ (v i, r)) = .pi fun i => f i κ (v i) := by
  induction m with
  | zero =>
    refine ⟨fun _ => 0, Fin.elim0, by efficient, fun i => i.elim0, fun κ v _ => Law.ext' fun φ => ?_⟩
    rw [show φ = fun _ => φ Fin.elim0 from funext fun _ => congrArg φ (Subsingleton.elim ..), Law.ex_const, Law.ex_const]
  | succ m ih =>
    obtain ⟨n₀, g₀, hn₀, hg₀, first⟩ := exists_tape (hf 0) (hν 0)
    obtain ⟨n, g, hn, hg, rest⟩ := ih (fun i => hf i.succ) fun i => hν i.succ
    refine ⟨fun κ => n₀ κ + n κ, Fin.cons (fun κ p => g₀ κ (p.1, p.2.take (n₀ κ))) fun i κ p => g i κ (p.1, p.2.drop (n₀ κ)),
      by efficient [hn₀.call, hn.call], fun i => ?_, fun κ v hv => Law.ext' fun φ => ?_⟩
    · induction i using Fin.cases with
      | zero => rw [Fin.cons_zero]; efficient [hg₀.call, hn₀.call]
      | succ i => rw [Fin.cons_succ]; efficient [(hg i).call, hn₀.call]
    rw [Law.pi_finCons, ← first κ _ (hv 0) _ le_rfl, ← rest κ (fun i => v i.succ) fun i => hv i.succ]
    simp only [Law.ex_map, Law.ex_bind, ex_randomTape_add]
    refine Law.ex_congr_support _ fun r hr => Law.ex_congr _ fun r' => congrArg φ (funext (Fin.cases ?_ fun i => ?_)) <;>
      simp [← length_of_mem_randomTape hr]

/-- If there is at most one time at which to quit, then the effect of quitting is a sum over the times. The outcome `c` may
be a little different from what the honest party outputs at the end. -/
theorem effect_of_quitting {R : ℕ} {quits : ℕ → Bool} (once : ∀ j k : Fin R, quits j → quits k → j = k) (x : ℕ → ℝ)
    (c : ℝ) : |x ((List.range R).findIdx quits) - (c + ∑ k : Fin R, if quits k then x k - c else 0)| ≤ |x R - c| := by
  by_cases ever : ∃ k : Fin R, quits k
  · obtain ⟨k, hk⟩ := ever
    have first : (List.range R).findIdx quits = k := (List.findIdx_eq (by simp)).2 ⟨by simpa, fun j lt => by
      simpa using fun hj => lt.ne (congrArg Fin.val (once ⟨j, lt.trans k.2⟩ k hj hk))⟩
    rw [first, Fintype.sum_eq_single k fun j ne => ite_eq_right fun hj => ne (once j k hj hk), ite_eq_left hk, add_sub_cancel,
      sub_self, abs_zero]
    exact abs_nonneg _
  · rw [List.findIdx_eq_length.2 fun k hk => by simpa using not_exists.1 ever ⟨k, List.mem_range.1 hk⟩]
    simp [not_exists.1 ever]

variable {J : Set ℕ} {δ : ℝ} {π : ℕ → Protocol F2 F2} {R : ℕ}

/-- The adversary that plays `p` and favours the outcome `ξ`. When it quits, it replaces the coin by the backup bit. -/
theorem IsCoinToss.exists_adversary (toss : IsCoinToss π R) (F : ∀ k : Fin (R + 1), BackupForecast J δ π k)
    {plan : Plan R (Grid δ)} (once : plan.QuitsOnce) (p : Fin 2) (ξ : F2) : ∃ A : FailStop, ∀ κ,
      |(A.outcome κ (π κ)).ex bitSign - ((((π κ).views () ()).ex fun v => bitSign ((π κ).outA v.1)) +
        (execution F κ).ex fun ω => ∑ k : Fin R, if sender k = p ∧ plan.move k (own p ω.2) = some ξ then
          bitSign (backup (π κ) p k ω.1) - bitSign ((π κ).outA ω.1.1) else 0)| ≤ ((π κ).views () ()).ex (differ (π κ)) := by
  obtain ⟨n, g, hn, hg, draws⟩ := exists_shared_tape (fun j => (F j).ppt_copy p)
    (ν := fun j κ => ((π κ).views () ()).map fun v => (own p v).upTo j)
    fun j => by unfold own; efficient [toss.ppt.generated.samplable.call]
  let z (κ : ℕ) (w : View Unit × Tape) (j : Fin (R + 1)) := g j κ (w.1.upTo j, w.2)
  have hz : Efficient z := efficient_sideBySide fun j => by efficient [(hg j).call]
  let move (z : Fin (R + 1) → Grid δ) (k : Fin R) : Bool := plan.move k z = some ξ
  let quits (κ : ℕ) (w : Tape × View Unit) : Bool :=
    ∃ k : Fin R, k = w.2.messages.length ∧ move (z κ (next (π κ) p w.2, w.1)) k
  refine ⟨⟨p, n, quits, hn, by unfold quits; efficient [ptime_table move, hz.call, (toss.efficient_next p).call]⟩,
    fun κ => ?_⟩
  -- It quits exactly when the plan says so on the forecasts that it would have by the end.
  have quits_iff {v} (hv : v ∈ ((π κ).views () ()).support) (r) (k : Fin R) :
      (k % 2 = p.val && quits κ (r, (own p v).upTo k)) ↔ sender k = p ∧ plan.move k (z κ (own p v, r)) = some ξ := by
    rw [Bool.and_eq_true, decide_eq_true_eq, show k % 2 = p.val ↔ sender k = p from Fin.val_inj (a := sender k)]
    refine and_congr_right ?_
    rintro rfl
    have same : known (k + 1) (z κ ((own (sender k) v).upTo (k + 1), r)) = known (k + 1) (z κ (own (sender k) v, r)) :=
      known_eq_iff.2 fun j le => by simp only [z, View.upTo_upTo _ le]
    simp [quits, move, toss.length_upTo hv _ k.2.le, Fin.val_inj, toss.next_upTo hv k.2, Plan.move, same]
  rw [ex_execution F κ p fun v z => ∑ k : Fin R, if sender k = p ∧ plan.move k z = some ξ then
    bitSign (backup (π κ) p k v) - bitSign ((π κ).outA v.1) else 0, ← Law.ex_add, ex_outcome, ← Law.ex_sub]
  refine (Law.abs_ex_le _ _).trans (Law.ex_mono_support _ fun v hv => ?_)
  have law : ((randomTape (n κ)).map fun r => z κ (own p v, r)) = forecasts F p κ (own p v) :=
    (draws κ _ fun j => Law.mem_support_map.2 ⟨v, hv, rfl⟩).trans (congrArg Law.pi (funext fun j => (F j).adapted ..))
  have effect (r) := effect_of_quitting (R := R) (quits := fun k => k % 2 = p.val && quits κ (r, (own p v).upTo k))
    (fun j k hj hk => once (z κ (own p v, r)) j k (by simp [(quits_iff hv r j).1 hj]) (by simp [(quits_iff hv r k).1 hk]))
    (fun k => bitSign (backup (π κ) p k v)) (bitSign ((π κ).outA v.1))
  have last : |bitSign (backup (π κ) p R v) - bitSign ((π κ).outA v.1)| ≤ differ (π κ) v := by
    rw [toss.backup_last hv]
    split_ifs <;> simp [differ]
  have mean := (randomTape (n κ)).abs_ex_sub_le_const fun r => (effect r).trans last
  simpa only [toss.rounds, quits_iff hv, ← law, Law.ex_map, Law.ex_add, Law.ex_const] using mean

/-- Each occasion for quitting belongs to exactly one of the four adversaries. -/
private theorem sum_adversaries (q : Fin 2) (move : Fin 2 → Option F2) (x : Fin 2 → ℝ) :
    stake (move q) * x q = ∑ a : Fin 2 × F2, bitSign a.2 * if q = a.1 ∧ move a.1 = some a.2 then x a.1 else 0 := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  cases h : move q <;> simp [stake, ite_and, h]

/-- In an `ε`-fair protocol, each of the four moves the mean of the sign by at most `2ε`. So no plan gains more than `8ε`,
up to the error of the honest outputs. -/
theorem IsCoinToss.gain_le (toss : IsCoinToss π R) (F : ∀ k : Fin (R + 1), BackupForecast J δ π k) {ε η : ℝ} (hη : 0 < η)
    (fair : ∀ A : FailStop, ∀ᶠ κ in atTop, |(A.outcome κ (π κ)).pr (· = 1) - 1 / 2| ≤ ε) :
    ∀ᶠ κ in atTop, ∀ plan : Plan R (Grid δ), plan.QuitsOnce → plan.gain (execution F κ) (fun p ω => own p ω.2)
      (fun k ω => backup (π κ) (sender k) k ω.1) (fun ω => (π κ).outA ω.1.1) ≤ 8 * ε + 8 * η := by
  refine eventually_all.2 fun plan => eventually_imp_distrib_left.2 fun once => ?_
  choose A outcome using fun a : Fin 2 × F2 => toss.exists_adversary F once a.1 a.2
  filter_upwards [eventually_all.2 fun a => fair (A a), toss.nearly_correct hη] with κ fair ⟨unbiased, apart⟩
  calc _ = ∑ a : Fin 2 × F2, bitSign a.2 * (execution F κ).ex fun ω => ∑ k : Fin R,
        if sender k = a.1 ∧ plan.move k (own a.1 ω.2) = some a.2 then
          bitSign (backup (π κ) a.1 k ω.1) - bitSign ((π κ).outA ω.1.1) else 0 := by
        simp only [Plan.gain, ← Law.ex_const_mul, ← Law.ex_sum, Finset.mul_sum]
        refine Law.ex_congr _ fun ω => .trans (Finset.sum_congr rfl fun k _ => ?_) Finset.sum_comm
        exact sum_adversaries (sender k) (fun p => plan.move k (own p ω.2)) fun p => bitSign (backup (π κ) p k ω.1) - _
    _ ≤ ∑ _a : Fin 2 × F2, (2 * ε + 2 * η) := Finset.sum_le_sum fun a _ => by
        refine (le_abs_self _).trans ?_
        have moved : |((A a).outcome κ (π κ)).ex bitSign| ≤ 2 * ε := by
          rw [abs_ex_bitSign]
          linarith [fair a]
        have near := (outcome a κ).trans apart
        rw [abs_mul, abs_bitSign, one_mul]
        rw [abs_le] at moved near unbiased ⊢
        constructor <;> linarith [moved.1, moved.2, near.1, near.2, unbiased.1, unbiased.2]
    _ = 8 * ε + 8 * η := by
        norm_num
        ring

end OTThreshold.Coins
