import CoinFlipping.Agreement

/-!
# Players with private coins fit the model

In our protocols a player draws each message afresh, given what has been said. One might instead give each player
private coins, from any probability space, and make its messages a function of those. We show that this is no more
general, for broadcast or for agreement: the player may as well draw each message from its conditional distribution,
given that its coins are consistent with what it has sent so far.
-/

noncomputable section

namespace CoinFlipping.PrivateCoins

open MeasureTheory ProbabilityTheory
open scoped Classical

variable {n : ℕ} {Ω Msg β : Type} {Q : Finset (Fin n)}

/-- The transcript when player `i` has the coins `ω i` and, if honest, sends `next (ω i) t i` after the transcript `t`. -/
def play (next : Ω → Transcript n Msg → Fin n → Msg) (σ : Strategy Q Msg) (ω : Fin n → Ω) : ℕ → Transcript n Msg
  | 0 => []
  | r + 1 => play next σ ω r ++ [σ.round (play next σ ω r) fun i => next (ω i) (play next σ ω r) i]

theorem round_eq_iff (σ : Strategy Q Msg) (t : Transcript n Msg) (x y : Fin n → Msg) :
    σ.round t x = y ↔ σ.round t y = y ∧ ∀ i ∉ Q, x i = y i := by
  have same (h : ∀ i ∉ Q, x i = y i) : σ.round t x = σ.round t y := funext fun i => by
    by_cases hi : i ∈ Q <;> simp [Strategy.round, hi, h, fun j : {i // i ∉ Q} => h j j.2]
  refine ⟨fun h => ?_, fun h => (same h.2).trans h.1⟩
  have honest : ∀ i ∉ Q, x i = y i := fun i hi => (dite_eq_right hi).symm.trans (congrFun h i)
  exact ⟨(same honest).symm.trans h, honest⟩

theorem expect_honest_eq (μ : Fin n → PMF β) (y : Fin n → β) [∀ x : Fin n → β, Decidable (∀ i ∉ Q, x i = y i)] :
    (expect (independent μ) fun x => if ∀ i ∉ Q, x i = y i then 1 else 0) = ∏ i ∈ Qᶜ, μ i (y i) := by
  rw [Finset.prod_congr rfl fun i _ => apply_eq_expect (μ i) (y i), ← expect_independent_prod]
  simp [Finset.prod_boole]

theorem run_append (honest : Transcript n Msg → Fin n → PMF Msg) (σ : Strategy Q Msg) (r : ℕ) (t : Transcript n Msg)
    (y : Fin n → Msg) : run honest σ (r + 1) (t ++ [y]) =
      run honest σ r t * expect (independent (honest t)) fun x => if σ.round t x = y then 1 else 0 := by
  rw [run, PMF.bind_apply, tsum_eq_single t fun s hs => by simp [hs.symm], apply_eq_expect (PMF.map _ _), expect_map]
  simp

variable [MeasurableSpace Ω] (ρ : Measure Ω) [IsProbabilityMeasure ρ]

/-- The distribution of `X` given the event `S`, as a `PMF`. It is arbitrary if `S` is null. -/
def given [Nonempty β] [Countable β] (S : Set Ω) (X : Ω → β) : PMF β :=
  letI : MeasurableSpace β := ⊤
  if _ : IsProbabilityMeasure (ρ[|S].map X) then (ρ[|S].map X).toPMF else PMF.pure (Classical.arbitrary β)

theorem mul_given [Nonempty β] [Countable β] {S : Set Ω} {X : Ω → β} (hS : MeasurableSet S)
    (hX : ∀ b, MeasurableSet {ω | X ω = b}) (b : β) : ρ S * given ρ S X b = ρ (S ∩ {ω | X ω = b}) := by
  by_cases null : ρ S = 0
  · rw [null, zero_mul, measure_inter_null_of_null_left _ null]
  let : MeasurableSpace β := ⊤
  have measurable : Measurable X := measurable_to_countable' hX
  have := cond_isProbabilityMeasure null
  rw [given, dite_eq_left (by infer_instance), Measure.toPMF_apply, Measure.map_apply measurable (.singleton b), mul_comm]
  exact cond_mul_eq_inter hS _ ρ

/-- Let `C t i` be the set of coins with which player `i` would have sent its messages in `t`, and let it draw each message
given `C t i`. A transcript that the coalition's strategy permits then has the probability that all the honest coins are
consistent with it. -/
theorem run_eq_prod [Nonempty Msg] [Countable Msg] {next : Ω → Transcript n Msg → Fin n → Msg}
    (measurable : ∀ t i m, MeasurableSet {ω | next ω t i = m}) {C : Transcript n Msg → Fin n → Set Ω}
    (start : ∀ i, C [] i = Set.univ) (append : ∀ t y i, C (t ++ [y]) i = C t i ∩ {ω | next ω t i = y i})
    (σ : Strategy Q Msg) (r : ℕ) (t : Transcript n Msg) :
    let p := run (fun t i => given ρ (C t i) (next · t i)) σ r t
    (p = 0 ∧ ∀ ω, play next σ ω r ≠ t) ∨
      p = ∏ i ∈ Qᶜ, ρ (C t i) ∧ (∀ i, MeasurableSet (C t i)) ∧ ∀ ω, play next σ ω r = t ↔ ∀ i ∉ Q, ω i ∈ C t i := by
  induction r generalizing t with
  | zero => by_cases h : t = [] <;> simp [run, play, h, start]
  | succ r ih =>
    obtain rfl | ⟨t, y, rfl⟩ := t.eq_nil_or_concat
    · exact .inl (by simp [run, play])
    have played (ω : Fin n → Ω) : play next σ ω (r + 1) = t ++ [y] ↔
        play next σ ω r = t ∧ σ.round t y = y ∧ ∀ i ∉ Q, next (ω i) t i = y i := by
      rw [play, List.append_singleton_inj]
      exact and_congr_right fun h => by rw [h, round_eq_iff]
    simp only [List.concat_eq_append, ne_eq, played, run_append]
    obtain ⟨zero, never⟩ | ⟨prod, hC, consistent⟩ := ih t
    · exact .inl ⟨by rw [zero, zero_mul], fun ω h => never ω h.1⟩
    by_cases follows : σ.round t y = y
    · have (x : Fin n → Msg) : σ.round t x = y ↔ ∀ i ∉ Q, x i = y i := by rw [round_eq_iff, and_iff_right follows]
      refine .inr ⟨?_, fun i => append t y i ▸ (hC i).inter (measurable t i _), fun ω => ?_⟩
      · simp only [this, expect_honest_eq, prod, ← Finset.prod_mul_distrib, append]
        exact Finset.prod_congr rfl fun i _ => mul_given ρ (hC i) (measurable t i) _
      · simp [consistent, follows, append, forall_and, imp_and]
    · have (x : Fin n → Msg) : σ.round t x ≠ y := fun h => follows ((round_eq_iff σ t x y).1 h).1
      exact .inl (by simp [this])

theorem measure_honest_mem {S : Fin n → Set Ω} (h : ∀ i, MeasurableSet (S i)) :
    MeasurableSet {ω : Fin n → Ω | ∀ i ∉ Q, ω i ∈ S i} ∧
      Measure.pi (fun _ => ρ) {ω | ∀ i ∉ Q, ω i ∈ S i} = ∏ i ∈ Qᶜ, ρ (S i) := by
  rw [show {ω : Fin n → Ω | ∀ i ∉ Q, ω i ∈ S i} = Set.pi (Qᶜ : Finset _) S by ext; simp]
  exact ⟨.pi (Set.to_countable _) fun i _ => h i, Measure.pi_pi_finset _ S Qᶜ⟩

variable [Nonempty Msg] [Countable Msg]

/-- **Broadcast.** For every protocol with private coins there is one in our model that gives every transcript the same
probability, against every coalition and strategy. -/
theorem broadcast (next : Ω → Transcript n Msg → Fin n → Msg) (measurable : ∀ t i m, MeasurableSet {ω | next ω t i = m}) :
    ∃ message : Transcript n Msg → Fin n → PMF Msg,
    ∀ (Q : Finset (Fin n)) (σ : Strategy Q Msg) (r : ℕ) (t : Transcript n Msg),
      run message σ r t = Measure.pi (fun _ => ρ) {ω | play next σ ω r = t} := by
  let C (t : Transcript n Msg) (i : Fin n) : Set Ω := {ω | ∀ k < t.length, t[k]?.map (· i) = next ω (t.take k) i}
  refine ⟨fun t i => given ρ (C t i) (next · t i), fun Q σ r t => ?_⟩
  obtain ⟨zero, never⟩ | ⟨prod, hC, consistent⟩ := run_eq_prod ρ measurable (C := C) (by simp [C])
    (fun t y i => by
      ext ω
      simp only [C, List.length_append, List.length_singleton, Nat.forall_lt_succ_right]
      simp +contextual [List.take_append_of_le_length, List.getElem?_append_left, le_of_lt, eq_comm]) σ r t
  · simp [zero, never]
  · simp only [prod, consistent, (measure_honest_mem ρ hC).2]

/-- **Agreement.** For every protocol with private coins there is one in our model in which the honest outputs have the
same distribution, for all inputs and against every coalition and strategy. -/
theorem agreement (send : Fin n → Ω → History n Msg → Fin n → Msg) (decide : Fin n → Ω → History n Msg → Option Bool)
    (hsend : ∀ i h m, MeasurableSet {ω | send i ω h = m}) (hdecide : ∀ i h b, MeasurableSet {ω | decide i ω h = b}) :
    ∃ P : AgreementProtocol n Msg, ∀ (input : Fin n → Bool) (Q : Finset (Fin n)) (σ : Strategy Q (Fin n → Msg)) (r : ℕ)
      (output : Fin n → Option Bool),
      let transcript ω := play (fun ω t i => send i ω (history input t i)) σ ω r
      (prob (P.outputs input σ r) fun o => ∀ i ∉ Q, o i = output i) =
        (Measure.pi fun _ => ρ).real {ω | ∀ i ∉ Q, decide i (ω i) (history input (transcript ω) i) = output i} := by
  let C (i : Fin n) (h : History n Msg) : Set Ω :=
    {ω | ∀ k < h.sent.length, h.sent[k]? = send i ω ⟨h.input, h.sent.take k, h.received.take k⟩}
  refine ⟨⟨fun i h => given ρ (C i h) (send i · h), fun i h => given ρ (C i h) (decide i · h)⟩, ?_⟩
  intro input Q σ r output transcript
  -- Compare the two probabilities one transcript at a time.
  let E (t) := {ω | transcript ω = t ∧ ∀ i ∉ Q, decide i (ω i) (history input t i) = output i}
  have each (t) : MeasurableSet (E t) ∧ Measure.pi (fun _ => ρ) (E t) =
      run (fun t i => given ρ (C i (history input t i)) (send i · (history input t i))) σ r t *
        ∏ i ∈ Qᶜ, given ρ (C i (history input t i)) (decide i · (history input t i)) (output i) := by
    obtain ⟨zero, never⟩ | ⟨prod, hC, consistent⟩ := run_eq_prod ρ (fun t i => hsend i (history input t i))
      (C := fun t i => C i (history input t i)) (by simp [C, history])
      (fun t y i => by
        ext ω
        simp only [C, history, List.map_append, List.map_singleton, List.length_append, List.length_singleton,
          Nat.forall_lt_succ_right]
        simp +contextual [List.take_append_of_le_length, List.getElem?_append_left, le_of_lt, eq_comm]) σ r t
    · simp [E, transcript, zero, never]
    · have : E t = {ω | ∀ i ∉ Q, ω i ∈ C i (history input t i) ∩ {ω | decide i ω (history input t i) = output i}} := by
        simp [E, transcript, consistent, forall_and, imp_and]
      rw [this, prod, ← Finset.prod_mul_distrib, Finset.prod_congr rfl fun i _ => mul_given ρ (hC i) (hdecide i _) _]
      exact measure_honest_mem ρ fun i => (hC i).inter (hdecide i _ _)
  rw [← ENNReal.toReal_ofReal (prob_nonneg _ _), ofReal_prob, AgreementProtocol.outputs, expect_bind,
    show {ω | ∀ i ∉ Q, decide i (ω i) (history input (transcript ω) i) = output i} = ⋃ t, E t by ext; simp [E],
    Measure.real, measure_iUnion (fun s t h => Set.disjoint_left.2 fun _ hs ht => h (hs.1.symm.trans ht.1))
      fun t => (each t).1]
  exact congrArg _ (tsum_congr fun t => by simp only [expect_honest_eq, (each t).2])

/-- **Theorem 11.1** for players with private coins. -/
theorem agreement_lower_bound {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in Filter.atTop, ∀ r : ℕ, 1 ≤ r → r ≤ (1 - ε) * logStar n →
    ∀ (Ω Msg : Type) [MeasurableSpace Ω] (ρ : Measure Ω) [IsProbabilityMeasure ρ] [Nonempty Msg] [Countable Msg]
      (send : Fin n → Ω → History n Msg → Fin n → Msg) (decide : Fin n → Ω → History n Msg → Option Bool),
      (∀ i h m, MeasurableSet {ω | send i ω h = m}) → (∀ i h b, MeasurableSet {ω | decide i ω h = b}) →
      ∃ (input : Fin n → Bool) (Q : Finset (Fin n)) (σ : Strategy Q (Fin n → Msg)), Q.card ≤ ε * n ∧
        let transcript ω := play (fun ω t i => send i ω (history input t i)) σ ω r
        (Measure.pi fun _ => ρ).real {ω | Agreed Q input fun i => decide i (ω i) (history input (transcript ω) i)} ≤ ε := by
  filter_upwards [agreementNeedsLogStar ε hε] with n fails r hr rounds Ω Msg _ ρ _ _ _ send decide hsend hdecide
  obtain ⟨P, same⟩ := agreement ρ send decide hsend hdecide
  obtain ⟨input, Q, σ, few, wins⟩ := fails r hr rounds Msg P
  refine ⟨input, Q, σ, few, ?_⟩
  intro transcript
  rw [prob_not] at wins
  by_cases honest : ∀ i, i ∈ Q
  · rw [prob_eq_one fun _ _ => ⟨by simp [honest], by simp [honest], by simp [honest]⟩] at wins
    exact measureReal_le_one.trans (by linarith)
  obtain ⟨k, hk⟩ := not_forall.1 honest
  -- The players agree on one of the two values, and each case has the same probability in the two models.
  let On (b : Bool) (o : Fin n → Option Bool) := Agreed Q input (fun _ => some b) ∧ ∀ i ∉ Q, o i = some b
  have split (o : Fin n → Option Bool) : Agreed Q input o ↔ On true o ∨ On false o := by
    rw [or_comm, ← Bool.exists_bool (p := (On · o))]
    refine ⟨fun h => ?_, fun ⟨b, hb, ho⟩ => ⟨fun i hi => by simp [ho i hi], fun i hi j hj => by rw [ho i hi, ho j hj],
      fun c hc i hi => (ho i hi).trans (hb.validity c hc i hi)⟩⟩
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 (h.termination k hk)
    exact ⟨b, ⟨by simp, by simp, fun c hc _ _ => hb.symm.trans (h.validity c hc k hk)⟩,
      fun i hi => (h.agreement i hi k hk).trans hb⟩
  have each (b : Bool) : (Measure.pi fun _ => ρ).real
      {ω | On b fun i => decide i (ω i) (history input (transcript ω) i)} = prob (P.outputs input σ r) (On b) := by
    by_cases h : Agreed Q input fun _ => some b
    · simpa only [On, h, true_and] using (same input Q σ r fun _ => some b).symm
    · simp [On, h, prob]
  have total : prob (P.outputs input σ r) (On true) + prob (P.outputs input σ r) (On false) ≤
      prob (P.outputs input σ r) (Agreed Q input) := by
    rw [← ENNReal.ofReal_le_ofReal_iff (prob_nonneg _ _), ENNReal.ofReal_add (prob_nonneg _ _) (prob_nonneg _ _),
      ofReal_prob, ofReal_prob, ofReal_prob, ← expect_add]
    refine expect_mono fun o _ => ?_
    have : ¬(On true o ∧ On false o) := fun h => by simpa using (h.1.2 k hk).symm.trans (h.2.2 k hk)
    by_cases h : On true o <;> by_cases h' : On false o <;> simp_all
  simp only [split, Set.ofPred_or]
  linarith [measureReal_union_le (μ := Measure.pi fun _ : Fin n => ρ)
    {ω | On true fun i => decide i (ω i) (history input (transcript ω) i)}
    {ω | On false fun i => decide i (ω i) (history input (transcript ω) i)}, each true, each false]

end CoinFlipping.PrivateCoins
