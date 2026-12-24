import OneWayActions.Eve.PopularEntries
import OneWayActions.Eve.Growth
import OneWayActions.Votes.QuotientLemma
import OneWayActions.Models.QueryProtocols

/-!
# One trial

This is Lemma 5.5: given the history, Eve is wrong at most about four times as often as the parties disagree.

Consider the array that has the true strings of everything that Eve *or the parties* have seen. By the quotient lemma, it is
a fresh table for the quotient on which the protocol runs just as it really did. So the attack finds the key on that array.
Eve's program has the array without the parties' entries, but the attack rarely stumbles on the difference.
-/

noncomputable section
namespace OneWayActions.Hashing
open Cryptography Classical

/-- An eavesdropper who is prepared for the given protocol. -/
structure Plan (H : Hashing) (C : Type) [Finite C] [Nonempty C] extends H.Eve where
  protocol : QueryProtocol H.Query Answer C
  cost : ∀ c, (protocol.play c).CostsAtMost Query.size q
  inside : ∀ c, StaysIn (protocol.play c) arena
  /-- She can mention every string that the parties meet. -/
  listed : ∀ c (F : Table H.Query), F.Valid → ∀ y ∈ History.strings ((protocol.play c).trace (oracle F)), mention y ∈ arena
  /-- Her hashes predict the parties' votes. -/
  predict : (H.Position → H.Position) → H.Rule
  predicts : H.Predicts predict s q (1 / r)
  /-- Her attack breaks the protocol in every quotient whose unknown encodings are sparse. -/
  breaks : ∀ (h : H.History) π U G₀, density U ≤ 1 / (16 * (Q + 1) ^ 2) →
    ((redraw U G₀).ex fun G => (protocol.outcome (h.override (quotient π (predict π) G))).pr fun o =>
      (attack h π (redraw U G₀) o.transcript).run G.reply ≠ o.key bob) ≤
    ((redraw U G₀).ex fun G => protocol.error (h.override (quotient π (predict π) G))) + 1 / 100

namespace Plan
variable {H : Hashing} {C : Type} [Finite C] [Nonempty C] (P : H.Plan C) (h : H.History) (F : Table H.Query) (c : Party → C)

/-- The result of the real run with the coins `c`. -/
def real : Outcome := (P.protocol.play c).run (oracle F)

/-- The result with the same coins in the quotient by `π` that has the table `Γ`. -/
def inQuotient (π : H.Position → H.Position) (Γ : Table H.Query) : Outcome :=
  (P.protocol.play c).run (h.override (quotient π (P.predict π) Γ))

/-- The entries that the parties use, the paper's `𝓑`. -/
def used : Finset H.Query := P.arena.filter (· ∈ History.known ((P.protocol.play c).trace (oracle F)) F)

/-- All that has been asked once Eve has finished `j` stages. -/
def seen (j : ℕ) : H.History := h ++ ((P.protocol.play c).bind fun o => P.learn h o.transcript j).trace (oracle F)

/-- The attack is wrong in the quotient by `π` that has the table `Γ`. -/
def AttackFails (π : H.Position → H.Position) (Γ : Table H.Query) : Prop :=
  Set.InjOn (Query.map π) (h.known F) ∧
    (P.attack h π ((redraw P.arena blank).map (h.array P.arena π F)) (P.inQuotient h c π Γ).transcript).run Γ.reply ≠
      (P.inQuotient h c π Γ).key bob

/-- The event `E` holds for the array of all that has been seen, if that array repeats the real run. -/
def IfRepeats (j : ℕ) (E : (H.Position → H.Position) → Table H.Query → Prop) (v : H.Voter) : Prop :=
  Set.InjOn (Query.map v.1) ((P.seen h F c j).known F) →
    P.inQuotient h c v.1 ((P.seen h F c j).array P.arena v.1 F v.2) = P.real F c →
      E v.1 ((P.seen h F c j).array P.arena v.1 F v.2)

/-- After `j` stages, the attack of the voter `v` guesses a made-up encoding. -/
def HasLuck (t : List Bool) (j : ℕ) (v : H.Voter) : Prop :=
  let sim := P.simulation h t (P.history h t F j) F v
  Set.InjOn (Query.map v.1) ((P.history h t F j).known F) ∧
    Lucky ((P.history h t F j).madeUp P.arena v.1 F) sim.table sim.lookups

/-- The probability that Eve is wrong, over the number of her stages. -/
def failure : ℝ :=
  (unif (Fin P.J)).pr fun j => (P.guess h (P.real F c).transcript j).run (oracle F) ≠ (P.real F c).key bob

/-- `h` is a history that can precede a trial. -/
structure Before : Prop where
  ready : h.Ready F P.q P.Q P.B
  bounds : P.Bounds h P.historyLength

variable {P h F c} {F₀ : Table H.Query}

/-- What has been seen is what Eve knows, together with what the parties know. -/
theorem known_seen (j : ℕ) : (P.seen h F c j).known F =
    (P.history h (P.real F c).transcript F j).known F ∪ History.known ((P.protocol.play c).trace (oracle F)) F := by
  simp only [seen, real, Eve.history_eq, QueryAlg.trace_bind, History.known_append]
  rw [Set.union_assoc, Set.union_comm (History.known ((P.protocol.play c).trace (oracle F)) F)]

/-- The parties use few entries: one for each string that they meet, and one for each vote. -/
theorem card_used_le (proper : F.Proper) : (P.used F c).card ≤ 4 * P.q := by
  let strings := History.strings ((P.protocol.play c).trace (oracle F))
  let queries := ((P.protocol.play c).asked (oracle F)).toFinset
  have fewStrings : strings.card ≤ 3 * P.q := (card_strings_trace_le _ F).trans ((costsAtMost_weight (P.cost c)).sum_le _)
  have fewQueries : queries.card ≤ P.q := (List.toFinset_card_le _).trans (length_asked_le (P.cost c))
  have sub : P.used F c ⊆ strings.image (fun y => (decode F y).elim (mention y) .encode) ∪ queries := by
    rintro (z | w) mem <;> have known := (Finset.mem_filter.1 mem).2
    · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨_, known, by rw [(decode_eq_some proper).2 rfl, Option.elim_some]⟩)
    · exact Finset.mem_union_right _ (List.mem_toFinset.2 (QueryAlg.mem_trace.1 (Exists.choose_spec known)).1)
  calc (P.used F c).card
      ≤ strings.card + queries.card :=
        (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right Finset.card_image_le _))
    _ ≤ 4 * P.q := by omega

namespace Before

/-! ## Eve's history stays within its bounds -/

theorem bounds_history (before : P.Before h F) (t : List Bool) {j : ℕ} (lt : j < P.J) :
    ∃ n < P.totalLength, P.Bounds (P.history h t F j) n :=
  ⟨_, Nat.add_lt_add_left (Nat.lt_add_right _ (Nat.mul_lt_mul_of_pos_right lt (by omega))) _,
    before.bounds.history before.ready.proper.valid t j⟩

theorem fits (before : P.Before h F) (t : List Bool) (j : ℕ) (lt : j < P.J) : P.Fits (P.history h t F j) := by
  obtain ⟨n, short, bounds⟩ := before.bounds_history t lt
  exact bounds.fits short

theorem ready_history (before : P.Before h F) (t : List Bool) {j : ℕ} (lt : j < P.J) :
    (P.history h t F j).Ready F P.q P.Q P.B := by
  obtain ⟨n, short, bounds⟩ := before.bounds_history t lt
  refine ⟨before.ready.proper, ?_, fun z small le => Eve.strings_subset_history j (before.ready.small z small le),
    bounds.card_le.trans ((Nat.mul_le_mul_right _ short.le).trans P.enough.strings_le)⟩
  simpa [Eve.history_eq] using before.ready.agrees

/-- The queries of the parties and of Eve take few lookups in all. -/
theorem sum_weight_le (before : P.Before h F₀) (valid : F.Valid) {j : ℕ} (le : j ≤ P.J) :
    ((((P.protocol.play c).bind fun o => P.learn h o.transcript j).asked (oracle F)).map Query.weight).sum ≤ P.B := by
  have stages := Nat.mul_le_mul_right (1 + 2 * P.κ) le
  have bounds : P.Bounds (P.seen h F c j) P.totalLength := by
    rw [seen, QueryAlg.trace_bind]
    refine ((Eve.history_eq j ▸ before.bounds.history valid _ j).insert valid (P.cost c) (P.inside c)).mono ?_
    rw [Parameters.totalLength, Parameters.trialLength]
    omega
  refine (List.sum_le_length_nsmul _ (P.totalLength * P.growth) ?_).trans ((Nat.mul_le_mul_right _ ?_).trans P.enough.light)
  · exact List.forall_mem_map.2 fun i mem =>
      bounds.weight_le (i, oracle F i) (List.mem_append_right _ (QueryAlg.mem_trace.2 ⟨mem, rfl⟩))
  · rw [List.length_map, QueryAlg.asked_bind, List.length_append, Nat.add_comm]
    exact Nat.add_le_add ((Eve.length_asked_learn_le j).trans stages) (length_asked_le (P.cost c))

/-! ## Step (1): from Eve's array to the full array -/

/-- Unless two hashes collide, a voter runs the right attack on the array of Eve's history. -/
theorem simulation_eq (before : P.Before h F) {t : List Bool} {j : ℕ} (lt : j < P.J) {π : H.Position → H.Position}
    (length : ∀ z, H.length (π z) = H.length z) (inj : Set.InjOn (Query.map π) ((P.history h t F j).known F))
    (G : Table H.Query) : P.simulation h t (P.history h t F j) F (π, G) =
      ⟨P.attack h π ((redraw P.arena blank).map (h.array P.arena π F)) t, (P.history h t F j).array P.arena π F G⟩ := by
  have ready := before.ready_history t lt
  have sub : h.known F ⊆ (P.history h t F j).known F := by
    rw [Eve.history_eq, History.known_append]
    exact Set.subset_union_left
  simp only [Eve.simulation, Eve.simulate, History.fill_eq_array ready.proper ready.agrees P.isArena length inj,
    History.fill_eq_array ready.proper before.ready.agrees P.isArena length (inj.mono sub)]

/-- Few voters have luck. -/
theorem pr_hasLuck_le (before : P.Before h F) (t : List Bool) {j : ℕ} (lt : j < P.J) :
    P.voters.pr (P.HasLuck h F t j) ≤ 0.01 := by
  rw [Eve.voters, Law.pr_prod]
  refine Law.ex_le_const_support _ fun π mem => ?_
  by_cases inj : Set.InjOn (Query.map π) ((P.history h t F j).known F)
  · have length := H.length_hash _ π mem
    have rare := (before.ready_history t lt).pr_lucky_array_le P.isArena length inj
      (P.atMost h π ((redraw P.arena blank).map (h.array P.arena π F)) t)
    refine le_trans (Law.pr_mono _ fun G lucky => ?_) (rare.trans P.enough.luck)
    simpa only [before.simulation_eq lt length inj, Simulation.lookups] using lucky.2
  · exact (Law.pr_eq_zero _ fun _ lucky => inj lucky.1).trans_le (by norm_num)

/-- Few voters stumble, after a random number of stages. -/
theorem ex_pr_stumbles_le (before : P.Before h F) (t : List Bool) :
    ((unif (Fin P.J)).ex fun j => P.voters.pr (P.Stumbles h t F (P.used F c) j)) ≤ 0.02 := by
  refine (Eve.ex_pr_stumbles_le (before.fits t) (used := P.used F c) (Finset.filter_subset _ _) ?_).trans
    (le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) P.enough.stumble)
  · rintro _ mem ⟨z, rfl⟩
    exact P.listed c F before.ready.proper.valid _ (Finset.mem_filter.1 mem).2
  · exact_mod_cast card_used_le before.ready.proper

/-- If any other voter is wrong, then the attack is wrong on the full array too. -/
theorem attackFails_of_wrong (before : P.Before h F) {j : ℕ} (lt : j < P.J) {t : List Bool}
    (real : (P.real F c).transcript = t) {v : H.Voter} (mem : v ∈ P.voters.support)
    (wrong : (P.simulation h t (P.history h t F j) F v).output ≠ (P.real F c).key bob)
    (steady : ¬P.Stumbles h t F (P.used F c) j v) (unlucky : ¬P.HasLuck h F t j v) :
    P.IfRepeats h F c j (P.AttackFails h F c) v := by
  obtain ⟨π, G⟩ := v
  intro inj repeats
  have length : ∀ z, H.length (π z) = H.length z := Eve.length_hash mem
  have known := known_seen (P := P) (h := h) (F := F) (c := c) j
  rw [real] at known
  have sub : (P.history h t F j).known F ⊆ (P.seen h F c j).known F := known ▸ Set.subset_union_left
  simp only [Eve.Stumbles, HasLuck, before.simulation_eq lt length (inj.mono sub), Simulation.output, Simulation.lookups]
    at wrong steady unlucky
  refine ⟨inj.mono (by rw [seen, History.known_append]; exact Set.subset_union_left), ?_⟩
  rwa [repeats, real, History.run_array_eq P.isArena length sub inj _ ?_ fun lucky => unlucky ⟨inj.mono sub, lucky⟩]
  exact fun i inside seen lacks touches =>
    steady ⟨i, Finset.mem_filter.2 ⟨inside, (known.subset seen).resolve_left lacks⟩, lacks, touches⟩

/-- So, for a fixed table, Eve is wrong at most about four times as often as the attack on the full array. -/
theorem failure_le (before : P.Before h F) : P.failure h F c ≤
    4 * (((unif (Fin P.J)).ex fun j => P.voters.pr (P.IfRepeats h F c j (P.AttackFails h F c))) + 0.03) := by
  obtain ⟨t, real⟩ : ∃ t, (P.real F c).transcript = t := ⟨_, rfl⟩
  let wrong (j : Fin P.J) := P.voters.pr fun v => (P.simulation h t (P.history h t F j) F v).output ≠ (P.real F c).key bob
  -- Markov's inequality, for the final vote.
  have markov : P.failure h F c ≤ (unif (Fin P.J)).ex wrong / (1 / 4) := by
    rw [failure, real]
    exact (Law.pr_mono _ fun j : Fin P.J => Eve.quarter_le_of_guess_ne (before.fits t j j.2)).trans
      (Law.pr_ge_le _ (fun _ => Law.pr_nonneg _ _) (by norm_num))
  have causes (j : Fin P.J) : wrong j ≤
      P.voters.pr (P.IfRepeats h F c j (P.AttackFails h F c)) + P.voters.pr (P.Stumbles h t F (P.used F c) j) + 0.01 := by
    refine le_trans (Law.pr_mono_support _ fun v mem wrong => ?_)
      ((Law.pr_or_le _ _ _).trans (add_le_add (Law.pr_or_le _ _ _) (before.pr_hasLuck_le t j.2)))
    exact or_iff_not_imp_right.2 fun unlucky => or_iff_not_imp_right.2 fun steady =>
      before.attackFails_of_wrong j.2 real mem wrong steady unlucky
  have mean := (unif (Fin P.J)).ex_mono causes
  rw [Law.ex_add, Law.ex_add, Law.ex_const] at mean
  linarith [before.ex_pr_stumbles_le (c := c) t]

/-! ## Steps (2) and (3): the full array repeats the real run, and is as good as fresh -/

/-- This is the quotient lemma, for the parties followed by Eve. -/
theorem ex_pr_ifRepeats_le (before : P.Before h F₀) {j : ℕ} (le : j ≤ P.J)
    (E : (H.Position → H.Position) → Table H.Query → Prop) :
    ((h.given P.arena F₀).ex fun F => P.voters.pr (P.IfRepeats h F c j E)) ≤
      (P.voters.pr fun v => E v.1 (h.array P.arena v.1 F₀ v.2)) + 0.01 :=
  (quotient_lemma P.predicts (Nat.zero_lt_of_lt P.enough.q_lt_s) (by positivity) P.isArena before.ready (P.cost c)
    (P.inside c) (fun o => P.learn h o.transcript j) (fun _ proper _ => before.sum_weight_le proper.valid le) E).trans
    (add_le_add le_rfl P.enough.quotient)

/-- So Eve is wrong at most about four times as often as the attack in a fresh quotient. -/
theorem ex_failure_le_quotient (before : P.Before h F₀) : ((h.given P.arena F₀).ex fun F => P.failure h F c) ≤
    4 * ((P.voters.pr fun v => P.AttackFails h F₀ c v.1 (h.array P.arena v.1 F₀ v.2)) + 0.01 + 0.03) :=
  calc ((h.given P.arena F₀).ex fun F => P.failure h F c)
      ≤ (h.given P.arena F₀).ex fun F =>
          4 * (((unif (Fin P.J)).ex fun j => P.voters.pr (P.IfRepeats h F c j (P.AttackFails h F₀ c))) + 0.03) := by
        refine Law.ex_mono_support _ fun F mem => ?_
        obtain ⟨proper, same, -⟩ := History.of_mem_given before.ready.proper before.ready.agrees mem
        have fails : P.AttackFails h F c = P.AttackFails h F₀ c := by
          funext π Γ
          simp only [AttackFails, same.known_eq, same.array_eq]
        exact fails ▸ failure_le ⟨before.ready.of_same proper same, before.bounds⟩
    _ ≤ _ := by
        rw [Law.ex_const_mul, Law.ex_add, Law.ex_const, Law.ex_comm]
        gcongr 4 * (?_ + _)
        exact Law.ex_le_const _ fun j => before.ex_pr_ifRepeats_le j.2.le _

/-! ## Step (4): the quotient oracle -/

/-- In a fresh quotient the attack is wrong about as rarely as the parties disagree. -/
theorem ex_pr_attackFails_le (before : P.Before h F₀) :
    ((unif (Party → C)).ex fun c => P.voters.pr fun v => P.AttackFails h F₀ c v.1 (h.array P.arena v.1 F₀ v.2)) ≤
      (P.voters.ex fun v => P.protocol.error (h.override (quotient v.1 (P.predict v.1) (h.array P.arena v.1 F₀ v.2)))) +
        1 / 100 := by
  refine (Law.ex_comm _ _ _).trans_le ?_
  rw [Eve.voters, Law.ex_prod, Law.ex_prod, ← Law.ex_const (H.voters P.s) (1 / 100), ← Law.ex_add]
  refine Law.ex_mono_support _ fun π mem => ?_
  by_cases inj : Set.InjOn (Query.map π) (h.known F₀)
  · have breaks := P.breaks h π (h.madeUp P.arena π F₀) (h.array P.arena π F₀ blank)
      (density_le (before.ready.small_notMem_madeUp P.isArena (H.length_hash _ π mem) inj))
    rw [← History.redraw_map_array] at breaks
    exact le_trans (Law.ex_mono (redraw P.arena blank) fun _ => (unif (Party → C)).pr_mono fun _ => And.right) breaks
  · exact (Law.ex_le_const _ fun _ => (Law.pr_eq_zero _ fun _ fails => inj fails.1).le).trans
      (add_nonneg (Law.ex_nonneg _ _ fun _ => Law.pr_nonneg _ _) (by norm_num))

/-- And there they disagree about as rarely as they really do. -/
theorem ex_error_quotient_le (before : P.Before h F₀) :
    (P.voters.ex fun v => P.protocol.error (h.override (quotient v.1 (P.predict v.1) (h.array P.arena v.1 F₀ v.2)))) ≤
      ((h.given P.arena F₀).ex fun F => P.protocol.error (oracle F)) + 0.01 := by
  let Agree (o : Outcome) := o.key alice = o.key bob
  have each (c : Party → C) : (P.voters.pr fun v => ¬Agree (P.inQuotient h c v.1 (h.array P.arena v.1 F₀ v.2))) ≤
      ((h.given P.arena F₀).pr fun F => ¬Agree (P.real F c)) + 0.01 := by
    have agree : ((h.given P.arena F₀).pr fun F => Agree (P.real F c)) ≤
        (h.given P.arena F₀).ex fun F => P.voters.pr (P.IfRepeats h F c 0 fun π Γ => Agree (P.inQuotient h c π Γ)) :=
      Law.pr_le_ex _ (fun _ => Law.pr_nonneg _ _) fun F agree =>
        (Law.pr_eq_one _ fun _ _ repeats => (congrArg Agree repeats).mpr agree).ge
    rw [Law.pr_not, Law.pr_not]
    linarith [agree.trans (before.ex_pr_ifRepeats_le (Nat.zero_le _) _)]
  have all := (unif (Party → C)).ex_mono each
  rw [Law.ex_add, Law.ex_const] at all
  exact (Law.ex_comm _ _ _).trans_le (all.trans_eq (congrArg (· + 0.01) (Law.ex_comm _ _ _)))

/-- **Lemma 5.5.** Given the history, Eve is wrong at most about four times as often as the parties disagree. -/
theorem ex_failure_le (before : P.Before h F₀) :
    ((h.given P.arena F₀).ex fun F => (unif (Party → C)).ex (P.failure h F)) ≤
      4 * (((h.given P.arena F₀).ex fun F => P.protocol.error (oracle F)) + 0.06) := by
  rw [Law.ex_comm]
  refine (Law.ex_mono _ fun _ => before.ex_failure_le_quotient).trans ?_
  simp only [Law.ex_const_mul, Law.ex_add, Law.ex_const]
  linarith [before.ex_pr_attackFails_le, before.ex_error_quotient_le]

end Before
end Plan
end OneWayActions.Hashing
