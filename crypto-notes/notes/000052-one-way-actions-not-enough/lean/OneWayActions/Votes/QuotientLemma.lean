import OneWayActions.Votes.Arrays
import OneWayActions.Background.Conditioning
import Shared.Cryptography.Ideal.Feistel

/-!
# A small algorithm cannot tell the oracle from its quotient

This is Lemma 5.3, the one fact from which both halves of the theorem follow. The paper couples the two oracles by lazy
sampling. Here the real run comes first, and the table of the quotient is then pasted together from what was seen. In that
form (`quotient_lemma`) the lemma also serves for steps (2) and (3) of Lemma 5.5. The bad events are the paper's. The form
that is easiest to read, a bound on a statistical distance, is `close_to_quotient` at the end.

Throughout, the algorithm `M` has cost `q`, and the hash function is one for queries of size `s`, which calls each vote wrong
with probability `ε`. The history has at most `B` strings, which include the small tables `H.small Q`.
-/

noncomputable section
namespace OneWayActions.Hashing
open Cryptography Classical

variable {H : Hashing} {α β : Type} {predict : (H.Position → H.Position) → H.Rule} {s q Q B : ℕ} {ε : ℝ}
  {V : Finset H.Query} {h h' : H.History} {F₀ F : Table H.Query} {M : H.Alg α}

theorem Query.injOn_map {π : H.Position → H.Position} {K : Set H.Query} (inj : Set.InjOn π {z | .encode z ∈ K}) :
    Set.InjOn (Query.map π) K := by
  rintro (z | w) mem (z' | w') mem' eq
  case encode.encode => exact congrArg _ (inj mem mem' (Query.encode.inj eq))
  all_goals simp_all [Query.map]

/-- **(Collision).** The positions that have been seen are few, so their hashes are distinct. -/
theorem pr_collision_le (proper : F.Proper) (few : h.strings.card ≤ B) (pos : 0 < s) :
    ((H.voters s).pr fun π => ¬Set.InjOn (Query.map π) (h.known F)) ≤ B * B * (1 / (2 * s ^ 2)) := by
  have inj := encode_injective_of_proper proper
  let seen := h.strings.preimage _ inj.injOn
  have card : seen.card ≤ B := (Finset.card_le_card_of_injOn _ (fun _ => Finset.mem_preimage.1) inj.injOn).trans few
  have pairs : seen.card.choose 2 ≤ B * B := (Nat.choose_le_pow _ 2).trans ((sq _).trans_le (Nat.mul_self_le_mul_self card))
  calc _ ≤ (H.voters s).pr fun π => ¬Set.InjOn π seen :=
        Law.pr_mono _ fun π => mt fun distinct => Query.injOn_map (distinct.mono fun _ known => Finset.mem_preimage.2 known)
    _ ≤ seen.card.choose 2 * (1 / (2 * s ^ 2)) := pr_not_injOn_le _ seen id fun z _ z' _ => H.separates s pos z z'
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast pairs) (by positivity)

variable (predict) in
/-- The hash function `π` calls the vote `w` wrong, when its inputs have the positions `p` and its random string is `τ`. -/
def Miscalls (π : H.Position → H.Position) (w : H.Ballot) (p : H.Decoded) (τ : List Bool) : Prop :=
  predict π w (fun y => (p y).map π) τ ≠ (w.winners p τ).image (Sum.map id π)

variable (predict) in
/-- `π` miscalls one of the votes in `U` that `M` asks for. -/
def MiscallsSome (U : Finset H.Query) (M : H.Alg α) (F : Table H.Query) (π : H.Position → H.Position) : Prop :=
  ∃ w, .vote w ∈ U ∧ .vote w ∈ M.asked (oracle F) ∧ Miscalls predict π w (w.positions F) (F (.vote w))

/-- Fix the encodings, and draw only thresholds. A threshold is fresh when its vote is first asked for, and the run does not
depend on `π`. So each vote is called right as often as if it had been fixed in advance. -/
theorem pr_miscallsSome_le_of_thresholds (predicts : H.Predicts predict s q ε) (nonneg : 0 ≤ ε) {U : Finset H.Query}
    (thresholds : ∀ z, .encode z ∉ U) (small : ∀ i ∈ U, i.size ≤ q) (valid : F₀.Valid)
    (cost : M.CostsAtMost Query.size q) :
    ((redraw U F₀).ex fun F => (H.voters s).pr (MiscallsSome predict U M F)) ≤ 3 * q * ε := by
  -- The probability that the vote `i` is miscalled, if its random string is `τ`.
  let risk (i : H.Query) (τ : List Bool) :=
    (H.voters s).pr fun π => ∃ w, i = .vote w ∧ Miscalls predict π w (w.positions F₀) τ
  have low : ∀ i ∈ U, (randomString (width i)).ex (risk i) ≤ ε := by
    rintro (z | w) mem
    · exact absurd mem (thresholds z)
    simp only [risk, Query.vote.injEq, exists_eq_left']
    exact predicts.right w (small _ mem) _ fun _ _ => w.length_positions_le valid
  calc _ ≤ (redraw U F₀).ex fun F => ∑ i ∈ U with .read i ∈ (byLookups M).asked F.reply, risk i (F i) := by
        refine Law.ex_mono_support _ fun F mem => le_trans (Law.pr_mono _ ?_) (Law.pr_exists_mem_le _ _ _)
        rintro π ⟨w, fresh, asked, wrong⟩
        have same : w.positions F = w.positions F₀ :=
          w.positions_congr fun y _ z => by rw [(mem_support_redraw.1 mem).2 _ (thresholds z)]
        exact ⟨.vote w, Finset.mem_filter.2 ⟨fresh, mem_asked_byLookups.2 ⟨_, asked, .inl rfl⟩⟩, w, rfl, same ▸ wrong⟩
    _ ≤ (3 * q : ℕ) * ε :=
        ex_sum_read_le U F₀ (atMost_byLookups cost) risk nonneg low (by rintro _ τ ⟨z, rfl⟩; simp [risk])
    _ = 3 * q * ε := by push_cast; rfl

/-- **(Approximation) and (Threshold).** Few votes are miscalled. To see this, draw the encodings first. -/
theorem pr_miscallsSome_le (predicts : H.Predicts predict s q ε) (nonneg : 0 ≤ ε) {U : Finset H.Query}
    (small : ∀ i ∈ U, i.size ≤ q) (valid : F₀.Valid) (cost : M.CostsAtMost Query.size q) :
    ((redraw U F₀).ex fun F => (H.voters s).pr (MiscallsSome predict U M F)) ≤ 3 * q * ε := by
  let votes := U.filter fun i => ¬IsEncoding i
  have stages : redraw U F₀ = (redraw U F₀).bind (redraw votes) := by
    rw [redraw_bind_redraw, Finset.union_eq_left.2 (Finset.filter_subset _ _)]
  have same : MiscallsSome predict U M = MiscallsSome predict votes M := by
    funext F π
    simp [MiscallsSome, votes, IsEncoding]
  rw [stages, same, Law.ex_bind]
  exact Law.ex_le_const_support _ fun F₁ mem => pr_miscallsSome_le_of_thresholds predicts nonneg
    (by simp [votes, IsEncoding]) (fun i vote => small i (Finset.mem_filter.1 vote).1) (valid.redraw mem) cost

/-- If none of the bad events happens, the quotient gives the true answer to every query of the run. -/
theorem History.Clean.run_eq {π : H.Position → H.Position} {G : Table H.Query} (clean : h'.Clean V π F G q)
    (agrees : Agrees (oracle F) h) (inside : StaysIn M V) (included : M.trace (oracle F) ⊆ h')
    (right : ¬MiscallsSome predict (h.unknown V F₀) M F π) :
    M.run (h.override (quotient π (predict π) (h'.array V π F G))) = M.run (oracle F) := by
  refine QueryAlg.run_congr fun i asked => ?_
  have inside := inside F clean.proper.valid i asked
  unfold History.override
  split_ifs with old
  · exact (agrees _ old.choose_spec.2).symm
  refine clean.quotient_eq inside (included (QueryAlg.mem_trace.2 ⟨asked, rfl⟩)) ?_
  rintro w rfl
  have new : .vote w ∈ h.unknown V F₀ := History.mem_unknown.2 ⟨inside, fun ⟨a, mem⟩ => old ⟨a, by simp [IsEncoding], mem⟩⟩
  exact not_not.1 fun wrong => right ⟨w, new, asked, wrong⟩

/-- **The quotient repeats the real run,** if its table is the array of a history `h'` that includes this run. -/
theorem pr_not_repeats_le (pos : 0 < s) (arena : IsArena V q) (ready : h'.Ready F q Q B) (agrees : Agrees (oracle F) h)
    (inside : StaysIn M V) (included : M.trace (oracle F) ⊆ h') :
    ((H.voters s).ex fun π => (redraw V blank).pr fun G => ¬(Set.InjOn (Query.map π) (h'.known F) ∧
      M.run (h.override (quotient π (predict π) (h'.array V π F G))) = M.run (oracle F))) ≤
    B * (1 / (16 * (Q + 1) ^ 2)) +
      (B * B * (1 / (2 * s ^ 2)) + (H.voters s).pr (MiscallsSome predict (h.unknown V F₀) M F)) := by
  refine le_trans ?_ (add_le_add le_rfl ((Law.pr_or_le _ _ _).trans
    (add_le_add (pr_collision_le ready.proper ready.card_le pos) le_rfl)))
  refine ex_le_add_pr_of_support _ (by positivity) (fun _ => Law.pr_le_one _ _) fun π voter good => ?_
  obtain ⟨injective, right⟩ := not_or.1 good
  rw [not_not] at injective
  -- All that can still go wrong is that a made-up encoding has been seen.
  refine le_trans (Law.pr_mono_support _ fun G mem => not_imp_comm.1 fun unseen => ⟨injective, ?_⟩)
    ((pr_exists_encoding_mem_le (U := h'.madeUp V π F) (Finset.filter_subset _ _) blank h'.strings).trans
      (card_mul_density_le ready.card_le (ready.small_notMem_madeUp arena (H.length_hash s π voter) injective)))
  have clean : h'.Clean V π F G q :=
    ⟨ready.proper, valid_blank.redraw mem, arena, injective, fun u madeUp seen => unseen ⟨_, madeUp, ⟨u, rfl⟩, seen⟩⟩
  exact clean.run_eq agrees inside included right

/-- **The array is as good as fresh.** Pasting in a whole run, and not just the history, makes no event likelier, unless the
run guesses an encoding. That is the event (Guess). -/
theorem pr_array_le (arena : IsArena V q) (ready : h.Ready F₀ q Q B)
    (light : ∀ F : Table H.Query, F.Proper → Agrees (oracle F) h → ((M.asked (oracle F)).map Query.weight).sum ≤ B)
    {π : H.Position → H.Position} (length : ∀ z, H.length (π z) = H.length z) (E : Table H.Query → Prop) :
    ((redraw (h.unknown V F₀) F₀).ex fun F => (redraw V blank).pr fun G => (F.Proper ∧ h.Same F₀ F) ∧
      Set.InjOn (Query.map π) ((h ++ M.trace (oracle F)).known F) ∧ E ((h ++ M.trace (oracle F)).array V π F G)) ≤
    ((redraw V blank).pr fun G => E (h.array V π F₀ G)) + B * (1 / (16 * (Q + 1) ^ 2)) := by
  have luck := (pr_lucky_le (h.unknown V F₀) F₀ (byLookups M) B).trans
    (card_mul_density_le le_rfl (ready.small_notMem arena))
  have pasting := pr_paste_le (π := Query.map π) (fun | .encode z => length z | .vote _ => rfl) (h.unknown V F₀)
    (h.madeUp V π F₀) F₀ (h.array V π F₀ blank) (byLookups M) E
  simp only [← History.redraw_map_array, Law.pr_map] at pasting
  refine le_trans (ex_le_ex_add_pr _ (fun _ => Law.pr_le_one _ _) (fun _ => Law.pr_nonneg _ _) fun F _ unlucky => ?_)
    (add_le_add pasting luck)
  -- Without luck, what is new in the history is what the run has read.
  refine Law.pr_mono _ fun G ⟨⟨proper, same⟩, injective, holds⟩ => ?_
  have unlucky := not_and.1 unlucky (length_byLookups_le.trans (light F proper (same.agrees ready.agrees)))
  rw [History.array_append same injective] at holds
  rw [History.known_append, same.known_eq] at injective
  rw [readSet_byLookups proper unlucky]
  refine ⟨unlucky, injective.mono fun _ hi => .inr hi.2, fun i hi => ?_, holds⟩
  obtain ⟨inside, new⟩ := History.mem_unknown.1 hi.1
  exact History.map_mem_madeUp arena length inside fun j old eq => new (injective (.inl old) (.inr hi.2) eq ▸ old)

/-- **Lemma 5.3.** Run `M` and then `N` on the real oracle. Then draw a hash function `π`, and paste everything that has been
seen into a fresh table `G`, to get a table `Γ` for the quotient. Almost always, `π` is injective on what has been seen, and
`M` has the same output in the quotient as it really had. And `Γ` is distributed almost as if only the history had been
pasted. So any event `E` that follows from the first two facts is about as likely as it is in a fresh quotient. -/
theorem quotient_lemma (predicts : H.Predicts predict s q ε) (pos : 0 < s) (nonneg : 0 ≤ ε) (arena : IsArena V q)
    (ready : h.Ready F₀ q Q B) (cost : M.CostsAtMost Query.size q) (inside : StaysIn M V) (N : α → H.Alg β)
    (light : ∀ F : Table H.Query, F.Proper → Agrees (oracle F) h → (((M.bind N).asked (oracle F)).map Query.weight).sum ≤ B)
    (E : (H.Position → H.Position) → Table H.Query → Prop) :
    ((h.given V F₀).ex fun F => (H.voters s).ex fun π => (redraw V blank).pr fun G =>
      let h' : H.History := h ++ (M.bind N).trace (oracle F)
      let Γ := h'.array V π F G
      Set.InjOn (Query.map π) (h'.known F) → M.run (h.override (quotient π (predict π) Γ)) = M.run (oracle F) → E π Γ) ≤
    ((H.voters s).ex fun π => (redraw V blank).pr fun G => E π (h.array V π F₀ G)) +
      (3 * q * ε + 2 * (B / s) ^ 2 + (B + 1) / (Q + 1) ^ 2) := by
  let σ : ℝ := 1 / (16 * (Q + 1) ^ 2)
  let after (F : Table H.Query) : H.History := h ++ (M.bind N).trace (oracle F)
  -- For a given real table, either `E` holds of an array without collisions, or the quotient fails to repeat the run.
  let holds (F : Table H.Query) := (H.voters s).ex fun π => (redraw V blank).pr fun G =>
    (F.Proper ∧ h.Same F₀ F) ∧ Set.InjOn (Query.map π) ((after F).known F) ∧ E π ((after F).array V π F G)
  let differs (F : Table H.Query) : ℝ := (B + B : ℕ) * σ +
    ((B + B : ℕ) * (B + B : ℕ) * (1 / (2 * s ^ 2)) + (H.voters s).pr (MiscallsSome predict (h.unknown V F₀) M F))
  have fresh : (redraw (h.unknown V F₀) F₀).ex holds ≤
      ((H.voters s).ex fun π => (redraw V blank).pr fun G => E π (h.array V π F₀ G)) + B * σ := by
    rw [Law.ex_comm, ← (H.voters s).ex_const (B * σ), ← Law.ex_add]
    exact Law.ex_mono_support _ fun π voter => pr_array_le arena ready light (H.length_hash s π voter) (E π)
  have miscalled := pr_miscallsSome_le predicts nonneg (U := h.unknown V F₀)
    (fun i mem => arena.size_le i (History.mem_unknown.1 mem).1) ready.proper.valid cost
  calc _ ≤ ((redraw (h.unknown V F₀) F₀).ex fun F => holds F + differs F) + (B + 1) * σ := by
        rw [History.given_eq ready.proper]
        refine (ex_cond_le _ _ (fun _ => Law.ex_le_const _ fun _ => Law.pr_le_one _ _) (fun F => ?_) fun F good => ?_).trans
          (add_le_add le_rfl (ready.pr_not_same_le arena))
        · exact add_nonneg (Law.ex_nonneg _ _ fun _ => Law.pr_nonneg _ _)
            (add_nonneg (by positivity) (add_nonneg (by positivity) (Law.pr_nonneg _ _)))
        have agrees := good.2.agrees ready.agrees
        refine le_trans ?_ (add_le_add le_rfl (pr_not_repeats_le pos arena
          ((ready.of_same good.1 good.2).append (light F good.1 agrees)) agrees inside fun e mem => by simp [mem]))
        rw [← Law.ex_add]
        exact Law.ex_mono _ fun π => Law.pr_le_add _ fun G follows =>
          or_not_of_imp fun repeats => ⟨good, repeats.1, follows repeats.1 repeats.2⟩
    _ ≤ _ := by
        have collisions : ((B + B : ℕ) : ℝ) * (B + B : ℕ) * (1 / (2 * s ^ 2)) = 2 * (B / s) ^ 2 := by push_cast; ring
        have guesses : (B + 1 : ℝ) / (Q + 1) ^ 2 = 16 * (B * σ) + 16 * σ := by simp only [σ]; field_simp
        have : 0 ≤ σ := by positivity
        have : 0 ≤ B * σ := by positivity
        simp only [differs, Law.ex_add, Law.ex_const, collisions, guesses]
        push_cast
        linarith

variable (predict) in
/-- The paper's `W(π, h)`: the quotient by `π`, with a random table that agrees with the history. -/
def History.randomQuotient (h : H.History) (V : Finset H.Query) (F₀ : Table H.Query) (π : H.Position → H.Position) :
    Law (H.Query → Answer) :=
  (redraw V blank).map fun G => h.override (quotient π (predict π) (h.array V π F₀ G))

/-- **A small algorithm can hardly tell the oracle from its quotient by a random hash function** (Section 2.3). -/
theorem close_to_quotient (predicts : H.Predicts predict s q ε) (pos : 0 < s) (nonneg : 0 ≤ ε) (arena : IsArena V q)
    (ready : h.Ready F₀ q Q B) (room : 3 * q ≤ B) (cost : M.CostsAtMost Query.size q) (inside : StaysIn M V) :
    Close (3 * q * ε + 2 * (B / s) ^ 2 + (B + 1) / (Q + 1) ^ 2)
      ((h.given V F₀).map fun F => M.run (oracle F))
      (((H.voters s).bind (h.randomQuotient predict V F₀)).map fun O => M.run O) := by
  refine close_of_pr_le fun E => ?_
  have bound := quotient_lemma predicts pos nonneg arena ready cost inside .ret
    (fun F _ _ => by simpa using ((costsAtMost_weight cost).sum_le _).trans room)
    fun π Γ => E (M.run (h.override (quotient π (predict π) Γ)))
  rw [Law.pr_map, Law.pr_eq]
  refine le_trans (Law.ex_mono _ fun F => ?_) bound
  split_ifs with real
  · exact Law.const_le_ex _ fun π => (Law.pr_eq_one _ fun G _ repeats => repeats ▸ real).ge
  · exact Law.ex_nonneg _ _ fun _ => Law.pr_nonneg _ _

end OneWayActions.Hashing
