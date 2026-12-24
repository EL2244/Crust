import EvaluationWithoutOT.Dealer.Analysis
import EvaluationWithoutOT.Learner.Queries

/-!
# Imitating the referee of one session (Sections 3.2 and 9.4)

An attacker has a *hint*, a set of words whose longest valid member tells her roughly where the exchange of tags
stopped. The bits of all but the last two phases have been published by then, so there she tosses the referee's coins
herself. In the last two phases he is nearly always silent. She makes him speak only if a leak, of a level that the
parties cannot afford, has shown her the bits. One leak serves for all four of these steps.
-/

noncomputable section
namespace EvaluationWithoutOT.Dealer
open Finset

variable (d : Dealer) {x y : Session} {l e p : ℕ} {st : Status} {hint : Set Word}

/-! ## The imitation has the right law -/

/-- The referee's steps in the phases `p - 1` and `p`. -/
def Recent (p m : ℕ) : Prop := m < 2 * p ∧ 2 * p ≤ m + 4
  deriving Decidable

/-- He is less likely to speak in these steps than a leak is to have occurred. -/
theorem pr_recent_le (p : ℕ) (z : Bits) :
    (d.service.sessionLaw.pr fun x => (d.decisions z x).filter (Recent p) ≠ ∅) ≤ d.leakProb p := by
  have some {x} (h : (d.decisions z x).filter (Recent p) ≠ ∅) : ∃ m ∈ d.decisions z x, m < 2 * p ∧ 2 * p ≤ m + 4 :=
    (nonempty_iff_ne_empty.2 h).imp fun _ => mem_filter.1
  unfold leakProb
  split_ifs with zero
  · exact (Law.pr_eq_zero _ fun x h => by obtain ⟨m, -, h⟩ := some h; omega).le
  refine le_min (Law.pr_le_one ..) ?_
  by_cases late : d.W ≤ p
  · exact (Law.pr_le_one ..).trans (by rw [Nat.sub_eq_zero_of_le late]; norm_num)
  calc _ ≤ d.service.sessionLaw.pr fun x => ∃ i ∈ range 4, 2 * p - 1 - i ∈ d.decisions z x := by
        refine Law.pr_mono _ fun x h => ?_
        obtain ⟨m, hm, h⟩ := some h
        exact ⟨2 * p - 1 - m, mem_range.2 (by omega), by rwa [show 2 * p - 1 - (2 * p - 1 - m) = m by omega]⟩
    _ ≤ (range 4).card * (128 / (d.W - p + 1 : ℕ)) := Law.pr_exists_mem_le_card_mul _ _ fun i _ => by
        rw [d.pr_mem_decisions (by omega)]
        exact d.one_sub_silence_le (Nat.succ_pos _) (by omega) z
    _ = _ := by rw [card_range]; push_cast; ring

/-- Given the bits, his recent decisions are independent of the others. -/
theorem ex_decisions (p : ℕ) (z : Bits) (φ : Finset ℕ → ℝ) :
    (d.service.sessionLaw.ex fun x => φ (d.decisions z x)) = d.service.sessionLaw.ex fun x =>
      d.service.sessionLaw.ex fun y =>
        φ ((d.decisions z x).filter (¬Recent p ·) ∪ (d.decisions z y).filter (Recent p)) := by
  have part (R : ℕ → Prop) [DecidablePred R] {T : Set Addr} (h : ∀ m s, R m → .referee m s ∈ T) :
      DependsOn (fun x => (d.decisions z x).filter R) T := fun x y e => Finset.ext fun m => by
    simp only [mem_filter, mem_decisions]
    exact and_congr_left fun hm => by rw [e _ (h m _ hm)]
  have whole (s : Finset ℕ) : s.filter (¬Recent p ·) ∪ s.filter (Recent p) = s := by
    rw [union_comm, filter_union_filter_not_eq]
  simpa only [whole] using d.indep.ex_split
    (part (¬Recent p ·) (T := {a | ∃ m s, a = .referee m s ∧ ¬Recent p m}) fun m s h => ⟨m, s, rfl, h⟩)
    (part (Recent p) fun m s h => by simpa using h) fun a b => φ (a ∪ b)

/-- The attacker's coins for one session. -/
structure Coins where
  /-- Her own copy of the referee's cells. -/
  referee : Session
  /-- For each phase and each pattern of bits, the recent steps in which she makes him speak after a leak. -/
  afterLeak : ℕ × Finset (Role × ℕ) → Finset ℕ

instance : Inhabited Coins := ⟨fun _ => 0, fun _ => ∅⟩

open Classical in
/-- The steps in which the imitated referee speaks, if the exchange stopped near the phase `p` and the bits are `z`. -/
def imitate (c : Coins) (p : ℕ) (z : Bits) (leaked : Prop) : Finset ℕ :=
  (d.decisions z c.referee).filter (¬Recent p ·) ∪ if leaked then c.afterLeak (p, pattern (d.W + 1) z) else ∅

theorem ex_imitate (c : Coins) (p : ℕ) (z : Bits) (φ : Finset ℕ → ℝ) :
    (d.leakLaw.ex fun V => φ (d.imitate c p z (V ≤ p))) =
      d.leakProb p * φ ((d.decisions z c.referee).filter (¬Recent p ·) ∪ c.afterLeak (p, pattern (d.W + 1) z)) +
        (1 - d.leakProb p) * φ ((d.decisions z c.referee).filter (¬Recent p ·) ∪ ∅) := by
  rw [← pr_leakLaw, ← Law.ex_ite]
  refine Law.ex_congr _ fun V => ?_
  by_cases h : V ≤ p
  · rw [imitate, ite_eq_left h, ite_eq_left h]
  · rw [imitate, ite_eq_right h, ite_eq_right h]

/-- **A rare leak cancels a faint correlation.** Over the attacker's coins and the time `V` of one leak, the imitation
has exactly the referee's law. -/
theorem exists_coins : ∃ coins : Law Coins, ∀ p ≤ d.W + 1, ∀ z (φ : Finset ℕ → ℝ),
    (d.leakLaw.ex fun V => coins.ex fun c => φ (d.imitate c p z (V ≤ p))) =
      d.service.sessionLaw.ex fun x => φ (d.decisions z x) := by
  -- The recent decisions are a mixture of silence and of a law `ν`, whose weight is the probability of a leak.
  choose ν mixture using fun c : ℕ × Finset (Role × ℕ) => exists_mixture
    (d.service.sessionLaw.map fun x => (d.decisions (fun j v => (j, v) ∈ c.2) x).filter (Recent c.1)) ∅
    (p := d.leakProb c.1) (by rw [Law.pr_map]; exact d.pr_recent_le ..)
  -- After a leak she draws from `ν`.
  obtain ⟨table, -, entry⟩ := exists_indepCells (range (d.W + 2) ×ˢ (univ ×ˢ range (d.W + 1)).powerset) ν
  refine ⟨d.service.sessionLaw.bind fun x => table.map (Coins.mk x), fun p hp z φ => ?_⟩
  specialize entry (p, pattern (d.W + 1) z) (mem_product.2 ⟨mem_range.2 (Nat.lt_succ_of_le hp), d.pattern_mem le_rfl z⟩)
  rw [d.ex_decisions p, Law.ex_comm, Law.ex_bind]
  refine Law.ex_congr _ fun x => ?_
  specialize mixture (p, pattern (d.W + 1) z) fun b => φ ((d.decisions z x).filter (¬Recent p ·) ∪ b)
  simp only [← entry, Law.ex_map, d.decisions_congr (agreeBelow_pattern _ z)] at mixture
  simp only [← mixture, Law.ex_map, ex_imitate, Law.ex_add, Law.ex_const_mul, Law.ex_const]

/-- The law of the attacker's coins. -/
def coinLaw : Law Coins := d.exists_coins.choose

/-! ## The attacker can carry it out -/

/-- The imitated referee of the session `x`, given a hint and with the leak `e` of the level after `l`. -/
def imitated (l e : ℕ) (c : Coins) (hint : Set Word) (x : Session) : Finset ℕ :=
  d.imitate c (d.phase (d.position hint x + 3)) (backup x) (x (.leak l e) ≤ d.phase (d.position hint x + 3))

open Classical in
/-- The attacker's observation. It is the public knowledge with the imitated referee, provided that the leak exists and
that the hint is at most two tags behind the opened words. -/
def replayed (l e : ℕ) (c : Coins) (hint : Set Word) (st : Status) (x : Session) : Observation :=
  if Refereed st → l < d.levels ∧ e < d.groups ∧ d.position st.opened x ≤ d.position hint x + 2 then
    d.observeWith l (d.imitated l e c hint x) st x
  else default

variable {d}

/-- His statements, up to three tags past the hint, are determined by what the next level reveals at the hint. -/
theorem statements_imitated {h k : ℕ} (c : Coins) (hl : l ≤ d.levels) (he : e < d.groups) (hx : d.position hint x = h)
    (hy : d.position hint y = h) (same : d.revealed (l + 1) h x = d.revealed (l + 1) h y) (hk : k ≤ d.length)
    (adequate : k ≤ h + 3) :
    statements (d.imitated l e c hint x) (d.stage l k) (backup x) =
      statements (d.imitated l e c hint y) (d.stage l k) (backup y) := by
  obtain ⟨past, all, -, leaks⟩ := revealed_eq_iff.1 same
  have sameLeak := leaks l (Nat.lt_succ_self l) e he
  have leakSeen : d.phase (h + 3) ≤ d.horizon (l + 1) h := d.phase_mono (by omega)
  refine statements_eq_iff.2 fun m hm => ?_
  replace hm := hm.trans_le (stage_le hl k)
  rw [imitated, imitated, hx, hy, imitate, imitate]
  by_cases leaked : x (.leak l e) ≤ d.phase (h + 3)
  · -- After a leak she knows all the bits.
    have agree := all ⟨l, Nat.lt_succ_self l, e, he, by omega⟩
    rw [ite_eq_left leaked, ite_eq_left (by omega), d.decisions_congr agree, pattern_eq_iff.2 agree]
    exact ⟨.rfl, fun _ => agree.mono (by have := phase_le hk; unfold dealt; omega)⟩
  · -- Otherwise he speaks only in old steps, whose bits have been published.
    have published : d.phase (h + 3) ≤ d.published (l + 1) h + 1 := d.phase_le_succ (by omega)
    have near := d.phase_mono adequate
    have agree (old : ¬Recent (d.phase (h + 3)) m) : AgreeBelow (dealt (m + 1)) (backup x) (backup y) :=
      past.mono (by unfold Recent at old; unfold dealt; omega)
    rw [ite_eq_right leaked, ite_eq_right (by omega), union_empty, union_empty, mem_filter, mem_filter]
    exact ⟨and_congr_left fun old => d.mem_decisions_congr (agree old), fun h => agree h.2⟩

/-- By presenting every word of a set one finds the longest valid one, and gets the reply to it. -/
theorem position_of_serve {J : Set Role} {words : Set Word}
    (h : ∀ w, w = [] ∨ w ∈ words → d.serve J ⟨l, w⟩ x = d.serve J ⟨l, w⟩ y) : d.position words y = d.position words x ∧
      d.reply J (min l d.levels) (d.reach J (d.position words x)) x =
        d.reply J (min l d.levels) (d.reach J (d.position words x)) y := by
  have half {x y} (h : ∀ w, w = [] ∨ w ∈ words → d.serve J ⟨l, w⟩ x = d.serve J ⟨l, w⟩ y) :
      d.position words x ≤ d.position words y ∧ d.reply J (min l d.levels) (d.reach J (d.position words x)) x =
        d.reply J (min l d.levels) (d.reach J (d.position words x)) y := by
    have e := h (tags x (d.position words x)) ((em (d.position words x = 0)).imp (fun e => by rw [e]; rfl) position_mem)
    rw [serve, serve, ite_eq_left (valid_tags (d.position_le ..))] at e
    split_ifs at e with valid
    exact ⟨position_le_position le_rfl (tags_eq_iff.1 (by simpa using valid.2)), by simpa using e⟩
  exact ⟨Nat.le_antisymm (half fun w hw => (h w hw).symm).1 (half h).1, (half h).2⟩

/-- Her observation is determined by the answers of the next level to the opened words and to those of the hint. -/
theorem replayed_congr (c : Coins) (hl : l ≤ d.levels)
    (h : ∀ w, w = [] ∨ w ∈ st.opened ∨ w ∈ hint → d.serve st.known ⟨l + 1, w⟩ x = d.serve st.known ⟨l + 1, w⟩ y) :
    d.replayed l e c hint st x = d.replayed l e c hint st y := by
  obtain ⟨position, reply⟩ := position_of_serve (words := st.opened) fun w hw => h w (hw.imp_right .inl)
  obtain ⟨hintPosition, hintReply⟩ := position_of_serve (words := hint) fun w hw => h w (hw.imp_right .inr)
  rw [replayed, replayed, position, hintPosition]
  split_ifs with adequate
  swap
  · rfl
  refine (observeWith_eq_iff rfl).2
    ⟨position, reply_mono reply le_rfl (by omega) le_rfl, fun refereed => ?_, fun refereed => ?_⟩
  all_goals
    obtain ⟨spare, he, near⟩ := adequate refereed
    rw [refereed.unknown, reach_empty, Nat.min_eq_left spare] at reply hintReply
  · exact revealed_mono (revealed_of_reply reply) (Nat.le_succ l) (by unfold next; omega)
  · exact statements_imitated c hl he rfl hintPosition (revealed_of_reply hintReply) next_le (by unfold next; omega)

/-- **Lemma 9.5(b), for one session.** If the opened words and the hint are few, and she can afford the next level, then
she can make her observation. -/
theorem observable_replayed (c : Coins) (hl : l ≤ d.levels) {n : ℕ}
    (few : Few {w | w = [] ∨ w ∈ st.opened ∨ w ∈ hint} n) (price : ∀ l' ≤ l + 1, d.base ^ l' ≤ n) :
    Observable d.service st.known n (d.replayed l e c hint st) := by
  obtain ⟨F, card, words⟩ := few.exists_finset
  -- She presents these words, and her observation is a function of the answers.
  have asks : Queryable {r | d.service.price r ≤ n} _ fun O : Request → Option Reply => F.toList.map (O ⟨l + 1, ·⟩) :=
    .list _ fun w _ => .query (price _ (Nat.min_le_left ..))
  have factors : (d.replayed l e c hint st).FactorsThrough fun x => F.toList.map (d.serve st.known ⟨l + 1, ·⟩ x) :=
    fun x y same => replayed_congr c hl fun w hw => List.map_inj_left.1 same w (mem_toList.2 (words.subset hw))
  obtain ⟨f, hf⟩ := (Function.factorsThrough_iff _).1 factors
  exact ⟨_, (asks.map f).of_le (by simpa using card), fun x => (congrFun hf x).symm⟩

end EvaluationWithoutOT.Dealer
