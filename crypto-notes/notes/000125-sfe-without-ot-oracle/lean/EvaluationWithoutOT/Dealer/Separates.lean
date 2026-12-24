import EvaluationWithoutOT.Dealer.Analysis

/-!
# The product property for one session (Lemma 9.1)

A party without a private key of the session knows only what is public. Otherwise each party has one key. All that it
then knows beyond the public record is its own backup bits, and the referee has made these independent of the other's.
-/

noncomputable section
namespace EvaluationWithoutOT.Dealer

variable {d : Dealer} {x y : Session} {k l : ℕ} {st st' : Status} {a b : Dealings Request (Option Reply)} {j : Role}

/-! ## What is public in a refereed session -/

variable (d) in
/-- The public has seen the same tags and the same leaks in the two sessions, which are at the position `k`. -/
structure SameClock (l k : ℕ) (st : Status) (x y : Session) : Prop where
  position : d.position st.opened y = k
  tags : ∀ i < k, x (.tag i) = y (.tag i)
  leaks : d.SameLeaks l (d.next k) x y

/-- The public knows the tags and the leaks so far, the record of Lemma 8.3, and after a leak all the backup bits. -/
theorem lookAlike_iff (hl : l ≤ d.levels) (refereed : Refereed st) (hk : d.position st.opened x = k) :
    d.LookAlike l st x y ↔ d.SameClock l k st x y ∧ d.SameRecord (d.stage l (d.next k)) x y ∧
      (d.Leaked l (d.next k) x → AgreeBelow (d.W + 1) (backup x) (backup y)) := by
  have half := stage_div_two hl (d.next k)
  refine (observeWith_eq_iff hk).trans ⟨fun ⟨position, reply, ahead, said⟩ => ?_, fun ⟨clock, record, all⟩ => ?_⟩
  · rw [refereed.unknown, reach_empty] at reply
    obtain ⟨past, all, time, leaks⟩ := revealed_eq_iff.1 (ahead refereed)
    exact ⟨⟨position, (reply_eq_iff.1 reply).1, leaks⟩, ⟨by rwa [half], by rwa [half], said refereed⟩, all⟩
  · have ahead := revealed_eq_iff.2 ⟨half ▸ record.past, all, half ▸ record.time, clock.leaks⟩
    refine ⟨clock.position, ?_, fun _ => ahead, fun _ => record.said⟩
    rw [refereed.unknown, reach_empty, reply_eq_iff]
    exact ⟨clock.tags, fun _ h => h.elim,
      revealed_mono ahead le_rfl (by have := d.position_le st.opened x; unfold next; omega)⟩

/-- This knowledge only grows. -/
theorem LookAlike.earlier (h : d.LookAlike l st x y) (refereed : Refereed st) (before : st'.Before st) :
    d.LookAlike l st' x y := by
  obtain ⟨same, reply, ahead, said⟩ := (observeWith_eq_iff rfl).1 h
  have unknown : st'.known = ∅ := Set.subset_empty_iff.1 (refereed.unknown ▸ before.known)
  have le := d.position_mono before.opened x
  have next_le : d.next (d.position st'.opened x) ≤ d.next (d.position st.opened x) := by unfold next; omega
  rw [refereed.unknown, reach_empty] at reply
  exact (observeWith_eq_iff rfl).2
    { position := (position_congr le (same ▸ d.position_mono before.opened y) (reply_eq_iff.1 reply).1).symm
      reply := by rw [unknown, reach_empty]; exact reply_mono reply le_rfl le_rfl le
      ahead := fun _ => revealed_mono (ahead refereed) le_rfl (by omega)
      said := fun _ => statements_eq_iff.2 fun m hm =>
        statements_eq_iff.1 (said refereed) m (Nat.lt_of_lt_of_le hm (stage_mono next_le)) }

/-- The holder of one key knows only what is public, its own backup bits, and the next tag if that is its own. -/
theorem LookAlike.explains (h : d.LookAlike l st x y) (refereed : Refereed st) (possible : (d.analysis l).Possible st a)
    (one : (!j) ∉ a.has) (hk : d.position st.opened x = k) (own : ∀ v ≤ d.phase (d.next k), backup x j v = backup y j v)
    (tag : turn k = j → x (.tag k) = y (.tag k)) : (d.analysis l).Explains a x → (d.analysis l).Explains a y := by
  obtain ⟨same, reply, ahead, -⟩ := (observeWith_eq_iff hk).1 h
  rw [refereed.unknown, reach_empty] at reply
  have only {j'} (h : j' ∈ a.has) : j' = j := by cases j <;> cases j' <;> first | rfl | exact absurd h one
  have succ : d.reach a.has k ≤ k + 1 := reach_le_succ one
  have le : d.reach a.has k ≤ d.next k := Nat.le_min.2 ⟨succ, reach_le_length _ (hk ▸ d.position_le ..)⟩
  refine explains_congr possible hk same (reply_eq_iff.2 ⟨fun i hi => ?_,
    fun j' hj v hv => (only hj).symm ▸ own v (hv.trans (d.phase_mono le)),
    revealed_mono (ahead refereed) le_rfl (by omega)⟩)
  by_cases lt : i < k
  · exact (reply_eq_iff.1 reply).1 i lt
  · obtain rfl : i = k := by omega
    exact tag (only (by_contra fun stop => Nat.not_le.2 hi (reach_le le_rfl stop)))

/-! ## The backup bits are uniform given what is public -/

/-- The tags and the leaks are independent of the dealer's secrets and of the referee. -/
theorem pr_clock_and_record (t i v : ℕ) (z : Bits) :
    (d.service.sessionLaw.pr fun y =>
        (d.SameClock l k st x y ∧ y (.tag k) = t) ∧ d.SameRecord i x y ∧ AgreeBelow v (backup y) z) =
      (d.service.sessionLaw.pr fun y => d.SameClock l k st x y ∧ y (.tag k) = t) *
        d.service.sessionLaw.pr fun y => d.SameRecord i x y ∧ AgreeBelow v (backup y) z := by
  let T : Set Addr := {a | (∃ i, a = .tag i) ∨ ∃ l e, a = .leak l e}
  have clock {y y' : Session} (same : ∀ a ∈ T, y a = y' a) (h : d.SameClock l k st x y ∧ y (.tag k) = t) :
      d.SameClock l k st x y' ∧ y' (.tag k) = t :=
    have tag (i) := same (.tag i) (.inl ⟨i, rfl⟩)
    ⟨⟨(position_congr (d.position_le ..) (d.position_le ..) fun i _ => tag i).symm.trans h.1.position,
      fun i hi => (h.1.tags i hi).trans (tag i),
      fun l hl e he => same (.leak l e) (.inr ⟨l, e, rfl⟩) ▸ h.1.leaks l hl e he⟩, (tag k).symm.trans h.2⟩
  have record {y y' : Session} (same : ∀ a ∉ T, y a = y' a) : d.SameRecord i x y ∧ AgreeBelow v (backup y) z →
      d.SameRecord i x y' ∧ AgreeBelow v (backup y') z := fun ⟨h, agree⟩ =>
    have secrets (a : Addr) (ha : a.Secret) := same a (by rintro (⟨_, rfl⟩ | ⟨_, _, rfl⟩) <;> exact ha)
    have said := d.speaks_congr secrets fun _ _ => same _ (by simp [T])
    have bits := backup_congr secrets
    ⟨⟨secrets .time trivial ▸ h.time, bits ▸ h.past, said ▸ bits ▸ h.said⟩, bits ▸ agree⟩
  exact d.indep.pr_and (T := T) (fun y y' e => propext ⟨clock e, clock fun a ha => (e a ha).symm⟩)
    fun y y' e => propext ⟨record e, record fun a ha => (e a ha).symm⟩

/-- So Lemma 8.3(a) also holds given all that is public, and the next tag. -/
theorem pr_lookAlike_bits {z : Bits} (hl : l ≤ d.levels) (refereed : Refereed st) (hk : d.position st.opened x = k)
    (possible : ∀ j, ∃ y, d.LookAlike l st x y ∧ z j = backup y j) (t : ℕ) :
    (d.service.sessionLaw.pr fun y =>
      d.LookAlike l st x y ∧ y (.tag k) = t ∧ AgreeBelow (d.phase (d.next k) + 1) (backup y) z) =
    d.service.sessionLaw.pr fun y =>
      d.LookAlike l st x y ∧ y (.tag k) = t ∧ AgreeBelow (d.phase (d.next k) + 1) (backup y) (backup x) := by
  have phase : d.phase (d.next k) ≤ d.W := phase_le next_le
  simp only [lookAlike_iff hl refereed hk] at possible ⊢
  by_cases leaked : d.Leaked l (d.next k) x
  · -- After a leak, only the true bits are possible.
    have agree : AgreeBelow (d.phase (d.next k) + 1) (backup x) z := fun j => by
      obtain ⟨y, ⟨-, -, all⟩, e⟩ := possible j
      exact e ▸ (all leaked).mono (Nat.succ_le_succ phase) j
    exact Law.pr_congr _ fun y => and_congr_right' (and_congr_right' ⟨(·.trans agree.symm), (·.trans agree)⟩)
  have regroup (clock record all tag bits : Prop) :
      (clock ∧ record ∧ (d.Leaked l (d.next k) x → all)) ∧ tag ∧ bits ↔ (clock ∧ tag) ∧ record ∧ bits := by
    simp only [leaked, false_imp_iff, and_true, and_and_and_comm]
  simp only [regroup]
  rw [pr_clock_and_record, pr_clock_and_record, ← dealt_stage hl, d.pr_sameRecord ((stage_le hl _).trans (by omega))
    fun j => (possible j).imp fun y ⟨⟨_, record, _⟩, e⟩ => ⟨record, e⟩]

/-! ## The parties' answers are independent -/

/-- The main case: the first party has the key whose turn it is, and the second party has the other key. -/
theorem separates_split (hl : l ≤ d.levels) (refereed : Refereed st) (ha : (d.analysis l).Possible st a)
    (hb : (d.analysis l).Possible st b) (hk : d.position st.opened x = k) (oneA : (!turn k) ∉ a.has)
    (oneB : turn k ∉ b.has) :
    IndepOn d.service.sessionLaw (d.LookAlike l st x) ((d.analysis l).Explains a) ((d.analysis l).Explains b) := by
  obtain ⟨own, own_eq⟩ : ∃ own : Role → Session → List Bool, ∀ j y y',
      own j y = own j y' ↔ ∀ v ≤ d.phase (d.next k), backup y j v = backup y' j v :=
    ⟨fun j y => (List.range (d.phase (d.next k) + 1)).map (backup y j), fun j y y' => by simp [Nat.lt_succ_iff]⟩
  have position {y} (h : d.LookAlike l st x y) := ((observeWith_eq_iff hk).1 h).position
  -- The first party knows the next tag and its own bits, and the second party knows its own bits.
  refine .of_equally_likely (fun y => (y (.tag k), own (turn k) y)) (own !turn k)
    (fun t => d.service.sessionLaw.pr fun y =>
      d.LookAlike l st x y ∧ y (.tag k) = t.1 ∧ AgreeBelow (d.phase (d.next k) + 1) (backup y) (backup x))
    (fun y₁ y₂ h₁ h₂ => ?_)
    (fun y y' h h' e => LookAlike.explains (h.symm.trans h') refereed ha oneA (position h)
      ((own_eq ..).1 (Prod.mk.inj e).2) fun _ => (Prod.mk.inj e).1)
    fun y y' h h' e => LookAlike.explains (j := !turn k) (h.symm.trans h') refereed hb (by rwa [Bool.not_not])
      (position h) ((own_eq ..).1 e) (by simp)
  -- The first party's bits from `y₁`, together with the second party's from `y₂`, are as likely as the bits of `x`.
  refine Eq.trans (Law.pr_congr _ fun y => ?_) (pr_lookAlike_bits
    (z := fun j => backup (if j = turn k then y₁ else y₂) j) hl refereed hk
    (fun j => ⟨if j = turn k then y₁ else y₂, by split_ifs <;> assumption, rfl⟩) _)
  simp only [Prod.mk.injEq, own_eq, and_assoc, AgreeBelow, Nat.lt_succ_iff, Bool.forall_bool]
  refine and_congr_right' (and_congr_right' ?_)
  cases turn k <;> simp [and_comm]

/-- **Lemma 9.1, for one session.** -/
theorem separates (hl : l ≤ d.levels) {ν : Law Session} (fresh : st.known ≠ Set.univ → ν = d.service.sessionLaw) :
    (d.analysis l).Separates ν st := by
  intro a b ha hb disjoint _ split P isPublic same
  change IndepOn ν P ((d.analysis l).Explains a) ((d.analysis l).Explains b)
  by_cases empty : ∀ x, ¬P x
  · exact .of_constant (c := True) fun x hx => absurd hx (empty x)
  obtain ⟨x, hx⟩ := not_forall_not.1 empty
  -- A party without a private key learns only what is public.
  have constant {a} (ha : (d.analysis l).Possible st a) (e : a.has = st.known) (y) (hy : P y) :
      (d.analysis l).Explains a y ↔ (d.analysis l).Explains a x := by
    obtain ⟨position, reply, -⟩ := (observeWith_eq_iff rfl).1 (same x y hx hy)
    rw [← e] at reply
    exact ⟨explains_congr ha position rfl reply.symm, explains_congr ha rfl position reply⟩
  by_cases publicA : a.has = st.known
  · exact .of_constant (constant ha publicA)
  by_cases publicB : b.has = st.known
  · exact .symm (.of_constant (constant hb publicB))
  -- Otherwise each party has just one key, Eve has none, and the session has a referee.
  obtain ⟨j, hasA, hiddenA⟩ := Set.not_subset.1 fun h => publicA (Set.Subset.antisymm h ha.known)
  obtain ⟨j', hasB, hiddenB⟩ := Set.not_subset.1 fun h => publicB (Set.Subset.antisymm h hb.known)
  have notB : j ∉ b.has := fun h => hiddenA (disjoint ⟨hasA, h⟩)
  have notA : j' ∉ a.has := fun h => hiddenB (disjoint ⟨h, hasB⟩)
  obtain rfl : j' = !j := Bool.eq_not.2 fun e => notB (e ▸ hasB)
  have refereed : Refereed st := ⟨split publicA publicB, Set.subset_empty_iff.1 fun i h => by
    cases i <;> cases j <;> first | exact hiddenA h | exact hiddenB h⟩
  obtain rfl := fresh fun e => hiddenA (e ▸ trivial)
  rw [show P = d.LookAlike l st x from funext fun y =>
    propext ⟨same x y hx, fun h => isPublic x y hx fun _ before => h.earlier refereed before⟩]
  obtain turn | turn := Bool.eq_or_eq_not (turn (d.position st.opened x)) j
  · exact separates_split hl refereed ha hb rfl (turn ▸ notA) (turn ▸ notB)
  · exact (separates_split hl refereed hb ha rfl (by rwa [turn, Bool.not_not]) (by rwa [turn])).symm

theorem sound {t : ℕ} (hl : l ≤ d.levels) (short : d.length ≤ t) : (d.analysis l).Sound d.service t where
  stem_prefix := List.prefix_refl
  word_short _ := (List.length_take_le ..).trans short
  obtained_short _ := (List.length_take_le ..).trans short
  faithful := d.faithful l
  separates _ _ _ := separates hl

end EvaluationWithoutOT.Dealer
