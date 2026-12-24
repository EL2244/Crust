import OneWayActions.Eve.Programs

/-!
# Eve fetches the entries that the attack needs

If the attack is likely to touch an entry, that entry is popular, and Eve has it after the next stage. Each entry is new in
at most one stage. So after a random number of stages, the attack rarely touches an entry that the parties used and Eve
lacks. This is the second half of step (1) in the proof of Lemma 5.5.
-/

noncomputable section
namespace OneWayActions.Hashing.Eve
open Cryptography Classical

variable {H : Hashing} {E : H.Eve} {h₀ h : H.History} {t : List Bool} {F : Table H.Query}

variable (E h₀ t h F) in
/-- The candidate wins the vote of this stage. -/
def Popular (c : H.Candidate) : Prop :=
  (E.lookupPoll h₀ t h).Elects ((E.lookupPoll h₀ t h).positions F) (F (.vote (E.lookupPoll h₀ t h))) c

/-- Eve gets the encodings of the popular positions. -/
theorem Popular.mem_strings {z : H.Position} (popular : E.Popular h₀ h t F (.inr z)) :
    F (.encode z) ∈ ((E.stage h₀ t h).run (oracle F)).strings :=
  History.mem_strings.2 ⟨.vote (E.lookupPoll h₀ t h), oracle F (.vote (E.lookupPoll h₀ t h)), by simp [stage],
    Finset.mem_union_right _ (mem_encodings_oracle.2 ⟨z, popular, rfl⟩)⟩

/-- And she asks the popular queries. -/
theorem Popular.mem {i : H.Query} (popular : E.Popular h₀ h t F (.inl (E.number i))) (inside : i ∈ E.arena) :
    (i, oracle F i) ∈ (E.stage h₀ t h).run (oracle F) := by
  have named : i ∈ E.named (oracle F (.vote (E.lookupPoll h₀ t h))) :=
    Finset.mem_toList.2 (Finset.mem_filter.2 ⟨inside, Finset.mem_image.2 ⟨_, (Ballot.mem_winners _ _ _).2 popular, rfl⟩⟩)
  simp [stage, named]

/-- A lookup whose candidate is not popular is rarely made. -/
theorem pr_lookup_le (fits : E.Fits h) (sub : h₀.strings ⊆ h.strings) {c : H.Candidate} (unpopular : ¬E.Popular h₀ h t F c)
    (short : ∀ z, c = .inr z → H.length z ≤ E.s) (lookup : (H.Position → H.Position) → Lookup H.Query)
    (votes : ∀ v ∈ E.voters.support, E.candidate (lookup v.1) = c.map id v.1) :
    (E.voters.pr fun v => lookup v.1 ∈ (E.simulation h₀ t h F v).lookups) ≤ 2 / E.κ * (E.K + 1) := by
  let w := E.lookupPoll h₀ t h
  have size : w.size = E.s := fits.size_poll le_rfl
  have small : w.share (w.positions F) c < 2 / E.κ :=
    (not_le.1 fun passes => unpopular ⟨fun z eq => (short z eq).trans size.ge, passes⟩).trans (w.threshold_lt _)
  rw [← div_le_iff₀ (by positivity), Law.pr_eq, ← Law.ex_div_const]
  refine le_trans (le_of_le_of_eq (Law.ex_mono_support _ fun v mem => ?_) (fits.share_poll le_rfl sub c).symm) small.le
  split_ifs with asked
  · obtain ⟨l, lt, eq⟩ := List.getElem_of_mem asked
    have bound : l < E.K + 1 := Nat.lt_succ_of_lt (lt.trans_le ((E.atMost _ _ _ _).length_le _))
    rw [pr_law]
    refine le_trans (by simp [mass_unif]) (Law.mass_le_pr _ (a := ⟨l, bound⟩) ?_)
    simpa [lt, eq] using votes v mem
  · exact (zero_div _).trans_le (Law.pr_nonneg _ _)

/-- The attack rarely reads an entry that Eve still lacks after the stage. -/
theorem pr_reads_le (fits : E.Fits h) (sub : h₀.strings ⊆ h.strings) {i : H.Query} (inside : i ∈ E.arena)
    (unknown : i ∉ ((E.stage h₀ t h).run (oracle F)).known F) :
    (E.voters.pr fun v => .read (i.map v.1) ∈ (E.simulation h₀ t h F v).lookups) ≤ 2 / E.κ * (E.K + 1) := by
  cases i with
  | encode z =>
    have short : H.length z ≤ E.q := E.isArena.size_le _ inside
    exact pr_lookup_le fits sub (c := .inr z) (fun popular => unknown popular.mem_strings)
      (fun _ eq => Sum.inr.inj eq ▸ short.trans E.enough.q_lt_s.le) (fun π => .read (.encode (π z)))
      fun v mem => ite_eq_left ((length_hash mem z).trans_le short)
  | vote w =>
    exact pr_lookup_le fits sub (c := .inl (E.number (.vote w))) (fun popular => unknown ⟨_, popular.mem inside⟩) nofun
      (fun _ => .read (.vote w)) fun _ _ => rfl

/-- It rarely inverts a string that she still lacks. -/
theorem pr_inverts_le (fits : E.Fits h) (sub : h₀.strings ⊆ h.strings) {y : List Bool} (listed : mention y ∈ E.arena)
    (unseen : y ∉ ((E.stage h₀ t h).run (oracle F)).strings) :
    (E.voters.pr fun v => .invert y ∈ (E.simulation h₀ t h F v).lookups) ≤ 2 / E.κ * (E.K + 1) := by
  refine pr_lookup_le fits sub (c := .inl (E.number (mention y))) (fun popular => unseen ?_) nofun (fun _ => .invert y)
    fun _ _ => rfl
  exact History.mem_strings.2 ⟨_, _, popular.mem listed, Finset.mem_union_left _ (Finset.mem_singleton_self _)⟩

/-- So it rarely touches such an entry. -/
theorem pr_touches_le (fits : E.Fits h) (sub : h₀.strings ⊆ h.strings) {i : H.Query}
    (inside : i ∈ E.arena) (listed : IsEncoding i → mention (F i) ∈ E.arena)
    (unknown : i ∉ ((E.stage h₀ t h).run (oracle F)).known F) :
    (E.voters.pr fun v => Touches (E.simulation h₀ t h F v).lookups F v.1 i) ≤ 2 * (2 / E.κ * (E.K + 1)) := by
  rw [two_mul]
  refine (Law.pr_or_le _ _ _).trans (add_le_add (pr_reads_le fits sub inside unknown) ?_)
  cases i with
  | encode z => exact (Law.pr_mono _ fun _ => And.right).trans (pr_inverts_le fits sub (listed ⟨z, rfl⟩) unknown)
  | vote w => exact (Law.pr_eq_zero _ fun _ ⟨⟨_, eq⟩, _⟩ => nomatch eq).trans_le (by positivity)

variable (E h₀ t F) in
/-- After `j` stages, the attack of the voter `v` touches one of the entries `used` that Eve lacks. -/
def Stumbles (used : Finset H.Query) (j : ℕ) (v : H.Voter) : Prop :=
  ∃ i ∈ used, i ∉ (E.history h₀ t F j).known F ∧ Touches (E.simulation h₀ t (E.history h₀ t F j) F v).lookups F v.1 i

/-- **After a random number of stages, the attack rarely stumbles.** -/
theorem ex_pr_stumbles_le (fits : ∀ j < E.J, E.Fits (E.history h₀ t F j)) {used : Finset H.Query} (inside : used ⊆ E.arena)
    (listed : ∀ i ∈ used, IsEncoding i → mention (F i) ∈ E.arena) :
    ((unif (Fin E.J)).ex fun j => E.voters.pr (E.Stumbles h₀ t F used j)) ≤
      used.card * (1 / E.J + 2 * (2 / E.κ * (E.K + 1))) := by
  refine (Law.ex_mono _ fun j => Law.pr_exists_mem_le _ _ _).trans ?_
  rw [Law.ex_sum, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun i mem => ?_
  -- This jumps from 0 to 1 in the stage in which Eve gets the entry.
  let has (j : ℕ) : ℝ := if i ∈ (E.history h₀ t F j).known F then 1 else 0
  have nonneg : (0 : ℝ) ≤ 2 * (2 / E.κ * (E.K + 1)) := by positivity
  calc _ ≤ (unif (Fin E.J)).ex fun j => (has (j + 1) - has j) + 2 * (2 / E.κ * (E.K + 1)) := by
        refine Law.ex_mono _ fun j => ?_
        by_cases old : i ∈ (E.history h₀ t F j).known F
        · have kept : i ∈ (E.history h₀ t F (j + 1)).known F := by
            rw [history_succ, run_stage, History.known_append]
            exact .inl old
          simpa only [has, old, kept, not_true_eq_false, false_and, Law.pr_false, ite_true, sub_self, zero_add] using nonneg
        by_cases new : i ∈ (E.history h₀ t F (j + 1)).known F
        · exact (Law.pr_le_one _ _).trans (by simp only [has, old, new, ite_true, ite_false]; linarith)
        · simpa only [has, old, new, not_false_eq_true, true_and, ite_false, sub_self, zero_add] using
            pr_touches_le (fits j j.2) (strings_subset_history j) (inside mem) (listed i mem) (history_succ _ ▸ new)
    _ ≤ 1 / E.J + 2 * (2 / E.κ * (E.K + 1)) := by
        rw [Law.ex_add, Law.ex_const, ex_unif, Fin.sum_univ_eq_sum_range fun j => has (j + 1) - has j, Finset.sum_range_sub,
          Fintype.card_fin]
        gcongr
        simp only [has]
        split_ifs <;> norm_num

end OneWayActions.Hashing.Eve
