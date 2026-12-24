import QuantumIdealCipher.Simulator.Explore

/-! # Exploring logs the closure

This takes the place of Lemma 12.13. We follow `explore` in two situations at once. In the first the new table is empty,
and every word that the program draws is fresh. In the second the new table holds the closure already, and the program
draws nothing. It writes the same log in both (`explore_runs`). -/

noncomputable section
namespace QuantumIdealCipher.Sim
open Program Complexity Function Closure Submodule
variable {net : Network} {s : ℕ} {V E : Type} [AddCommGroup V] [Module F2 V] {F : Oracle net.roundShape V}
  {K₀ K : Submodule F2 V} {z : Point net.roundShape V} {m : Memory net s V} {log : Fin s → Option (Cycle F)} {j : Fin s}
  {env : E}

/-! ## The memory while the log is written -/

variable (F) in
/-- The cipher's answers for the outer pairs of some slots. -/
def outerAnswers (slot : Slot net s → Option (net.Round V)) (k : (Slot net s × Slot net s) × Fin net.d) : V :=
  (outerPoint (slot k.1.1) (slot k.1.2)).elim 0 (F.cipher.answer · k.2)

/-- The log has no cycle with the number `n` or a later one. -/
def UnusedFrom (n : ℕ) (log : Fin s → Option (Cycle F)) : Prop := ∀ j : Fin s, n ≤ j → log j = none

namespace Memory

/-- The memory with the cycles `log` in its log, when the outer pairs have been checked for the cycles `checked`. -/
def logging (m : Memory net s V) (log checked : Fin s → Option (Cycle F)) : Memory net s V :=
  { m with
    logKey := fun j => (log j).map (·.key)
    logWord := fun j => (log j).elim 0 (·.coordsIn .univ)
    outer := outerAnswers F (rounds m.given checked) }

/-- The same, while the registers for cycle number `j` hold the given key and words. -/
def writing (m : Memory net s V) (log : Fin s → Option (Cycle F)) (j : Fin s) (key : Option net.Key)
    (words : net.Coord → V) : Memory net s V :=
  { m.logging log log with
    logKey := update (m.logging log log).logKey j key
    logWord := update (m.logging log log).logWord j words }

theorem logging_update (Z : Option (Cycle F)) :
    m.logging (update log j Z) log = m.writing log j (Z.map (·.key)) (Z.elim 0 (·.coordsIn .univ)) := by
  simp only [writing, logging]
  congr 1 <;> funext j' <;> by_cases same : j' = j <;> simp [same]

theorem logging_eq_writing (unused : UnusedFrom j log) : m.logging log log = m.writing log j none 0 := by
  have same : update log j none = log := update_eq_self_iff.2 (unused j le_rfl).symm
  exact (congrArg (m.logging · log) same).symm.trans (logging_update none)

theorem varies_writing (key : Option net.Key) : Varies (fun a => (m.writing log j key a).state) (Reg.log j) :=
  { m.logging log log with logKey := update (m.logging log log).logKey j key }.varies_log j

theorem setLogKey_writing (key key' : Option net.Key) (a : net.Coord → V) :
    Control.setLogKey (m.writing log j key a).state.1 (update (Control.logKey (m.writing log j key a).state.1) j key') =
      (m.writing log j key' a).state.1 :=
  congrArg (Control.setLogKey (m.writing log j key a).state.1) (update_idem _ _ _)

/-- The first `n` cycles of the log show the entries that they should. -/
theorem round_eq {n : ℕ} (unused : UnusedFrom n log) (keys : ∀ j : Fin s, j < n → m.logKey j = (log j).map (·.key))
    (words : ∀ j : Fin s, j < n → m.logWord j = (log j).elim 0 (·.coordsIn .univ)) :
    m.round n = rounds m.given log := by
  refine congrArg (Sum.elim m.given) (funext fun k => ?_)
  split_ifs with early
  · rw [keys _ early, words _ early]
    cases log k.1 <;> simp [Cycle.ofCoords_coordsIn]
  · rw [unused _ (not_lt.1 early), Option.map_none]

/-! The search for cycle number `j` does not read the registers of that cycle. -/

theorem round_writing (unused : UnusedFrom j log) (key a) : (m.writing log j key a).round j = rounds m.given log :=
  round_eq (m := m.writing log j key a) unused (fun _ lt => update_of_ne (Fin.ne_of_lt lt) _ _)
    (fun _ lt => update_of_ne (Fin.ne_of_lt lt) _ _)

theorem knownRound_writing (unused : UnusedFrom j log) (key a i) :
    (knownRound j (m.writing log j key a).state.1 i).map (Entry.map (combine (m.writing log j key a).state.2)) =
      rounds m.given log i := by
  rw [map_knownRound, round_writing unused]

theorem knownCipher_writing (unused : UnusedFrom j log) (key a π) :
    (knownCipher j (m.writing log j key a).state.1 π).map (Entry.map (combine (m.writing log j key a).state.2)) =
      ciphers m.given log π := by
  rw [map_knownCipher, round_writing unused, ciphers]
  simp only [writing, logging, outerAnswers]
  cases outerPoint (rounds m.given log π.1) (rounds m.given log π.2) <;> rfl

end Memory

/-! ## Logging one cycle -/

/-- The requested entry has been fetched while the attacker knows `K`. The new table is still empty, or is full
already. -/
structure Fetched (F : Oracle net.roundShape V) (K : Submodule F2 V) (z : Point net.roundShape V) (m : Memory net s V) :
    Prop where
  generic : Generic F
  fg : K.FG
  point : z.In K
  port : ∀ i, m.port i ∈ K
  old : m.old.Holds (ideal F K)
  new : m.new.Holds ∅ ∨ m.new.Holds (ideal F (F.learn K z))
  given : contents m.given = insert (F.entryAt z) (ideal F K)
  reply : m.reply = F.answer z 0
  far : m.far = 0

namespace Fetched

theorem sound (h : Fetched F K z m) : contents m.given ⊆ F.entries :=
  h.given ▸ Set.insert_subset (F.entryAt_mem z) (h.generic.ideal_subset_entries h.fg)

theorem generated_given (h : Fetched F K z m) : generated F (contents m.given) = ideal F (F.learn K z) := by
  rw [h.given, h.generic.ideal_learn h.fg h.point]

/-- While the new table is empty, every word in memory is spanned by `K` and the known entries. -/
theorem word_mem (h : Fetched F K z m) (empty : m.new.Holds ∅) {U : Submodule F2 V}
    (le : K ⊔ spanOf (contents (rounds m.given log)) ⊔ spanOf (contents (ciphers m.given log)) ≤ U) :
    ∀ w, (m.logging log log).state.2 w ∈ U := by
  simp only [sup_le_iff, spanOf_le, contents_rounds, h.given] at le
  obtain ⟨⟨known, inRounds⟩, inCiphers⟩ := le
  refine (m.logging log log).forall_word (fun i => known (h.port i)) ?old ?new ?reply ?log ?outer ?far
  case old => exact Table.word_mem h.old fun w hw => inRounds w (.inl (.inr hw))
  case new => exact Table.word_mem empty fun _ hw => hw.elim
  case reply =>
    have answer := inRounds (F.entryAt z) (.inl (.inl rfl)) (net.roundShape.answered z.back 0)
    rwa [Oracle.entryAt, Point.entry_answered, ← h.reply] at answer
  case log =>
    intro j c
    cases logged : log j with
    | none => simp [Memory.logging, logged]
    | some Z =>
      have inside : Z.In U := Cycle.in_of_rounds fun i => inRounds _ (.inr ⟨Z, ⟨j, logged⟩, i, rfl⟩)
      cases c <;> simp [Memory.logging, logged, Trace.coordsIn, inside.mask, inside.x]
  case outer =>
    intro ⟨π, l⟩
    cases point : outerPoint (rounds m.given log π.1) (rounds m.given log π.2) with
    | none => simp [Memory.logging, outerAnswers, point]
    | some y =>
      have inside := inCiphers (F.cipher.entryAt y) ⟨π, by rw [ciphers, point, Option.map_some]⟩
      simpa [Memory.logging, outerAnswers, point, Oracle.entryAt] using inside (net.cipherShape.answered y.back l)
  case far => simp [Memory.logging, h.far]

/-- What the walks for cycle number `j` see, if the new table holds `B`. -/
theorem surroundings (h : Fetched F K z m) (unused : UnusedFrom j log) {B : Set (net.Round V)} (new : m.new.Holds B)
    (sound : B ⊆ F.entries) {Z : Cycle F} {U : Submodule F2 V} (known : K₀ ≤ U) (mask : Z.mask ∈ U)
    (others : ∀ w, (m.logging log log).state.2 w ∈ U) :
    (available j).Surroundings (Reg.log j) (fun a => (m.writing log j none a).state) Z K₀ U
      (contents (rounds m.given log) ∪ B) := by
  have slots (a) :
      (available j).entry (m.writing log j none a).state = Sum.elim (rounds m.given log) m.new.cell := by
    rw [Memory.entry_available, Memory.round_writing unused]
    rfl
  exact {
    varies := Memory.varies_writing none
    slots a := by rw [slots, slots]
    entries := by
      rw [Slots.entries, slots, ← Table.contents_cell new]
      exact Set.ext fun _ => Sum.exists
    sound := Set.union_subset (fun w ⟨k, hk⟩ => rounds_mem log h.sound k w hk) sound
    known, mask
    others := Memory.logging_eq_writing (m := m) unused ▸ others }

/-- A cycle with a window is completed from the first vertex of that window. -/
theorem complete_runs (h : Fetched F K z m) (hK : K₀ ≤ K) (unused : UnusedFrom j log)
    (logged : contents log ⊆ cycles F (generated F (contents m.given))) {Z : Cycle F} {i : Fin net.r}
    (window : ∀ j : Fin net.r, net.InWindow i j → Z.round j ∈ contents (rounds m.given log)) :
    ((available j).complete (Reg.log j)).Runs F.cipher K₀ (Z.key, i)
      (m.writing log j none (Z.coordsIn {c | i ≤ c ∧ c < i + net.d})).state
      (m.writing log j none (Z.coordsIn .univ)).state := by
  have hasWindow : Z.HasWindow (contents (rounds m.given log)) := ⟨i, window⟩
  obtain empty | full := h.new
  · -- What is missing is fresh.
    have mask := (hasWindow.touches fun _ => in_spanOf).mask
    refine (h.surroundings unused empty (Set.empty_subset _) (hK.trans (le_sup_left.trans le_sup_left))
      (mem_sup_left (mem_sup_right mask)) (h.word_mem empty le_rfl)).complete_runs ?_
    rw [Set.union_empty]
    intro l missing
    obtain ⟨α, fresh⟩ := h.generic.chain_fresh h.fg h.point (h.generated_given ▸ logged)
      (h.given ▸ contents_rounds m.given log) ((asked_ciphers h.sound).mono le_sup_right) hasWindow
      fun complete => missing (complete l)
    exact fresh.drawsFresh window l missing
  · -- Nothing is missing.
    have sound := h.generic.ideal_subset_entries (Oracle.learn_fg (O := F) (z := z) h.fg)
    refine (h.surroundings unused full sound le_top mem_top fun _ => mem_top).complete_runs fun l missing => ?_
    have complete := saturated_generated Z (hasWindow.mono (contents_rounds_subset logged))
    exact (missing (.inr (h.generated_given ▸ complete l))).elim

/-- `logNext` logs the cycle that the search finds. -/
theorem logNext_runs (h : Fetched F K z m) (hK : K₀ ≤ K) (unused : UnusedFrom j log)
    (logged : contents log ⊆ cycles F (generated F (contents m.given))) :
    (logNext j).Runs F.cipher K₀ env (m.logging log log).state
      (m.logging (update log j (next m.given log)) log).state := by
  have search (key a) := Search.find_outcome (O := F.cipher) (K := K₀) (log := Sum.inr)
    (m.knownRound_writing unused key a) (m.knownCipher_writing unused key a)
  rw [Memory.logging_eq_writing unused, Memory.logging_update]
  refine .observe _ (search _ _) ?_ (search _ _)
  cases result : Search.result Sum.inr (rounds m.given log) (ciphers m.given log) with
  | none =>
    rw [next, result]
    exact .when_false (by simp)
  | some guess =>
    obtain ⟨guess, key⟩ := guess
    obtain ⟨Z, chosen, -, rfl, vertex, window⟩ := next_of_some h.sound result
    rw [chosen]
    refine .when_true rfl (.seq ?copyVertex (.seq (.call (h.complete_runs hK unused logged window)) ?writeKey)) rfl
    case copyVertex =>
      refine xorInto_runs (Memory.varies_writing none) _ (fun a c => ?_) fun _ => (zero_add _).symm
      rw [← Cycle.vertex_eq vertex, Option.elim_some, Trace.map_vertex, Candidate.map_trace]
      simp only [Memory.knownRound_writing unused, Memory.knownCipher_writing unused]
    case writeKey => exact .control (Memory.setLogKey_writing ..) (Memory.setLogKey_writing ..) rfl

end Fetched

/-- Checking the pairs with a member on the newest cycle brings the cipher's answers up to date. -/
theorem check_runs (unused : UnusedFrom j log) (Z : Option (Cycle F)) :
    (check (j + 1) (pairsWith j)).Runs F.cipher K₀ env (m.logging (update log j Z) log).state
      (m.logging (update log j Z) (update log j Z)).state := by
  have unused' : UnusedFrom (j + 1) (update log j Z) :=
    fun j' le => (update_of_ne (Fin.ne_of_gt le) _ _).trans (unused j' (by omega))
  refine askAll_runs (m.logging (update log j Z) log).varies_outer (nodup_allOf.filter _)
    (a := outerAnswers F (rounds m.given log)) (b := outerAnswers F (rounds m.given (update log j Z)))
    (fun π => outerPoint (rounds m.given (update log j Z) π.1) (rounds m.given (update log j Z) π.2))
    (fun a π => ?points) fun π l => ?answers
  case points =>
    rw [Memory.map_knownPoint, Memory.round_eq unused' (fun _ _ => rfl) fun _ _ => rfl]
    rfl
  case answers =>
    simp only [pairsWith, List.mem_filter, mem_allOf, true_and, decide_eq_true_eq, outerAnswers]
    split_ifs with new
    · have absent (i) : rounds m.given log (.inr (j, i)) = none := by simp [rounds, unused j le_rfl]
      have unchecked : outerPoint (rounds m.given log π.1) (rounds m.given log π.2) = none := by
        obtain ⟨i, member | member⟩ := new <;> simp [member, absent, outerPoint]
      rw [unchecked, Option.elim_none, zero_add]
    · have same (k : Slot net s) (old : ∀ i, k ≠ .inr (j, i)) :
          rounds m.given (update log j Z) k = rounds m.given log k := by
        obtain _ | ⟨j', i⟩ := k
        exacts [rfl, congrArg (Option.map _) (update_of_ne (fun same : j' = j => old i (by rw [same])) _ _)]
      rw [same π.1 fun i member => new ⟨i, .inl member⟩, same π.2 fun i member => new ⟨i, .inr member⟩, add_zero]

/-! ## The whole exploration -/

variable {port : net.roundShape.Port → V} {old new : Table net.roundShape s V} {request : net.roundShape.Request}

/-- An answer that is not in the simulator's table is uniform. -/
theorem uniform_reply (hF : Generic F) (fg : K.FG) (hK : K₀ ≤ K) (hz : z.In K) (missing : F.entryAt z ∉ ideal F K)
    (others : ∀ w, m.state.2 w ∈ K ⊔ spanOf (ideal F K)) :
    Uniform F.cipher K₀ { m with reply := F.answer z 0 }.state.2 (.reg .reply) := by
  obtain ⟨f, kills, one, hidden⟩ := hF.answer_fresh fg hz missing
  rw [Memory.state_set_reply]
  refine ⟨f, fun v hv => kills (mem_sup_left (hK hv)), fun w => ?_, fun e held => hidden e (Oracle.held_mono ?_ held)⟩
  · by_cases same : w = .reply <;> simp [Form.reg_apply, same, one, LinearMap.mem_ker.1 (kills (others w))]
  · refine sup_le (hK.trans (le_sup_left.trans Oracle.le_learn)) (span_le.2 (Set.range_subset_iff.2 fun w => ?_))
    by_cases same : w = .reply
    · simpa [same] using F.answer_mem_learn 0
    · simpa [same] using F.le_learn (others w)

/-- `fetch` finds the requested answer in the new table `B`. Or that table is empty, and it finds the answer in the
simulator's table or draws it. -/
theorem fetch_runs (hF : Generic F) (fg : K.FG) (hK : K₀ ≤ K) (known : ∀ i, port i ∈ K) {A B : Set (net.Round V)}
    (hA : old.Holds A) (hB : new.Holds B) (sound : A ∪ B ⊆ F.entries)
    (missing : F.entryAt (queryPoint request port) ∉ B → A = ideal F K ∧ B = ∅) :
    fetch.Runs F.cipher K₀ request ({ port, old, new } : Memory net s V).state
      ({ port, old, new, reply := F.answer (queryPoint request port) 0 } : Memory net s V).state := by
  let m : Memory net s V := { port, old, new }
  have entries (reply) : (available 0).entries { m with reply }.state = A ∪ B := by
    rw [Slots.entries, Memory.entry_available, ← Table.contents_cell hA, ← Table.contents_cell hB]
    ext w
    simp [m, Memory.round, Memory.given, contents]
  have slots (reply) : (available 0).entry m.state = (available 0).entry { m with reply }.state := by
    rw [Memory.entry_available, Memory.entry_available]
    rfl
  refine Slots.lookUpOrDraw_runs _ F (z := queryPoint request port)
    (Memory.state_set_reply { m with reply := F.answer (queryPoint request port) 0 } 0) rfl
    (by simp [queryPoint, Point.map]) (by simp [queryPoint, Point.map]) (slots _) (entries _ ▸ sound) fun absent => ?_
  rw [entries] at absent
  obtain ⟨rfl, rfl⟩ := missing (mt Or.inr absent)
  refine uniform_reply (m := m) hF fg hK (fun _ => known _) (mt Or.inl absent) ?_
  exact m.forall_word (P := (· ∈ K ⊔ spanOf (ideal F K))) (fun i => mem_sup_left (known i))
    (Table.word_mem hA fun _ hw p => mem_sup_right (in_spanOf hw p)) (Table.word_mem hB fun _ hw => hw.elim)
    (zero_mem _) (fun _ _ => zero_mem _) (fun _ => zero_mem _) fun _ => zero_mem _

variable (F request port old new) in
/-- The memory once the requested entry has been fetched. -/
def fetched : Memory net s V :=
  { port, old, new, asked := some request, reply := F.answer (queryPoint request port) 0 }

variable (F request port old new) in
/-- The memory at the end of `explore`. -/
def explored : Memory net s V :=
  let m := fetched F port old new request
  m.logging (after s F m.given s) (after s F m.given s)

theorem isFetched (hF : Generic F) (fg : K.FG) (known : ∀ i, port i ∈ K) (hold : old.Holds (ideal F K))
    (hnew : new.Holds ∅ ∨ new.Holds (ideal F (F.learn K (queryPoint request port)))) :
    Fetched F K (queryPoint request port) (fetched F port old new request) := by
  refine ⟨hF, fg, fun _ => known _, known, hold, hnew, ?_, rfl, rfl⟩
  have entry (z : Point net.roundShape V) : z.entry (fun _ => F.answer z 0) = F.entryAt z :=
    congrArg _ (funext fun l => by rw [Subsingleton.elim (α := Fin 1) l 0])
  rw [← Table.contents_cell hold]
  ext w
  simp [fetched, Memory.given, contents, entry, or_comm, eq_comm (a := w)]

/-- **In place of Lemma 12.13.** `explore` ends with the same log whether the new table is empty or holds the closure
already. -/
theorem explore_runs (h : Fetched F K (queryPoint request port) (fetched F port old new request)) (hK : K₀ ≤ K) :
    explore.Runs F.cipher K₀ request ({ port, old, new } : Memory net s V).state
      (explored F port old new request).state := by
  set m := fetched F port old new request
  let log := after s F m.given
  refine .seq (m := { m with asked := none }.state) ?fetch <| .seq (m := m.state) (.control rfl rfl rfl) <|
    .seq ?checkAll (Runs.upTo (fun n => (m.logging (log n) (log n)).state) fun j => ?stage)
  case fetch =>
    have sound := h.generic.ideal_subset_entries h.fg
    obtain empty | full := h.new
    · exact fetch_runs h.generic h.fg hK h.port h.old empty (by simpa using sound) fun _ => ⟨rfl, rfl⟩
    · exact fetch_runs h.generic h.fg hK h.port h.old full
        (Set.union_subset sound (h.generic.ideal_subset_entries (Oracle.learn_fg h.fg)))
        (absurd (entryAt_mem_ideal h.point))
  case checkAll =>
    refine askAll_runs m.varies_outer nodup_allOf (a := 0) (b := outerAnswers F (rounds m.given (log 0)))
      (fun π => outerPoint (rounds m.given (log 0) π.1) (rounds m.given (log 0) π.2)) (fun a π => ?_) ?_
    · rw [Memory.map_knownPoint, Memory.round_eq (log := log 0) (fun _ _ => rfl) (by simp) (by simp)]
      rfl
    · simp [outerAnswers]
  case stage =>
    have unused : UnusedFrom j (log j) := fun _ => after_eq_none
    rw [show log (j + 1) = _ from after_succ j]
    exact (h.logNext_runs hK unused (after_subset h.sound j)).seq (check_runs unused _)

/-- If the log has room for all the complete cycles, the slots then show the whole closure. -/
theorem entries_explored (h : Fetched F K (queryPoint request port) (fetched F port old new request))
    (few : (cycles F (ideal F (F.learn K (queryPoint request port)))).ncard ≤ s) :
    (known s).entries (explored F port old new request).state = ideal F (F.learn K (queryPoint request port)) := by
  have finite := h.generic.ideal_finite (Oracle.learn_fg (O := F) (z := queryPoint request port) h.fg)
  rw [← h.generated_given] at finite few ⊢
  rw [Slots.entries, Memory.entry_known, Memory.round_eq (fun _ => after_eq_none) (fun _ _ => rfl) fun _ _ => rfl]
  exact contents_after h.sound (cycles_finite finite) few

end QuantumIdealCipher.Sim
