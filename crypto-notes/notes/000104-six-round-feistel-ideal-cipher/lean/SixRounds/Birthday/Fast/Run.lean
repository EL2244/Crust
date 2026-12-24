import SixRounds.Birthday.Fast.Agenda

/-!
# The automaton follows the simulator, in `O(m² + q²)` steps

Each step of the automaton either makes the simulator's next move or lowers the potential of the agenda. So it gives the same
answers as the simulator, makes no other queries, and never runs out of time.
-/

noncomputable section
namespace SixRounds.Birthday
open Classical Network Cryptography

variable {r : ℕ} {K Tag W X : Type} {net : Network r K Tag W X} {E : K × Bool × X → X}
  {least : Finset (Job r K X) → Option (Job r K X)} {s : Worker r K Tag W X} {t : Job r K X} {L : ℕ}

/-! ## One step -/

/-- No job before the least one that is awake is ready. -/
theorem PicksFirst.isNext (order : PicksFirst least) {a : Agenda r K Tag W X} {T} (h : a.Complete net E T)
    (absorbed : (net.both T)[a.row]? = none) (found : least a.awake = some t) : net.IsNext E T t :=
  ⟨h.awake t (order.mem found), fun t' before mem ready =>
    order.first found t' (h.awake_of_ready (List.getElem?_eq_none_iff.1 absorbed) mem ready) before⟩

variable (net E L) in
/-- A step makes the simulator's next move, or improves the agenda. -/
def Worker.Advances (s s' : Worker r K Tag W X) : Prop :=
  s' = s.play ((net.advance s.memory).run E) ∨ ∃ a, Agenda.Improves net E L s.memory.1 s.agenda a ∧ s' = s.plan a

theorem Worker.examine_advances (h : s.agenda.Complete net E s.memory.1) (mem : t ∈ s.agenda.awake)
    (next : net.IsNext E s.memory.1 t) {y : X}
    (answer : t.check ∧ net.IsCheck s.memory.1 t.dir t.origin → y = E (queryAt t.dir t.origin)) :
    s.Advances net E L (s.examine net t y) := by
  unfold examine
  split_ifs with short kind check other approaching
  · exact .inr ⟨_, h.wait mem (ite_eq_left rfl) fun _ ready => by have := ready.2; omega, rfl⟩
  · obtain rfl := answer ⟨kind, check⟩
    refine .inr ⟨_, h.wait mem (σ := start ..) (ite_eq_right (by simp)) fun _ ⟨passes, length⟩ => ?_, rfl⟩
    rw [Passes, ite_eq_left kind, partner] at passes
    omega
  · obtain rfl := answer ⟨kind, check⟩
    exact .inl (congrArg _ (next.finish kind ⟨check, by rw [partner]; omega⟩).symm)
  · exact .inr ⟨_, h.drop mem fun _ ready => by simpa [kind, check] using ready.of_append (by omega), rfl⟩
  · exact .inl (congrArg _ (next.approach (by simpa using kind) approaching).symm)
  · exact .inr ⟨_, h.drop mem fun _ ready => by simpa [kind, approaching] using ready.of_append (by omega), rfl⟩

theorem PicksFirst.advances (order : PicksFirst least) (h : s.agenda.Complete net E s.memory.1)
    (small : (net.both s.memory.1).length ≤ L) : s.Advances net E L ((net.automaton least).next E s) ∧
      ((net.automaton least).ask s).toList ⊆ (net.advance s.memory).asked E := by
  simp only [Automaton.next, automaton]
  cases entry : (net.both s.memory.1)[s.agenda.row]? with
  | some e => exact ⟨.inr ⟨_, h.absorb order small entry, rfl⟩, List.nil_subset _⟩
  | none =>
  cases first : least s.agenda.awake with
  | none =>
    exact ⟨.inl (congrArg s.play (run_advance_of_idle fun t mem ready => order.succeeds
      (h.awake_of_ready (List.getElem?_eq_none_iff.1 entry) mem ready) first).symm), List.nil_subset _⟩
  | some t =>
    have next := order.isNext h entry first
    refine ⟨Worker.examine_advances h (order.mem first) next fun check => by simp only [ite_eq_left check]; rfl, ?_⟩
    dsimp only
    split_ifs with check
    exacts [by simpa using next.asked check.1 check.2, List.nil_subset _]

/-! ## One query -/

variable (net E L) in
/-- The table will have at most `size` entries at the end of this cascade, and `spare` steps will be left. -/
structure Worker.OnTime (s : Worker r K Tag W X) (size spare time : ℕ) : Prop where
  complete : s.agenda.Complete net E s.memory.1
  small : s.memory.1.length + r * s.moves ≤ size
  timely : s.agenda.potential net E L s.memory.1 + s.moves + spare ≤ time

theorem Network.length_both (T : List (Entry r Tag W)) : (net.both T).length = 2 * T.length := by simp [both, mul_comm]

variable [Zero W]

theorem PicksFirst.work (order : PicksFirst least) {size spare time : ℕ} (fits : 2 * size ≤ L) {z : Point r Tag W}
    (h : s.OnTime net E L size (spare + 1) time) (query : s.query = some z) :
    ∃ time' s', ((net.automaton least).work time s).run E = (net.answer s'.memory.1 z, time', s') ∧
      s'.memory = (net.cascade s.moves s.memory).run E ∧ s'.capacity = s.capacity ∧ s'.OnTime net E L size spare time' ∧
      ((net.automaton least).work time s).asked E ⊆ (net.cascade s.moves s.memory).asked E := by
  induction time generalizing s with
  | zero => exact absurd h.timely (by omega)
  | succ time ih =>
  obtain ⟨complete, small, timely⟩ := h
  cases moves : s.moves with
  | zero =>
    rw [Automaton.work_of_answer (w := net.answer s.memory.1 z) (by simp [automaton, query, moves])]
    exact ⟨time, s, rfl, rfl, rfl, ⟨complete, small, by omega⟩, List.nil_subset _⟩
  | succ k =>
  have busy : (net.automaton least).answer s = none := by simp [automaton, query, moves]
  rw [Automaton.run_work busy, Automaton.asked_work busy]
  obtain ⟨eq | ⟨a, ⟨complete', lower⟩, eq⟩, asked⟩ := order.advances (L := L) complete (by rw [length_both]; omega) <;> rw [eq]
  · obtain ⟨B, table, few⟩ := advance_appends (net := net) (E := E) s.memory
    have := s.agenda.potential_append net E L s.memory.1 B
    rw [moves, Nat.mul_succ] at small
    obtain ⟨time', s', run, memory, capacity, h', later⟩ := ih (s := s.play ((net.advance s.memory).run E))
      (by constructor <;> simp only [Worker.play, table, moves, List.length_append, Nat.add_sub_cancel]
          exacts [complete.append, by omega, by omega]) query
    rw [show (s.play _).moves = k by simp [Worker.play, moves]] at memory later
    rw [cascade, QueryAlg.run_bind, QueryAlg.asked_bind]
    exact ⟨time', s', run, memory, capacity, h', List.append_subset.2
      ⟨List.subset_append_of_subset_left _ asked, List.subset_append_of_subset_right _ later⟩⟩
  · obtain ⟨time', s', run, memory, capacity, h', later⟩ :=
      ih (s := s.plan a) ⟨complete', small, by dsimp only [Worker.plan]; omega⟩ query
    exact moves ▸ ⟨time', s', run, memory, capacity, h',
      List.append_subset.2 ⟨List.Subset.trans asked (by simp [moves, cascade]), later⟩⟩

/-! ## The whole run -/

/-- A bound on the places of the table, whatever happens. -/
def places (r m q : ℕ) : ℕ := 2 * (r * (r * m) + q)

/-- The number of steps that is enough for `q` queries. -/
def steps (r m q : ℕ) : ℕ := pairCost r * (places r m q * (places r m q + 1) + places r m q) + q * (r * m + 1)

variable [Finite W] {m q : ℕ}

theorem PicksFirst.run (order : PicksFirst least) (μ) {D : QueryAlg (K × Bool × X ⊕ Point r Tag W) (X ⊕ W) Bool}
    {done left time : ℕ} (hD : D.AtMost left) (le : done + left ≤ q) (capacity : s.capacity = r * m)
    (h : s.OnTime net E (places r m q) (r * (r * m) + done) (left * (r * m + 1)) time) :
    ((net.automaton least).simulator μ).run E D (time, s) = (net.simulator m).run E D s.memory ∧
      askedBy ((net.automaton least).simulator μ) E D (time, s) ⊆ askedBy (net.simulator m) E D s.memory := by
  induction D generalizing s done left time with
  | ret _ => exact ⟨rfl, List.nil_subset _⟩
  | ask z D ih =>
  obtain _ | left := left
  · exact hD.elim
  obtain x | z := z
  · exact ih _ ((hD _).mono left.le_succ) le capacity h
  obtain ⟨M, drawn⟩ : ∃ M, (if z ∈ net.points s.memory.1 then s.memory else draw s.memory z) = M := ⟨_, rfl⟩
  obtain ⟨B, table, one⟩ : ∃ B, M.1 = s.memory.1 ++ B ∧ B.length ≤ 1 := by
    subst drawn
    split_ifs
    exacts [⟨[], by simp⟩, ⟨_, rfl, le_rfl⟩]
  have receive : (net.automaton least).receive s z = { s with memory := M, query := some z, moves := r * m - M.1.length } := by
    simp only [automaton, drawn, capacity]
  have step : (net.simulator m).step s.memory z = (net.cascade (r * m - M.1.length) M).bind fun M => .ret (net.answer M.1 z, M) :=
    drawn ▸ rfl
  obtain ⟨time', s', run, memory, capacity', h', asked⟩ := order.work (net := net) (E := E) (L := places r m q)
    (s := (net.automaton least).receive s z) (size := r * (r * m) + (done + 1)) (spare := left * (r * m + 1)) (time := time)
    (by unfold places; omega) (by
      obtain ⟨complete, small, timely⟩ := h
      rw [receive]
      refine ⟨table ▸ complete.append, ?_, ?_⟩ <;> dsimp only
      · have := Nat.le_mul_of_pos_left M.1.length z.1.pos
        have : M.1.length = s.memory.1.length + B.length := by rw [table, List.length_append]
        rw [Nat.mul_sub]
        omega
      · have := table ▸ s.agenda.potential_append net E (places r m q) s.memory.1 B
        rw [Nat.succ_mul] at timely
        omega) rfl
  obtain ⟨same, later⟩ := ih (.inr (net.answer s'.memory.1 z)) (hD _) (by omega) (capacity'.trans capacity) h'
  have run' : ((net.simulator m).step s.memory z).run E = (net.answer s'.memory.1 z, s'.memory) := by
    rw [step, memory, receive]; exact QueryAlg.run_bind ..
  have asked' : ((net.simulator m).step s.memory z).asked E = (net.cascade (r * m - M.1.length) M).asked E := by
    rw [step]; exact QueryAlg.asked_map ..
  simp only [Simulator.run, askedBy, run, run', asked']
  exact ⟨same, List.append_subset.2
    ⟨List.subset_append_of_subset_left _ (by rwa [receive] at asked ⊢), List.subset_append_of_subset_right _ later⟩⟩

/-- **The automaton is as convincing as the simulator,** when it is given that many steps. -/
theorem PicksFirst.convinces (order : PicksFirst least) {C primitive ideal} {qS time : ℕ} {ε : ℝ} (enough : steps r m q ≤ time)
    (h : Convinces (net.simulator m) C primitive ideal q qS ε) :
    Convinces ((net.automaton least).simulator
      (law fun ρ : Fin (r * m + r) → W => (time, { memory := ([], List.ofFn ρ), capacity := r * m }))) C primitive ideal q qS ε :=
  fun D hD b => (h D hD b).trans <| ideal.ex_mono fun E => (unif (Fin (r * m + r) → W)).pr_mono fun ρ ⟨output, few⟩ => by
    have follows := fun μ => order.run (net := net) (E := E) (m := m) (done := 0) (time := time)
      (s := { memory := ([], List.ofFn ρ), capacity := r * m }) μ hD (Nat.zero_add q).le rfl
      ⟨Agenda.complete_empty, Nat.zero_le _, enough⟩
    refine ⟨(follows _).1.trans output, le_trans (Finset.card_le_card fun x => ?_) few⟩
    simp only [List.mem_toFinset]
    exact fun h => (follows _).2 h

/-- With `O(q)` entries in each round, that is `O(q²)` steps. -/
theorem steps_le (r c q : ℕ) : steps r (c * q) q ≤ steps r c 1 * q ^ 2 := by
  have eq (q : ℕ) :
      steps r (c * q) q = (pairCost r * places r c 1 ^ 2 + r * c) * q ^ 2 + (2 * pairCost r * places r c 1 + 1) * q := by
    simp only [steps, places]; ring
  have one := eq 1
  simp only [mul_one, one_pow] at one
  rw [eq, one, add_mul (_ + _)]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_self_pow two_ne_zero q)) _

end SixRounds.Birthday
