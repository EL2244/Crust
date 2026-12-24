import Garbling.Blind.Leads
import Garbling.Blind.Truth
import Garbling.Blind.Potentials

/-!
# The start and the end of the attack

At the start Eve publishes the garblings of small shape, which could otherwise collide or be guessed. The parties have
only their coins, so all weights are zero, and the configuration tracks the real execution unless (Collision) occurs.

At the end the views are independent given her state, so a fresh view of Alice is as good as the real one.
-/

noncomputable section
namespace Garbling.Blind
open Cryptography Classical

variable {σ : Setting} {H H' : Table}

/-! ## The end -/

/-- **After the last round** Eve samples a view of Alice and outputs its key. This costs nothing and loses nothing. -/
theorem wins_at_end {S : State σ} (ended : S.board.msgs.length = σ.n) : Wins S 0 0 := by
  let out (a b : View σ) : σ.C.Outcome := (S.board.msgs, σ.C.key a.mem, σ.C.key b.mem)
  refine ⟨fun _ _ => .sample (S.law .alice) fun a => .ret (σ.C.key a.mem), fun T =>
    ⟨fun v _ => (S.law .alice).ex fun a => σ.gap T (out (v .alice) (v .bob)) (σ.C.key a.mem),
      fun _ _ => ⟨Law.const_le_ex _ fun _ => σ.neg_one_le_gap .., Law.ex_le_const _ fun _ => σ.gap_le_one ..⟩,
      ?_, fun v H ω h => ?_⟩⟩
  · simp only [Law.ex_const, State.views, Party.ex_pi .alice]
    show ((S.law .alice).ex fun a => (S.law .bob).ex fun b => (S.law .alice).ex fun a' =>
      (if T (out a b) then 1 else 0) - if T (out a' b) then 1 else 0) ≤ _
    simp only [Law.ex_sub, Law.ex_const, (S.law .bob).ex_comm (S.law .alice)]
    simp
  · rw [← h.outcome, Board.rest, ended, Nat.sub_self]; rfl

/-! ## The start -/

/-- The first state, if the table is `H`. -/
def Setting.initial (σ : Setting) (H : Table) : State σ :=
  ⟨Board.publish ⟨[], ∅, fun _ => none, ∅, ∅⟩ (.of H (smallQueries σ.x)),
    fun p => (σ.C.start p).map (⟨·, True, ∅, ∅⟩)⟩

theorem lookup_initial {z : LabeledCircuit} {r : Answer} :
    (σ.initial H).board.pub.lookup (.garble z) = some r ↔ ¬z.shape.Large σ.x ∧ H (.garble z) = r := by
  simp [Setting.initial, mem_smallQueries]

theorem circuit_initial (e : GarbledPair) :
    (σ.initial H).board.circuit e = first fun z => ¬z.shape.Large σ.x ∧ e.ValidFor H z :=
  first_congr (P := fun z => ∃ r, (σ.initial H).board.pub.lookup (.garble z) = some r ∧ e.Matches z r) fun z => by
    simp [lookup_initial, GarbledPair.ValidFor, and_assoc]

theorem proper_initial : (σ.initial H).board.Proper where
  circuit_some e z h := by
    obtain ⟨small, valid⟩ := of_first_eq_some ((circuit_initial e).symm.trans h)
    exact ⟨_, lookup_initial.2 ⟨small, rfl⟩, valid⟩
  circuit_none e z r h hr m := by
    obtain ⟨small, rfl⟩ := lookup_initial.1 hr
    exact first_eq_none.1 ((circuit_initial e).symm.trans h) z ⟨small, m⟩
  small z small := Finmap.mem_of_lookup_eq_some (lookup_initial.2 ⟨small, rfl⟩)
  plain q mem := by
    obtain ⟨z, rfl, -⟩ := mem_smallQueries.1 (show q ∈ smallQueries σ.x by simpa [Setting.initial] using mem)
    exact Board.plain_of_isPlain (by simp)
  prog_short := by simp [Setting.initial]
  deferred_eval := by simp [Setting.initial]

/-- The first state is ready for the first message. -/
theorem ready_initial {ε : ℝ} (nonneg : 0 ≤ ε) : (σ.initial H).Ready 0 0 ε where
  proper := ⟨proper_initial, fun p w mem => by
    obtain ⟨m, -, rfl⟩ := Law.mem_support_map.1 mem
    constructor <;> simp [Board.size, σ.C.budget_le m]⟩
  settled := by simp [Setting.initial, Board.Settled]
  round := rfl
  prog := le_rfl
  light p q _ := by simpa [Setting.initial, State.weight, Board.Holds, Board.Owns]

theorem Γ_initial : (σ.initial H).Γ = 0 := by simp [State.Γ, State.views, Setting.initial, Law.pi_map]

theorem overlay_initial : (σ.initial H).board.pub.overlay H = H := funext fun q => by
  simp [Setting.initial, Entries.overlay_of]

/-- The world of the first board is the real oracle. -/
theorem answer_initial (q : Query) : ((σ.initial H).board.world H).answer σ.F q = oracle σ.F H q := by
  cases q with
  | eval e =>
    have select : ((σ.initial H).board.world H).select e = first (e.ValidFor H) := by
      rw [Board.world_select, ite_eq_right (by simp [Setting.initial]), overlay_initial, circuit_initial]
      by_cases large : e.shape.Large σ.x
      · rw [first_eq_none.2 fun z h => h.1 (GarbledPair.Matches.shape_eq h.2 ▸ large)]; rfl
      · rw [first_congr (P' := e.ValidFor H) fun z => and_iff_right_of_imp (GarbledPair.Matches.shape_eq · ▸ large),
          Option.or_self]
    have runs z : (σ.F.start z e).run (oracle σ.F H) = (σ.F.start z e).run H :=
      QueryAlg.run_congr fun q asked => oracle_plain (σ.free.isPlain asked)
    simp only [World.answer, select, Board.world_table, overlay_initial, oracle_eval, runs]
  | _ => simp [World.answer, overlay_initial]

/-- The first configuration tracks the real execution, also when the published entries are drawn again from `H'`. -/
theorem tracks_initial (ω : Reality σ) (m : Party → σ.C.Mem)
    (outcome : (σ.C.rest σ.n [] m).run (oracle σ.F ω.H) = ω.outcome) (free : CollisionFree σ.x ω.H) :
    Tracks (σ.initial ω.H).board (fun p => ⟨m p, True, ∅, ∅⟩) ((smallQueries σ.x).piecewise H' ω.H) ω :=
  have truth : ω.truth (σ.initial ω.H).board.prog = ω.H := funext fun q => by
    cases q <;> simp [Reality.truth, Setting.initial]
  { alive _ := trivial
    outcome := outcome
    agrees q _ := by rw [truth, answer_initial]
    listed := by simp
    fresh q secret _ := by
      rw [truth]; exact ite_eq_right fun mem => secret (Board.public_publish_of_mem (Entries.mem_of.2 mem))
    published z r hr := .inl (lookup_initial.1 hr).2
    reserves := by simp [Setting.initial]
    foreseen := by simp [Setting.initial]
    harmless q _ _ := congrFun overlay_initial q
    collisionFree := free }

/-- **If Eve wins from every first state, then she breaks the conversation.** -/
theorem brokenByRequests_of_wins {b : ℕ} {ε : ℝ} (short : ∀ q ∈ smallQueries σ.x, q.length ≤ σ.n) {c : ℕ}
    (few : (smallQueries σ.x).card ≤ c) (wins : ∀ H, Wins (σ.initial H) b ε) :
    σ.BrokenByRequests (c + b) (2 * ε + 2 * σ.table.pr (¬CollisionFree σ.x ·)) := by
  choose A φ range mean bound using wins
  -- She asks for the garblings of small shape, which determine the first state.
  let seen (H : Table) : Table := fun q => if q ∈ smallQueries σ.x then H q else .error
  have same H : σ.initial (seen H) = σ.initial H := by
    have : Entries.of (seen H) (smallQueries σ.x) = .of H (smallQueries σ.x) := Entries.of_congr fun _ mem => ite_eq_left mem
    simp only [Setting.initial, this]
  have reads : Reads seen fun _ => smallQueries σ.x := fun H H' agree =>
    ⟨funext fun q => by simp only [seen]; split_ifs with mem; exacts [agree q mem, rfl], rfl⟩
  refine ⟨fun tr => .after (requestAll (smallQueries σ.x) .ask) fun H => A H tr fun _ => .error, fun T K card => ?_⟩
  -- On a collision-free table, her penalty is bounded as in `Wins`, with these garblings drawn again.
  refine (Law.ex_mono _ (ψ := fun H => (σ.table.ex fun H' => (σ.initial (seen H)).views.ex fun v =>
    φ (seen H) T v ((smallQueries σ.x).piecewise H' H)) + 2 * if ¬CollisionFree σ.x H then 1 else 0)
    fun H => ?_).trans ?_
  · split_ifs with free
    · rw [mul_zero, add_zero, Law.ex_comm]
      simp only [State.views, Setting.initial, Law.pi_map, Law.ex_map]
      refine Law.ex_mono _ fun m => Law.const_le_ex _ fun H' => ?_
      let ω : Reality σ := ⟨H, K H m, card H m, (σ.C.rest σ.n [] m).run (oracle σ.F H), fun _ => .error⟩
      have asks := (yields_requestAll (ω := ω) (s := smallQueries σ.x) (r := .ask) (c := 1)
        (fun q mem => ⟨by obtain ⟨z, rfl, -⟩ := mem_smallQueries.1 mem; simp, short q mem⟩) fun _ => rfl).mono
        ((mul_one _).le.trans few)
      exact (asks.regret_after (σ.gap_le_one _ _) _ b).trans
        (bound (seen H) T _ _ ω (by rw [same]; exact tracks_initial ω m rfl free))
    · refine (Law.ex_le_const _ fun m => Setting.regret_le_one (σ.gap_le_one _ _) _ _).trans (le_trans ?_
        (add_le_add (Law.const_le_ex _ fun _ => Law.const_le_ex _ fun _ => (range ..).1) le_rfl))
      norm_num
  · -- The table is then independent of the first state.
    rw [Law.ex_add, Law.ex_const_mul, ← Law.pr_eq,
      reads.ex_refresh fun H₀ H => (σ.initial H₀).views.ex fun v => φ H₀ T v H]
    exact add_le_add (Law.ex_le_const _ fun H => (Law.ex_comm _ _ _).le.trans (mean _ T)) le_rfl

end Garbling.Blind
