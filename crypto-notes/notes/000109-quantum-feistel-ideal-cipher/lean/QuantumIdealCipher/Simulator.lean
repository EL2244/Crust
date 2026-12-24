import QuantumIdealCipher.Simulator.ExploreRuns
import QuantumIdealCipher.Simulator.Recover

/-! # The simulator

This follows Procedure 12.18, but builds a second table where the paper completes the first in place. While the attacker
knows the words in `K`, the simulator's table holds `ideal F K`: as little as will explain these words, with every long
chain completed. To answer a query it decompresses, which means that it passes to the table that it would hold if she
knew the answer as well. It adds the answer to her register, and decompresses backwards.

Together with the answer she knows the same words before and after the addition. So the backward run starts from the
right table, and ends at the one for what she knows now. If she has just erased something, that table is smaller than
the old one.

Decompression builds the new table and then forgets the old one. The folder has the parts.

| Files | What they do |
|-|-|
| `Memory` | Names the registers. |
| `Windows`, `Search`, `Closure` | Find a long chain by equality tests, one after another. |
| `Complete` | Completes a chain, with one query to the cipher. |
| `Explore`, `ExploreRuns` | Write all the completions in a log, from which the new table is built. |
| `ListCycles`, `Detach`, `Recover` | Find the old table within the new one, by uniformity tests. |
| `Cost` | Counts the queries and the tests. | -/

noncomputable section
namespace QuantumIdealCipher.Sim
open Program Closure Submodule
variable {net : Network} {s : ℕ} {V E : Type}

/-- Fills the new table with the old entries, the requested entry, and the completions of all long chains. -/
def build : Routine net s net.roundShape.Request := explore ;; newTable.store (known s) ;; explore.inv

/-- Flags the cells of the new table whose entries are in the old table. -/
def compare : Routine net s E :=
  let inOld (_ : E) (c : Control net s) (equal : Fin s × Cells net.roundShape s → Bool) (k : Fin s) : Bool :=
    (c.newTag k).isSome ∧ ∃ k', c.oldTag k' = c.newTag k ∧ ∀ p, equal (k', k, p)
  .observe .equality (fun _ _ k => .reg (.old (k.1, k.2.2)) + .reg (.new k.2)) inOld inOld
    (.control (fun e c => c.setFlag e.2) fun _ c => c.setFlag fun _ => false)

/-- The flagged cells of the new table. -/
def flagged : Slots net.roundShape (Control net s) (Reg net s) (Fin s) where
  tag c k := if c.flag k then c.newTag k else none
  word _ k p := .reg (.new (k, p))

/-- Empties the old table, which can be recovered from the new one. -/
def forget : Routine net s E := compare ;; (oldTable.store flagged).inv ;; recover.inv

/-- Passes from the old table to the new one. -/
def decompress : Routine net s net.roundShape.Request := build ;; forget

/-- Adds the requested answer to the attacker's response register. -/
def respond : Routine net s net.roundShape.Request :=
  fetch ;; xorInto Reg.port (fun _ _ => Sum.elim 0 fun _ => .reg .reply) ;; fetch.inv

variable (net s) in
/-- One call of the simulator. -/
def simulator : Routine net s net.roundShape.Request := decompress ;; respond ;; decompress.inv

/-! ## What it does to formal variables -/

variable [AddCommGroup V] [Module F2 V] {F : Oracle net.roundShape V} {K₀ K : Submodule F2 V}
  {request : net.roundShape.Request} {port : net.roundShape.Port → V} {A B : Set (net.Round V)}

/-- The old table holds `A` and the new table `B`, in any order and with any dice, and the work registers are clear. -/
def Resting (port : net.roundShape.Port → V) (A B : Set (net.Round V)) (state : Control net s × (Reg net s → V)) :
    Prop :=
  ∃ old : Table net.roundShape s V, old.Holds A ∧ ∃ new : Table net.roundShape s V, new.Holds B ∧
    state = ({ port, old, new } : Memory net s V).state

/-- The port after the answer has been added to the response register. -/
def answered (F : Oracle net.roundShape V) (request : net.roundShape.Request) (port : net.roundShape.Port → V) :
    net.roundShape.Port → V :=
  Sum.elim (fun i => port (.inl i)) fun l => port (.inr l) + F.answer (queryPoint request port) l

theorem resting_iff {state : Control net s × (Reg net s → V)} : Resting port A B state ↔
    ∃ new : Table net.roundShape s V, new.Holds B ∧ ∃ old : Table net.roundShape s V, old.Holds A ∧
      state = ({ port, old, new } : Memory net s V).state :=
  ⟨fun ⟨old, hA, new, hB, h⟩ => ⟨new, hB, old, hA, h⟩, fun ⟨new, hB, old, hA, h⟩ => ⟨old, hA, new, hB, h⟩⟩

theorem compare_runs {env : E} {old new : Table net.roundShape s V} (hA : old.Holds A) :
    compare.Runs F.cipher K₀ env ({ port, old, new } : Memory net s V).state
      ({ port, old, new, flag := flagsOf new A } : Memory net s V).state := by
  have inOld : (fun k => decide ((new.1.1 k).isSome ∧ ∃ k', old.1.1 k' = new.1.1 k ∧
      ∀ p, outcome F.cipher K₀ .equality ({ port, old, new } : Memory net s V).state.2
        (.reg (.old (k', p)) + .reg (.new (k, p))))) = flagsOf new A := by
    funext k
    rw [flagsOf, decide_eq_decide, ← Table.contents_cell hA]
    cases tag : new.1.1 k <;> simp [contents, Table.cell, tag, xor_eq_zero, funext_iff, -Prod.exists]
  exact .observe _ inOld (.control rfl rfl rfl) inOld

theorem entry_flagged (m : Memory net s V) :
    flagged.entry m.state = fun k => if m.flag k then m.new.cell k else none := by
  funext k
  simp only [Slots.entry, flagged, combine_reg, apply_ite (Option.map _)]
  rfl

theorem entries_flagged {m : Memory net s V} (holds : m.new.Holds B) (sub : A ⊆ B) (flag : m.flag = flagsOf m.new A) :
    flagged.entries m.state = A := by
  ext w
  simp only [Slots.entries, entry_flagged, flag, Set.mem_ofPred_eq, Option.ite_none_right_eq_some]
  simp only [flagsOf, decide_eq_true_eq]
  exact ⟨fun ⟨k, ⟨w', old, hw'⟩, hw⟩ => Option.some.inj (hw'.symm.trans hw) ▸ old,
    fun old => ((Table.contents_cell holds).superset (sub old)).imp fun k hw => ⟨⟨w, old, hw⟩, hw⟩⟩

variable (s F K₀ K request port B) in
/-- One call. The attacker knows `K`, which is `K₀` with the words of the port. If she knew the requested answer too,
the table would be `B`, whose entries and complete cycles fit in `s` cells. -/
structure Call : Prop where
  generic : Generic F
  fg : K.FG
  known : K = K₀ ⊔ span F2 (Set.range port)
  table : B = ideal F (F.learn K (queryPoint request port))
  small : B.ncard ≤ s
  few : (cycles F B).ncard ≤ s

namespace Call
variable (h : Call s F K₀ K request port B)
include h

theorem le : K₀ ≤ K := h.known ▸ le_sup_left

theorem port_mem (i : net.roundShape.Port) : port i ∈ K := h.known ▸ mem_sup_right (subset_span ⟨i, rfl⟩)

theorem point : (queryPoint request port).In K := fun _ => h.port_mem _

theorem fits : B.encard ≤ s := by
  have finite : B.Finite := h.table ▸ h.generic.ideal_finite (Oracle.learn_fg h.fg)
  rw [← finite.cast_ncard_eq]
  exact_mod_cast h.small

theorem build_takes :
    (build (s := s)).Takes F.cipher K₀ request (Resting port (ideal F K) ∅) (Resting port (ideal F K) B) := by
  obtain rfl := h.table
  refine .forAll fun old hold => ?_
  have ready {new} := isFetched (new := new) (request := request) h.generic h.fg h.port_mem hold
  obtain ⟨blank, empty⟩ : ∃ T : Table net.roundShape s V, T.Holds ∅ :=
    ⟨.of (fun _ => none) 0, Table.Arranged.holds (t := 0) (by constructor <;> simp)⟩
  have logged := entries_explored (ready (.inl empty)) h.few
  have stored := TableAt.store_takes (O := F.cipher) (K := K₀) (env := request) (T := newTable) (S := Sim.known s)
    (state := (explored F port old blank request).state)
    (fun _ => by rw [Memory.put_new, Memory.entry_known, Memory.entry_known]; rfl) (logged ▸ h.fits)
  unfold TableAt.Holding at stored
  simp only [logged, Memory.put_new] at stored
  exact .seq (.forAll fun _ empty => (explore_runs (ready (.inl empty)) h.le).takes) <|
    stored.seq (.forAll fun _ full => (explore_runs (ready (.inr full)) h.le).inv.takes)

theorem forget_takes :
    (forget (s := s)).Takes F.cipher K₀ request (Resting port (ideal F K) B) (Resting port ∅ B) := by
  obtain rfl := h.table
  have sub : ideal F K ⊆ ideal F (F.learn K (queryPoint request port)) := ideal_mono Oracle.le_learn
  refine .congr (.forAll fun new full => ?_) (fun _ => resting_iff.symm) fun _ => resting_iff.symm
  let m : Memory net s V := { port, old := new, new, flag := flagsOf new (ideal F K) }
  have entries : flagged.entries m.state = ideal F K := entries_flagged full sub rfl
  have stored := TableAt.store_takes (O := F.cipher) (K := K₀) (env := request) (T := oldTable) (S := flagged)
    (state := m.state) (fun _ => by rw [Memory.put_old, entry_flagged, entry_flagged])
    (entries ▸ (Set.encard_le_encard sub).trans h.fits)
  unfold TableAt.Holding at stored
  simp only [entries, Memory.put_old] at stored
  exact .seq (.forAll fun _ hold => (compare_runs hold).takes) <|
    stored.inv.seq (.forAll fun _ empty => (recover_runs h.generic h.fg h.point h.known empty full h.few).inv.takes)

/-- Decompression leads from the table for what the attacker knows to the table for that and the requested answer. -/
theorem decompress_takes :
    (decompress (s := s)).Takes F.cipher K₀ request (Resting port (ideal F K) ∅) (Resting port ∅ B) :=
  h.build_takes.seq h.forget_takes

theorem respond_takes :
    (respond (s := s)).Takes F.cipher K₀ request (Resting port ∅ B) (Resting (answered F request port) ∅ B) := by
  obtain rfl := h.table
  refine .forAll fun old empty => .forAll fun new full => Runs.takes ?_
  have fg : (F.learn K (queryPoint request port)).FG := Oracle.learn_fg h.fg
  -- The requested entry is in the new table, before and after the addition.
  have present := entryAt_mem_ideal (F := F) h.point
  have fetches (port') (known) (same : queryPoint request port' = queryPoint request port) :=
    fetch_runs (port := port') (request := request) h.generic fg (h.le.trans Oracle.le_learn) known empty full
      (by simpa using h.generic.ideal_subset_entries fg) (absurd (same ▸ present))
  refine (fetches port (fun i => Oracle.le_learn (h.port_mem i)) rfl).seq
    (.seq ?_ (fetches (answered F request port) ?_ rfl).inv)
  · let m : Memory net s V := { port, old, new, reply := F.answer (queryPoint request port) 0 }
    refine xorInto_runs m.varies_port (Sum.elim 0 fun _ => m.reply) (by simp) ?_
    rintro (i | l)
    exacts [(add_zero _).symm, Subsingleton.elim (α := Fin 1) 0 l ▸ rfl]
  · rintro (i | l)
    · exact Oracle.le_learn (h.port_mem _)
    · exact add_mem (Oracle.le_learn (h.port_mem _)) (Oracle.answer_mem_learn l)

end Call

/-- Together with the answer, the attacker knows the same words before and after the query. This takes the place of
Lemma 11.13. -/
theorem learn_answered : F.learn (K₀ ⊔ span F2 (Set.range (answered F request port))) (queryPoint request port) =
    F.learn (K₀ ⊔ span F2 (Set.range port)) (queryPoint request port) := by
  refine eq_of_forall_ge_iff fun U => ?_
  simp only [Oracle.learn, sup_le_iff, span_le, Set.range_subset_iff]
  refine and_congr_left fun answer => and_congr_right' (forall_congr' ?_)
  rintro (i | l)
  exacts [.rfl, U.add_mem_iff_left (answer l)]

/-- **The simulator on formal variables** (Lemma 12.19, for a round point). It answers as the round functions do, and
its table follows what the attacker knows. The tables must have room for the entries and the complete cycles of the
decompressed table `B`. -/
theorem simulator_takes (hF : Generic F) (fg : K₀.FG)
    (hB : B = ideal F (F.learn (K₀ ⊔ span F2 (Set.range port)) (queryPoint request port)))
    (small : B.ncard ≤ s) (few : (cycles F B).ncard ≤ s) :
    (simulator net s).Takes F.cipher K₀ request (Resting port (ideal F (K₀ ⊔ span F2 (Set.range port))) ∅)
      (Resting (answered F request port) (ideal F (K₀ ⊔ span F2 (Set.range (answered F request port)))) ∅) := by
  have finite (port : net.roundShape.Port → V) := fg.sup (fg_span (R := F2) (Set.finite_range port))
  have before : Call s F K₀ _ request port B := ⟨hF, finite _, rfl, hB, small, few⟩
  have after : Call s F K₀ _ request (answered F request port) B :=
    ⟨hF, finite _, rfl, hB.trans (congrArg _ learn_answered.symm), small, few⟩
  exact before.decompress_takes.seq (before.respond_takes.seq after.decompress_takes.inv)

end QuantumIdealCipher.Sim
