import Garbling.Blind.Touching
import Garbling.Common.Tables

/-!
# Programming runs (Definition A.2)

These are the postponed turns of the blind attack. When a set `W` of evaluations is programmed, each view runs those of
its private circuits that they match, and lists the outputs. From then on the evaluations are answered like hashes.

A circuit is run only once, and its garbling has paid for the run, so the view does not outgrow its budget (Lemma
A.7(b)). Circuits do not evaluate, so no run needs the output of another, and we make them all at once.
-/

noncomputable section
namespace Garbling.Blind
open Cryptography Classical

variable {σ : Setting}

namespace Board
section
variable (B : Board σ) (w : View σ) (W : Finset GarbledPair) (H : Table)

/-- The board after the evaluations of `W` have been programmed. -/
def program : Board σ := { B with prog := B.prog ∪ W }

/-- The world in which a view runs its own circuits. -/
def ownWorld : World := ⟨B.pub.overlay (w.list.overlay H), fun e => first (B.Owns w · e)⟩

/-- The evaluations of `W` for which the view has a circuit. -/
def jobs : Finset GarbledPair := W.filter fun e => ∃ z, B.Owns w z e

/-- The entries that the programming runs draw. -/
def draws : Finset Query :=
  ((B.jobs w W).biUnion fun e => (B.ownWorld w H).hidden σ.F (.eval e)) \ (B.pub.keys ∪ w.list.keys)

/-- The view after its programming runs. Their outputs replace any earlier answers, and their draws are added. -/
def runAll : View σ :=
  { w with list := .of ((B.ownWorld w H).answer σ.F) ((B.jobs w W).image .eval) ∪ (w.list ∪ .of H (B.draws w W H)) }

/-- The evaluations of `W` are ready to be programmed. -/
def Programmable : Prop := ∀ e ∈ W, e ∉ B.prog ∧ ¬B.Public (.eval e) ∧ (Query.eval e).length ≤ σ.n

end

variable {B : Board σ} {w : View σ} {W : Finset GarbledPair} {H : Table} {q : Query} {e : GarbledPair}
  {z : LabeledCircuit} {r : Answer}

@[simp] theorem program_msgs : (B.program W).msgs = B.msgs := rfl
@[simp] theorem program_pub : (B.program W).pub = B.pub := rfl
@[simp] theorem program_circuit : (B.program W).circuit = B.circuit := rfl
@[simp] theorem program_prog : (B.program W).prog = B.prog ∪ W := rfl
@[simp] theorem program_deferred : (B.program W).deferred = B.deferred := rfl

theorem mem_jobs : e ∈ B.jobs w W ↔ e ∈ W ∧ ∃ z, B.Owns w z e := by simp [jobs]

theorem mem_draws : q ∈ B.draws w W H ↔
    (∃ e ∈ B.jobs w W, q ∈ (B.ownWorld w H).hidden σ.F (.eval e)) ∧ q ∉ B.pub ∧ q ∉ w.list := by simp [draws]

theorem isPlain_of_draws (h : q ∈ B.draws w W H) : q.IsPlain :=
  let ⟨⟨_, _, hidden⟩, _⟩ := mem_draws.1 h; World.isPlain_of_hidden hidden

theorem mem_runAll : q ∈ (B.runAll w W H).list ↔
    (∃ e ∈ B.jobs w W, .eval e = q) ∨ q ∈ w.list ∨ q ∈ B.draws w W H := by
  simp [runAll]

theorem lookup_runAll : (B.runAll w W H).list.lookup q = some r ↔
    (∃ e ∈ B.jobs w W, .eval e = q) ∧ (B.ownWorld w H).answer σ.F q = r ∨
      (∀ e ∈ B.jobs w W, .eval e ≠ q) ∧ (w.list.lookup q = some r ∨ q ∈ B.draws w W H ∧ H q = r) := by
  have unlisted (h : q ∈ B.draws w W H ∧ H q = r) : q ∉ w.list := (mem_draws.1 h.1).2.2
  simp only [runAll, Finmap.mem_lookup_union', Option.mem_def, Entries.lookup_of_eq_some, Entries.mem_of,
    Finset.mem_image, not_exists, not_and, and_iff_right_of_imp unlisted, ne_eq]

theorem lookup_runAll_of_isPlain (plain : q.IsPlain) :
    (B.runAll w W H).list.lookup q = some r ↔ w.list.lookup q = some r ∨ q ∈ B.draws w W H ∧ H q = r := by
  simp [lookup_runAll, fun e => (plain e).symm]

/-- A view that has no circuit for `W` does nothing. -/
theorem runAll_eq_self (h : ∀ e ∈ W, ∀ z, ¬B.Owns w z e) : B.runAll w W H = w ∧ B.draws w W H = ∅ := by
  have none : B.jobs w W = ∅ := Finset.filter_eq_empty_iff.2 fun e mem => not_exists.2 (h e mem)
  simp [runAll, draws, none]

/-- The runs depend on the table only through the entries that they draw. -/
theorem reads_runAll (B : Board σ) (w : View σ) (W : Finset GarbledPair) : Reads (B.runAll w W) (B.draws w W) := by
  intro H H' same
  have runs e (mem : e ∈ B.jobs w W) := World.answer_congr (σ := σ) (q := .eval e) (W := B.ownWorld w H)
    (W' := B.ownWorld w H') fun q touched => ⟨fun _ _ => rfl, fun plain => by
      refine Entries.overlay_congr fun secret => Entries.overlay_congr fun unlisted =>
        same q (mem_draws.2 ⟨⟨e, mem, (Finset.mem_insert.1 touched).resolve_left fun eq => ?_⟩, secret, unlisted⟩)
      obtain ⟨z, owns⟩ := (mem_jobs.1 mem).2
      exact first_eq_none.1 (plain e eq) z owns⟩
  have draws : B.draws w W H' = B.draws w W H := congrArg (· \ _) (Finset.biUnion_congr rfl fun e mem => (runs e mem).2)
  have outputs : ∀ q ∈ (B.jobs w W).image .eval, (B.ownWorld w H').answer σ.F q = (B.ownWorld w H).answer σ.F q :=
    Finset.forall_mem_image.2 fun e mem => (runs e mem).1
  simp only [runAll, draws, Entries.of_congr same, Entries.of_congr outputs, and_self]

/-! ## What is public and what is held -/

theorem Programmable.unpublished (h : B.Programmable W) (mem : e ∈ W) : .eval e ∉ B.pub :=
  fun pub => (h e mem).2.1 (.inl pub)

theorem Programmable.public_iff (h : B.Programmable W) : (B.program W).Public q ↔ B.Public q := by
  cases q with
  | eval e => have := fun mem => (h e mem).2.1; simp [public_eval] at this ⊢; tauto
  | _ => simp [Public]

theorem Proper.program (h : B.Proper) (ready : B.Programmable W) : (B.program W).Proper :=
  { h with
    plain := fun q mem e eq => Finset.mem_union_left _ (h.plain q mem e eq)
    prog_short := fun e mem => (Finset.mem_union.1 mem).elim (h.prog_short e) (ready e · |>.2.2) }

theorem Settled.program (h : B.Settled) (ready : B.Programmable W) : (B.program W).Settled := fun q mem =>
  (h q mem).imp (fun plain e eq => Finset.mem_union_left _ (plain e eq)) ready.public_iff.2

theorem Settled.not_deferred (h : B.Settled) (ready : B.Programmable W) (mem : e ∈ W) : .eval e ∉ B.deferred :=
  fun deferred => (h _ deferred).elim (fun plain => (ready e mem).1 (plain e rfl)) (ready e mem).2.1

theorem Holds.of_program (h : (B.program W).Holds w q) (ready : B.Programmable W) : B.Holds w q :=
  ⟨mt ready.public_iff.2 h.1, h.2.imp_right (Or.imp_left fun ⟨e, z, eq, no, owns⟩ =>
    ⟨e, z, eq, mt (Finset.mem_union_left _) no, owns⟩)⟩

/-- After its runs a view holds what it held, what it has drawn, and the evaluations of the circuits that it has
drawn. -/
theorem Holds.of_runAll (h : (B.program W).Holds (B.runAll w W H) q) (ready : B.Programmable W) :
    B.Holds w q ∨ q ∈ B.draws w W H ∨
      ∃ e z, q = .eval e ∧ e ∉ (B.program W).prog ∧ .garble z ∉ B.pub ∧ e.ValidFor H z := by
  have secret := mt ready.public_iff.2 h.1
  rcases h.2 with listed | ⟨e, z, rfl, no, unpublished, r, hr, m⟩ | reserved
  · rcases mem_runAll.1 listed with ⟨e, job, rfl⟩ | old | drawn
    · obtain ⟨mem, z, owns⟩ := mem_jobs.1 job
      exact .inl (owns.holds_eval secret (ready e mem).1)
    · exact .inl ⟨secret, .inl old⟩
    · exact .inr (.inl drawn)
  · rcases (lookup_runAll_of_isPlain (by simp)).1 hr with old | ⟨-, rfl⟩
    · exact .inl (Owns.holds_eval ⟨unpublished, r, old, m⟩ secret (mt (Finset.mem_union_left _) no))
    · exact .inr (.inr ⟨e, z, rfl, no, unpublished, m⟩)
  · exact .inl ⟨secret, .inr (.inr reserved)⟩

/-! ## The size of the view -/

theorem ownWorld_typed : (B.ownWorld w H).Typed :=
  fun _ _ sel => Owns.shape_eq (B := B) (w := w) (of_first_eq_some sel :)

theorem Programmable.length_le (h : B.Programmable W) (drawn : q ∈ B.draws w W H) : q.length ≤ σ.n :=
  let ⟨⟨e, job, hidden⟩, _⟩ := mem_draws.1 drawn
  (ownWorld_typed.length_le (Finset.mem_insert_of_mem hidden)).trans (h e (mem_jobs.1 job).1).2.2

/-- A run costs at most a quarter of its evaluation. -/
theorem sum_draws_le : 4 * ∑ q ∈ B.draws w W H, q.length ≤ ∑ e ∈ B.jobs w W, (Query.eval e).length := by
  refine (Nat.mul_le_mul_left 4 ((Finset.sum_le_sum_of_subset Finset.sdiff_subset).trans (sum_biUnion_le ..))).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun e _ => ownWorld_typed.sum_hidden_le σ.F (.eval e)

/-- Each job is charged to the garbling of its circuit. -/
theorem sum_jobs_le (once : ¬B.RunsTwice w W) : ∑ e ∈ B.jobs w W, (Query.eval e).length ≤
    ∑ q ∈ w.list.keys, if ∃ z, ∃ e ∈ W, q = .garble z ∧ B.Owns w z e then q.length else 0 := by
  have owner e : ∃ q : Query, e ∈ B.jobs w W → ∃ z, q = .garble z ∧ B.Owns w z e := by
    by_cases h : ∃ z, B.Owns w z e
    · exact ⟨_, fun _ => ⟨_, rfl, h.choose_spec⟩⟩
    · exact ⟨.eval e, fun mem => absurd (mem_jobs.1 mem).2 h⟩
  choose g hg using owner
  calc _ = ∑ e ∈ B.jobs w W, (g e).length := Finset.sum_congr rfl fun e mem => by
        obtain ⟨z, eq, owns⟩ := hg e mem
        simp only [eq, Query.length, owns.shape_eq]
    _ = ∑ q ∈ (B.jobs w W).image g, q.length := (Finset.sum_image fun e mem e' mem' same => by
        obtain ⟨z, eq, owns⟩ := hg e mem
        obtain ⟨z', eq', owns'⟩ := hg e' mem'
        cases eq.symm.trans (same.trans eq')
        exact by_contra fun ne =>
          once ⟨z, e, (mem_jobs.1 mem).1, e', Finset.mem_union_left _ (mem_jobs.1 mem').1, ne, owns, owns'⟩).symm
    _ ≤ _ := by
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset fun q mem => ?_
      obtain ⟨e, job, rfl⟩ := Finset.mem_image.1 mem
      obtain ⟨z, eq, owns⟩ := hg e job
      exact Finset.mem_filter.2 ⟨Finmap.mem_keys.2 (eq ▸ owns.mem), z, e, (mem_jobs.1 job).1, eq, owns⟩

/-- **Programming does not increase the size of a view.** A garbling of length `ℓ` is counted as `3 ℓ` before its run
and as `ℓ` afterwards. The difference pays `ℓ` for the output, and `3 ℓ / 4` for the entries that the run draws. -/
theorem size_runAll_le (once : ¬B.RunsTwice w W) (ready : B.Programmable W) :
    (B.program W).size (B.runAll w W H) ≤ B.size w := by
  let charge (q : Query) := (if (B.program W).Unspent (B.runAll w W H) q then 3 else 1) * q.length
  have outputs : ∑ q ∈ (B.jobs w W).image .eval, charge q = ∑ e ∈ B.jobs w W, (Query.eval e).length := by
    rw [Finset.sum_image fun _ _ _ _ => Query.eval.inj]; simp [charge, Unspent]
  have drawn : ∑ q ∈ B.draws w W H, charge q ≤ 3 * ∑ q ∈ B.draws w W H, q.length := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun q _ => by simp only [charge]; split_ifs <;> omega
  -- Each circuit that is run gives up twice its length.
  have old : ∑ q ∈ w.list.keys, (charge q + 2 * if ∃ z, ∃ e ∈ W, q = .garble z ∧ B.Owns w z e then q.length else 0) ≤
      ∑ q ∈ w.list.keys, (if B.Unspent w q then 3 else 1) * q.length := Finset.sum_le_sum fun q _ => by
    have keeps z e : B.Owns w z e → (B.program W).Owns (B.runAll w W H) z e := fun ⟨secret, r, hr, m⟩ =>
      ⟨secret, r, (lookup_runAll_of_isPlain (by simp)).2 (.inl hr), m⟩
    by_cases spent : ∃ z, ∃ e ∈ W, q = .garble z ∧ B.Owns w z e
    · rw [ite_eq_left spent]
      obtain ⟨z, e, mem, rfl, owns⟩ := spent
      have before : B.Unspent w (.garble z) := ⟨z, rfl, owns.1, fun e' prog owns' =>
        once ⟨z, e, mem, e', Finset.mem_union_right _ prog, fun eq => (ready e mem).1 (eq ▸ prog), owns, owns'⟩⟩
      have after : ¬(B.program W).Unspent (B.runAll w W H) (.garble z) := fun ⟨_, eq, _, no⟩ => by
        cases eq; exact no e (Finset.mem_union_right _ mem) (keeps _ _ owns)
      simp only [charge, ite_eq_left before, ite_eq_right after]; omega
    · have : (B.program W).Unspent (B.runAll w W H) q → B.Unspent w q := fun ⟨z, eq, secret, no⟩ =>
        ⟨z, eq, secret, fun e prog owns => no e (Finset.mem_union_left _ prog) (keeps _ _ owns)⟩
      simp only [charge, ite_eq_right spent]; split_ifs <;> first | omega | tauto
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at old
  have jobs := sum_jobs_le once
  have draws := sum_draws_le (B := B) (w := w) (W := W) (H := H)
  have keys : (B.runAll w W H).list.keys = (B.jobs w W).image .eval ∪ (w.list.keys ∪ B.draws w W H) := by simp [runAll]
  have := sum_union_le w.list.keys (B.draws w W H) charge
  rw [size, keys]
  exact Nat.add_le_add_right ((sum_union_le _ _ charge).trans (by omega)) _

/-- A view that runs no circuit twice is still allowed after its runs. -/
theorem Allows.runAll (h : B.Allows w) (proper : B.Proper) (once : ¬B.RunsTwice w W) (ready : B.Programmable W)
    (table : H ∈ σ.table.support) : (B.program W).Allows (B.runAll w W H) where
  dead dead := by
    rw [(runAll_eq_self fun e _ z owns => by simpa [(h.dead dead).1] using owns.mem).1]; exact h.dead dead
  short q r hr := by
    rcases lookup_runAll.1 hr with ⟨⟨e, job, rfl⟩, rfl⟩ | ⟨-, old | ⟨drawn, rfl⟩⟩
    · obtain ⟨mem, z, owns⟩ := mem_jobs.1 job
      have short := (ready e mem).2.2
      cases sel : (B.ownWorld w H).select e with
      | none => exact absurd owns (first_eq_none.1 sel z)
      | some z =>
        refine ⟨short, .inr ⟨_, by simp only [World.answer, sel]; rfl, ?_⟩⟩
        have := z.shape.proper
        have := z.shape.size_le_u
        simp only [Query.length, ownWorld_typed e z sel] at short
        rw [List.length_ofFn]; omega
    · exact h.short q r old
    · have short := ready.length_le drawn
      exact ⟨short, (short_of_mem_support table q).imp_right fun ⟨v, eq, le⟩ => ⟨v, eq, le.trans short⟩⟩
  large z mem := by
    rcases mem_runAll.1 mem with ⟨_, _, ⟨⟩⟩ | old | drawn
    exacts [h.large z old, proper.large (mem_draws.1 drawn).2.1]
  size_le := (size_runAll_le once ready).trans h.size_le
  reserved_subset := h.reserved_subset

theorem Allows.sum_jobs_le (h : B.Allows w) (once : ¬B.RunsTwice w W) :
    ∑ e ∈ B.jobs w W, (Query.eval e).length ≤ 3 * σ.n :=
  (Board.sum_jobs_le once).trans
    (le_trans (Nat.le_add_right_of_le (Finset.sum_le_sum fun q _ => by split_ifs <;> omega)) h.size_le)

theorem Allows.card_jobs_le (h : B.Allows w) (once : ¬B.RunsTwice w W) : (B.jobs w W).card ≤ σ.n := by
  have : (B.jobs w W).card * 4 ≤ ∑ e ∈ B.jobs w W, (Query.eval e).length :=
    Finset.card_nsmul_le_sum _ _ 4 fun e _ => (Query.eval e).four_le_length
  have := h.sum_jobs_le once
  omega

theorem Allows.card_draws_le (h : B.Allows w) (once : ¬B.RunsTwice w W) (H : Table) : (B.draws w W H).card ≤ σ.n := by
  have : (B.draws w W H).card * 4 ≤ ∑ q ∈ B.draws w W H, q.length :=
    Finset.card_nsmul_le_sum _ _ 4 fun q _ => q.four_le_length
  have := sum_draws_le (B := B) (w := w) (W := W) (H := H)
  have := h.sum_jobs_le once
  omega

/-! ## The world after programming -/

/-- A circuit sees only the hashes and garblings of the table. -/
theorem world_run_congr {T T' : Table} (same : ∀ q, q.IsPlain → T' q = T q) (B : Board σ) (z : LabeledCircuit)
    (e : GarbledPair) : (σ.F.start z e).run (B.pub.overlay T') = (σ.F.start z e).run (B.pub.overlay T) ∧
      (σ.F.start z e).asked (B.pub.overlay T') = (σ.F.start z e).asked (B.pub.overlay T) :=
  have agree q (asked : q ∈ (σ.F.start z e).asked (B.pub.overlay T)) : B.pub.overlay T' q = B.pub.overlay T q :=
    Entries.overlay_congr fun _ => same q (σ.free.isPlain asked)
  ⟨QueryAlg.run_congr agree, QueryAlg.asked_congr agree⟩

/-- If the newly programmed entries are set to the answers that they had, then no answer changes, and there are fewer
hidden queries. -/
theorem world_program {T T' : Table} (same : ∀ q, (∀ e ∈ W, .eval e ≠ q) → T' q = T q)
    (set : ∀ e ∈ W, B.pub.overlay T' (.eval e) = (B.world T).answer σ.F (.eval e)) (q : Query) :
    ((B.program W).world T').answer σ.F q = (B.world T).answer σ.F q ∧
      ((B.program W).world T').hidden σ.F q ⊆ (B.world T).hidden σ.F q := by
  have plain q (hq : q.IsPlain) := same q fun e _ => (hq e).symm
  cases q with
  | eval e =>
    by_cases mem : e ∈ W
    · rw [← set e mem]; simp [World.answer, World.hidden, world_select, mem]
    · have here : B.pub.overlay T' (.eval e) = B.pub.overlay T (.eval e) :=
        Entries.overlay_congr fun _ => same _ fun e' mem' eq => mem (Query.eval.inj eq ▸ mem')
      have valid : e.ValidFor (B.pub.overlay T') = e.ValidFor (B.pub.overlay T) :=
        funext fun z => congrArg (e.Matches z) (Entries.overlay_congr fun _ => plain _ (by simp))
      simp [World.answer, World.hidden, world_select, mem, world_run_congr plain, here, valid]
  | _ => exact ⟨Entries.overlay_congr fun _ => plain _ (by simp), fun _ => id⟩

end Board

end Garbling.Blind
