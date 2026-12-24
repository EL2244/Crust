import QuantumIdealCipher.Square.Check

/-! # What the check accepts

The check accepts the memory of the real world if its database is proper and reduced (`IsReal.passes`), and it accepts
no other symbolic state (`exists_real_of_accepts`). -/

noncomputable section
namespace QuantumIdealCipher.Joint
variable {net : Network} {J : Joint net} {t : ℕ} {V : Type} [AddCommGroup V] {X : J.Contents V}
  {D : Set (net.Round V)}

theorem Contents.IsReal.rests (h : X.IsReal D) : X.control.Rests :=
  ⟨rfl, h.rounds.no_tag, ⟨h.ciphers.no_tag, rfl⟩, congrArg (Pool.flags J.pool) h.level, h.work, rfl⟩

/-- A resting control value and the words of a table make a memory of the real world. -/
theorem Control.Rests.exists_isReal {c : J.Control} (h : c.Rests) {x : Cells net.roundShape J.cells → V}
    (holds : Table.Holds (c.real.1, x) D) : ∃ X : J.Contents V, X.IsReal D ∧ X.control = c ∧ X.real.2 = x := by
  refine ⟨⟨(c.real.1, x), (c.rounds, 0), (c.ciphers.1, 0), 0, c.work⟩, ?_, ?_, rfl⟩
  · exact ⟨⟨holds, Table.holds_nothing h.rounds, Table.holds_nothing h.ciphers.1, by simp, h.work⟩, rfl⟩
  · exact Control.ext (Prod.ext rfl h.cursor.symm) rfl (Prod.ext rfl h.ciphers.2.symm) h.pool.symm rfl h.passed.symm

variable [Module F2 V] {K : Submodule F2 V}

namespace Contents.IsReal

/-! ## The equality tests -/

theorem sums_fourSum (h : X.IsReal D) (q : Fin 4 → Option (Cells net.roundShape J.cells)) :
    Sums X.words (equalityTest X.control (.inr q)) (fourSum X.real.2 q) := by
  rw [equalityTest, Sum.elim_inr, fourSum, fourSum]
  refine .sum _ fun j _ => ?_
  rcases q j with _ | c
  · exact .zero
  by_cases empty : X.real.1.1 c.1 = none
  · simpa [control, empty, h.real.word_eq_zero empty] using Sums.zero
  · simpa [control, empty] using Sums.reg (words_real empty)

theorem looksReal_iff (h : X.IsReal D) :
    LooksReal t X.control (fun i => Sums X.words (equalityTest X.control i) 0) ↔ Proper t D := by
  have outcomes : (fun q => Sums X.words (equalityTest X.control (.inr q)) 0) = (fourSum X.real.2 · = 0) := by
    ext q
    exact ⟨fun zero => (h.sums_fourSum q).2.symm.trans zero.2, (· ▸ h.sums_fourSum q)⟩
  constructor
  · intro looks
    obtain ⟨D', holds, proper⟩ := (looksProper_iff (T := X.real)).1 (outcomes ▸ looks.proper)
    rwa [← holds.filled.2, h.real.filled.2] at proper
  · refine fun proper => ⟨h.rests, fun w other named => ?_, outcomes ▸ looksProper_iff.2 ⟨D, h.real, proper⟩⟩
    obtain ⟨v, word⟩ := Option.ne_none_iff_exists'.1 (mt words_eq_none.1 named)
    exact h.zeroOrFresh other v word ▸ Sums.reg word

/-! ## The uniformity tests -/

omit [Module F2 V] in
theorem _root_.QuantumIdealCipher.Joint.Contents.words_cell {i : Fin J.cells} {e : net.Round V}
    (cell : X.real.cell i = some e) (p : net.roundShape.Part) : X.words (.real (i, p)) = some (e.word p) := by
  obtain ⟨tag, occupied, rfl⟩ := Option.map_eq_some_iff.1 cell
  exact words_real (c := (i, p)) (occupied ▸ Option.some_ne_none tag)

/-- A word of an entry passes its uniformity test if and only if it is free. -/
theorem uniform_iff (h : X.IsReal D) {i : Fin J.cells} {e : net.Round V} (cell : X.real.cell i = some e)
    (p : net.roundShape.Part) : (knowledge K X.words).Passes .uniformity (.reg (.real (i, p))) ↔ Free K D e p := by
  obtain ⟨⟨k, filled⟩, rfl⟩ := h.real.filled
  rw [Knowledge.uniformity_iff]
  -- Both sides ask for a linear form that is 1 on this word and 0 on all the others.
  refine exists_congr fun f => and_congr_right' ⟨fun values => ⟨?_, fun e' mem p' different => ?_⟩, ?_⟩
  · exact (values _ _ (words_cell cell p)).trans (Pi.single_eq_same ..)
  · obtain ⟨j, cell'⟩ := Table.mem_content.1 mem
    refine (values _ _ (words_cell cell' p')).trans (Pi.single_eq_of_ne ?_ _)
    rintro ⟨⟩
    exact different (by rw [Option.some.inj (cell'.symm.trans cell)])
  rintro ⟨one, others⟩ w v named
  by_cases own : w = .real (i, p)
  · rw [own, words_cell cell] at named
    rw [← Option.some.inj named, one, Form.reg_apply, ite_eq_left own]
  rw [Form.reg_apply, ite_eq_right own]
  by_cases stored : X.control.Stored w
  · obtain ⟨⟨j, p'⟩, rfl, occupied⟩ := stored
    obtain ⟨e', cell'⟩ : ∃ e', X.real.cell j = some e' :=
      Option.ne_none_iff_exists'.1 (mt Option.map_eq_none_iff.1 occupied)
    rw [← Option.some.inj ((words_cell cell' p').symm.trans named)]
    refine others e' (Table.mem_content.2 ⟨j, cell'⟩) p' ?_
    rintro ⟨⟩
    exact own (by rw [filled.distinct _ _ _ cell' cell])
  · rw [h.zeroOrFresh stored v named, map_zero]

theorem looksReduced_iff (h : X.IsReal D) :
    LooksReduced X.control (fun w => (knowledge K X.words).Passes .uniformity (.reg w)) ↔ Reduced K D := by
  have mem {e} : e ∈ D ↔ ∃ i, X.real.cell i = some e := h.real.filled.2 ▸ Table.mem_content
  constructor
  · rintro looks e he ⟨back, free⟩
    obtain ⟨i, cell⟩ := mem.1 he
    have occupied : X.real.1.1 i ≠ none := fun empty => by simp [Table.cell, empty] at cell
    exact looks.useful i occupied back fun l => (h.uniform_iff cell _).2 (free l)
  · refine fun reduced => ⟨fun w fresh a v known => ?_, fun i occupied back uniform => ?_⟩
    · simpa [dotProduct, Form.reg_apply] using known.1.1 w (words_eq_none.2 fresh)
    · obtain ⟨e, cell⟩ : ∃ e, X.real.cell i = some e :=
        Option.ne_none_iff_exists'.1 (mt Option.map_eq_none_iff.1 occupied)
      exact reduced e (mem.2 ⟨i, cell⟩) ⟨back, fun l => (h.uniform_iff cell _).1 (uniform l)⟩

/-! ## Both together -/

theorem admits_iff (h : X.IsReal D) : (J.check t).Admits K X.sketch ↔ Proper t D ∧ Reduced K D :=
  (admits_check_iff rfl).trans (and_congr h.looksReal_iff h.looksReduced_iff)

/-- **The check accepts a proper, reduced real database.** -/
theorem passes (h : X.IsReal D) (proper : Proper t D) (reduced : Reduced K D) :
    (J.check t).circuit.Moves K X.sketch (X.sketch (findings True True)) := by
  have moves := check_moves (K := K) (t := t) (m := X.sketch) rfl
  rwa [eq_true (h.looksReal_iff.2 proper), eq_true (h.looksReduced_iff.2 reduced)] at moves

end Contents.IsReal

/-- A state that passes the equality tests has the named words of a memory of the real world. -/
theorem LooksReal.exists_has {c : J.Control} {x : J.Register → V}
    (looks : LooksReal t c fun i => combine x (equalityTest c i) = 0) :
    ∃ (X : J.Contents V) (D : Set (net.Round V)), X.IsReal D ∧ X.sketch.Has (c, x) := by
  let stored (w : Cells net.roundShape J.cells) : V := if c.real.1.1 w.1 = none then 0 else x (.real w)
  have sums (q) : combine x (equalityTest c (.inr q)) = fourSum stored q := by
    rw [equalityTest, Sum.elim_inr, fourSum, fourSum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases q j with _ | w
    · simp
    · by_cases empty : c.real.1.1 w.1 = none <;> simp [stored, empty]
  obtain ⟨D, holds, -⟩ :=
    (looksProper_iff (t := t) (T := (c.real.1, stored))).1 (by simpa only [sums] using looks.proper)
  obtain ⟨X, real, rfl, words⟩ := looks.rests.exists_isReal holds
  refine ⟨X, D, real, rfl, fun w v (named : X.words w = some v) => ?_⟩
  by_cases entry : X.control.Stored w
  · obtain ⟨k, rfl, occupied⟩ := entry
    rw [← Option.some.inj ((Contents.words_real occupied).symm.trans named), words]
    exact (ite_eq_right occupied).symm
  · rw [real.zeroOrFresh entry v named]
    simpa [equalityTest] using looks.blank w entry (by simp [← Contents.words_eq_none, named])

/-- **The check accepts nothing else.** -/
theorem exists_real_of_accepts {z : J.Control × (J.Register → V)} (unchecked : z.1.passed = fun _ => false)
    (accepted : (J.check t).accepts K z) :
    ∃ (X : J.Contents V) (D : Set (net.Round V)), X.IsReal D ∧ X.sketch.Has z ∧ X.sketch.Describes K z := by
  obtain ⟨looksReal, looksReduced⟩ :=
    (admits_check_iff (m := .named z) unchecked).1 (Guard.accepts_iff_admits.1 accepted)
  simp only [Sketch.named, sums_some] at looksReal
  obtain ⟨X, D, real, has⟩ := looksReal.exists_has
  refine ⟨X, D, real, has, has.describes fun w unnamed => ?_⟩
  have fresh : z.1.Fresh w := (congrArg (Control.Fresh · w) has.control).mpr (Contents.words_eq_none.1 unnamed)
  exact (congrFun (passes_knowledge K _ z.2) _).mp (looksReduced.fresh w fresh)

end QuantumIdealCipher.Joint
