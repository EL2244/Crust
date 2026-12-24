import QuantumIdealCipher.Square.Accepted
import QuantumIdealCipher.Square.Transfer
import QuantumIdealCipher.Chains.Universe

/-! # Every accepted state lies in a universe

A symbolic state that passes the check holds a reduced database. That database presents a universe, which is a choice of
total round functions, and in that universe it is exactly what the compressed oracle holds. So it is enough to go around
the square in a universe (`Recognizes.commutes`). -/

noncomputable section
namespace QuantumIdealCipher.Joint
variable {net : Network} {J : Joint net} {t : ℕ} {P V : Type} [Fintype P] [DecidableEq P] [AddCommGroup V]
  {X : J.Contents V} {D : Set (net.Round V)}

variable (J) in
/-- The symmetries up to which the square commutes: reordering the real table, and changing any unused dice. -/
inductive Reorderings : Symmetries J.Control J.Register
  | intro {V : Type} [AddCommGroup V] {X Y : J.Contents V} {D : Set (net.Round V)} {π : Equiv.Perm (Fin J.cells)}
      (before : X.IsReal D) (after : Y.IsReal D) (reorders : Y.real.Reorders X.real π) :
      Reorderings X.control Y.control (Register.reorder π 1 1)

/-- A condition on a universe and on what the distinguisher knows in it. -/
abbrev Condition (net : Network) : Type 1 :=
  ∀ ⦃V : Type⦄ [AddCommGroup V] [Module F2 V], Oracle net.roundShape V → Submodule F2 V → Prop

/-- The real database is proper, with at most `t` entries. -/
def ProperAt (t : ℕ) : Condition net := fun _ _ _ F K => Proper t (F.held K)

/-- The guard accepts only real databases, and among those exactly the ones that satisfy a condition. -/
structure Recognizes (g : Guard J.Control J.Register) (ok : Condition net) : Prop where
  checks : ∀ (K : Submodule F2 FormalSum) z, g.accepts K z → ∃ t, (J.check t).accepts K z
  sound : ∀ {V : Type} [AddCommGroup V] [Module F2 V] {F : Oracle net.roundShape V} {K} {X : J.Contents V},
    Generic F → K.FG → X.IsReal (F.held K) → g.Admits K X.sketch → ok F K
  complete : ∀ {V : Type} [AddCommGroup V] [Module F2 V] {F : Oracle net.roundShape V} {K} {X : J.Contents V},
    Generic F → K.FG → X.IsReal (F.held K) → ok F K → g.Approves K X.sketch

theorem recognizes_check : Recognizes (J.check t) (ProperAt t) where
  checks _ _ accepted := ⟨t, accepted⟩
  sound _ _ real admits := (real.admits_iff.1 admits).1
  complete {_ _ _ F K _} _ _ real proper :=
    ⟨_, real.passes proper (F.reduced_held K), by simp [check, Contents.control, findings]⟩

/-- The entries in the real table of a symbolic state. -/
def realEntries (z : J.Control × (J.Register → V)) : Set (net.Round V) :=
  {e | ∃ i, z.1.real.1.1 i = some e.tag ∧ ∀ p, z.2 (.real (i, p)) = e.word p}

theorem Contents.IsReal.eq_realEntries (h : X.IsReal D) {z} (has : X.sketch.Has z) : D = realEntries z := by
  ext e
  rw [← h.real.filled.2, Finset.mem_coe, Table.mem_content, realEntries, has.control]
  refine exists_congr fun i => ?_
  cases tag : X.real.1.1 i with
  | none => simp [Table.cell, control, tag]
  | some _ =>
    have word (p) : z.2 (.real (i, p)) = X.real.2 (i, p) := has.word _ _ (words_real (by simp [tag]))
    simp [Table.cell, control, tag, word, Entry.ext_iff, funext_iff]

variable [Module F2 V] {K : Submodule F2 V}

theorem realEntries_mapWords {V' : Type} [AddCommGroup V'] [Module F2 V'] (ι : V →ₗ[F2] V')
    (z : J.Control × (J.Register → V)) : realEntries (mapWords ι z) = Entry.map ι '' realEntries z := by
  ext e
  constructor
  · rintro ⟨i, tag, word⟩
    exact ⟨⟨e.tag, fun p => z.2 (.real (i, p))⟩, ⟨i, tag, fun _ => rfl⟩, Entry.ext rfl (funext word)⟩
  · rintro ⟨w, ⟨i, tag, word⟩, rfl⟩
    exact ⟨i, tag, fun p => congrArg ι (word p)⟩

/-- An accepted symbolic state is, after a change of space, the memory of the real world in some universe. -/
theorem exists_universe {U : Submodule F2 V} {z : J.Control × (J.Register → V)} (fg : U.FG) (hK : K ≤ U)
    (inside : ∀ w, z.2 w ∈ U) (unchecked : z.1.passed = fun _ => false) (accepted : (J.check t).accepts K z) :
    ∃ (V' : Type) (_ : AddCommGroup V') (_ : Module F2 V') (ι : V →ₗ[F2] V') (F : Oracle net.roundShape V')
      (X : J.Contents V'),
      Set.InjOn ι U ∧ Generic F ∧ X.IsReal (F.held (K.map ι)) ∧ X.sketch.Describes (K.map ι) (mapWords ι z) := by
  obtain ⟨X, D, real, has, describes⟩ := exists_real_of_accepts unchecked accepted
  obtain ⟨proper, reduced⟩ := real.admits_iff.1 ((describes.accepts_iff _).1 accepted)
  obtain rfl := real.eq_realEntries has
  have words : ∀ e ∈ realEntries z, ∀ p, e.word p ∈ U := fun _ ⟨_, _, word⟩ p => word p ▸ inside _
  obtain ⟨V', _, _, ι, F, injective, generic, held⟩ := exists_generic fg hK words proper.database reduced
  -- The image of the state is accepted too, and it holds the image of the database.
  obtain ⟨X', D', real', has', describes'⟩ :=
    exists_real_of_accepts (z := mapWords ι z) unchecked ((accepts_mapWords injective hK _ inside).trans accepted)
  rw [real'.eq_realEntries has', realEntries_mapWords, ← held] at real'
  exact ⟨V', _, _, ι, F, X', injective, generic, real', describes'⟩

/-- In the universe `F`, the square closes on the query `x` and the memory `X` of the real world. -/
structure Closes (sq : Square P J.Control J.Register) (F : Oracle net.roundShape V) (K : Submodule F2 V) (x : P → V)
    (X : J.Contents V) : Prop where
  /-- Going around the square brings back the query and the database. -/
  around : ∃ Y : J.Contents V, Y.Holds (F.held (withWords K x)) ∅ ∅ ∧
    sq.around.Moves K (.called x X.sketch) (.called x Y.sketch)
  /-- The next guard accepts the memory that the real circuit leaves. -/
  next : ∃ x' m, sq.real.Moves K (.called x X.sketch) (.called x' m) ∧ sq.next.Approves (withWords K x') m

variable {sq : Square P J.Control J.Register} {ok : Condition net}

/-- If the square closes on a sketch, it commutes on every state that the sketch describes. -/
theorem Closes.commutesAt {F : Oracle net.roundShape V} {x : P → V} {z} (closes : Closes sq F K x X)
    (real : X.IsReal (F.held (withWords K x))) (start : (Sketch.called x X.sketch).Describes K z)
    (approves : ∀ Y : J.Contents V, Y.IsReal (F.held (withWords K x)) → sq.guard.Approves (withWords K x) Y.sketch) :
    sq.CommutesAt J.Reorderings K z := by
  obtain ⟨⟨Y, holds, around⟩, x', m, answers, next⟩ := closes
  have returned : (Sketch.called x Y.sketch).Describes K (sq.around.run K z) := around.known_run start
  have answered : (Sketch.called x' m).Describes K (sq.real.run K z) := answers.known_run start
  have height : X.height = Y.height := real.height_eq holds ⟨_, around⟩
  have again : Y.IsReal _ := ⟨holds, height ▸ real.level⟩
  refine ⟨?_, (returned.accepts_iff _).2 (approves Y again).besideQuery, (answered.accepts_iff _).2 next.besideQuery⟩
  obtain ⟨π, reorders⟩ := real.real.exists_reorders again.real
  refine ⟨.sumCongr (.refl P) (Register.reorder π 1 1), ⟨_, ?_, rfl⟩, start.fixes returned (funext ?_)⟩
  · rw [start.control, returned.control]
    exact ⟨real, again, reorders⟩
  · rintro (i | w)
    · rfl
    · exact Contents.words_reorder reorders (real.rounds.reorders_of_empty again.rounds)
        (real.ciphers.reorders_of_empty again.ciphers) height.symm w

/-- **It is enough to go around the square in a universe.** -/
theorem Recognizes.commutes (h : Recognizes sq.guard ok) {C₀ : Set J.Control}
    (unchecked : ∀ c ∈ C₀, c.passed = fun _ => false)
    (closes : ∀ {V : Type} [AddCommGroup V] [Module F2 V] {F : Oracle net.roundShape V} {K x} {X : J.Contents V},
      Generic F → K.FG → ok F (withWords K x) → X.IsReal (F.held (withWords K x)) → Closes sq F K x X) :
    sq.Commutes J.Reorderings C₀ := by
  intro K fg z start accepted
  obtain ⟨U, finite, hK, inside⟩ : ∃ U : Submodule F2 FormalSum, U.FG ∧ K ≤ U ∧ ∀ w, z.2 w ∈ U :=
    ⟨withWords K z.2, withWords_fg fg _, le_sup_left, mem_withWords _⟩
  obtain ⟨x, m, rfl⟩ : ∃ x, ∃ m : _ × _, z = (m.1, Sum.elim x m.2) := ⟨z.2 ∘ .inl, (z.1, z.2 ∘ .inr), by simp⟩
  have known : withWords K x ≤ U := withWords_le hK fun i => inside (.inl i)
  -- Move the memory `m` into a universe. The guard accepts it there, so the condition holds.
  rw [Guard.accepts_besideQuery] at accepted
  obtain ⟨t, checked⟩ := h.checks _ _ accepted
  obtain ⟨V, _, _, ι, F, X, injective, generic, real, describes⟩ :=
    exists_universe finite known (fun w => inside (.inr w)) (unchecked _ start) checked
  rw [← accepts_mapWords injective known _ fun w => inside (.inr w), describes.accepts_iff] at accepted
  rw [map_withWords] at real describes accepted
  have fg' := withWords_fg (fg.map ι) (ι ∘ x)
  have fine : ok F _ := h.sound generic fg' real accepted
  have image : mapWords ι (m.1, Sum.elim x m.2) = ((mapWords ι m).1, Sum.elim (ι ∘ x) (mapWords ι m).2) :=
    Prod.ext rfl (funext fun i => by cases i <;> rfl)
  refine .of_mapWords injective hK inside ?_
  rw [image]
  exact (closes generic (fg.map ι) fine real).commutesAt real describes.besideQuery
    fun _ again => h.complete generic fg' again fine

end QuantumIdealCipher.Joint
