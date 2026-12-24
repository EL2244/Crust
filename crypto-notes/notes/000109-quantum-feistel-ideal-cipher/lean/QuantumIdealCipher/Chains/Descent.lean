import QuantumIdealCipher.Chains.FreeCoordinates

/-! # A stripped database lies in every closed presentation

It lies somewhere in the tower of extensions of that presentation, and each extension can be undone (Lemma 11.6 (c)).
First cut every completed cycle back to its old chain and the two entries next to it. Then remove these, which have
become useless. Neither step can take anything from a stripped database.

This takes the place of the uniqueness of normal forms, which the paper gets from Newman's lemma. -/

noncomputable section
namespace QuantumIdealCipher.Database
open LinearMap
variable {net : Network} {V : Type} [AddCommGroup V] [Module F2 V] {F : Oracle net.roundShape V} {A I : Database net V}
  {Z : Cycle F} {j : Fin net.r} {c : ℕ} {K : Submodule F2 V} {f : V →ₗ[F2] F2} {allowed : Arc net → Prop} {β : Arc net}

/-! ## What an extension adds can be removed -/

/-- The coefficient of an interior variable is a witness, in any part of the extension. -/
theorem witness_of_isolates (hf : Z.Isolates A.space f c) (sub : I.Sub ((A.extend F).withSpace A.space)) :
    I.Witness Z c f where
  toMarks := hf.toMarks
  space := sub.space.trans hf.space
  rounds w hw off := by
    obtain ⟨Z', hZ', j, rfl⟩ := sub.rounds hw
    exact (hf.others Z' hZ' fun same => off j (same ▸ rfl)).round j
  ciphers e he off := by
    obtain ⟨Z', hZ', rfl⟩ := sub.ciphers he
    exact (hf.others Z' hZ' fun same => off (same ▸ rfl)).cipher

/-- So the old chain, with the entries next to it, supports its completion. -/
theorem Admissible.supports_prolonged (h : A.Admissible F) (hZ : Z.Touches A.space) (prolongs : β.Prolongs (A.chain Z))
    (sub : I.Sub ((A.extend F).withSpace A.space)) : I.Supports Z β := by
  have := net.bounds
  have := (h.isChain hZ).short
  intro c _ _
  obtain ⟨f, isolates⟩ := h.exists_isolates hZ (c := c) (by omega)
  exact ⟨f, witness_of_isolates isolates sub⟩

/-- An entry next to a chain has a known point, and the coefficient of its variable detects its answer. -/
theorem Admissible.detects_answer (h : A.Admissible F) (hZ : Z.Touches A.space) (hf : A.Detects F f (Z.round j))
    (near : (A.chain Z).NearRound j) (new : Z.round j ∉ A.rounds) :
    ∃ back, ((Z.round j).point back).In (ker f) ∧ f ((Z.round j).answer back 0) = 1 := by
  replace near := near.resolve_left (mt (h.round_mem_iff hZ).2 new)
  obtain ⟨back, boundary⟩ := net.exists_far (P := (A.chain Z).Boundary j) (j := j) (by omega)
  have marks := hf.marks Z hZ j _ rfl boundary
  exact ⟨back, marks.near.point, marks.answer 0⟩

/-- Each cycle with a known vertex is complete, or may be cut back to its chain and the entries next to it. -/
def Undoable (A : Database net V) (F : Oracle net.roundShape V) (allowed : Arc net → Prop) : Prop :=
  ∀ Z : Cycle F, Z.Touches A.space → A.Complete Z ∨ ∀ β : Arc net, β.Prolongs (A.chain Z) → allowed β

/-- Every cipher entry lies on a complete cycle, as in the real world. -/
def Real (A : Database net V) (F : Oracle net.roundShape V) : Prop :=
  ∀ Z : Cycle F, Z.cipher ∈ A.ciphers → Z ∈ cycles F A.rounds

/-- This is why the ideal world allows arcs of five rounds: three, and one more at each end. -/
theorem Closed.undoable (h : A.Closed F) : A.Undoable F (·.Short (net.d + 3)) := by
  have := net.bounds
  refine fun Z hZ => (h.complete_or_short hZ).imp_right fun short β prolongs => ?_
  show β.Short _
  omega

theorem Admissible.undoable (h : A.Admissible F) (real : A.Real F) : A.Undoable F (¬ ·.Wraps) := by
  intro Z hZ
  by_cases wraps : (A.chain Z).Wraps
  · have cipher := (h.isChain hZ).wraps wraps
    exact .inl ⟨real Z cipher, cipher⟩
  · exact .inr fun β prolongs (_ : β.Wraps) => by omega

theorem real_extend : (A.extend F).Real F := fun _ mem => mem_cycles_extend (cipher_mem_extend.1 mem)

/-! ## Undoing one extension -/

/-- A stripped part of an extension has no interior entry. -/
theorem Stripped.no_interior (hI : I.Stripped F allowed) (h : A.Admissible F) (undoable : A.Undoable F allowed)
    (sub : I.Sub ((A.extend F).withSpace A.space)) (hZ : Z.Touches A.space) :
    (∀ j : Fin net.r, Z.round j ∈ I.rounds → (A.chain Z).NearRound j) ∧
      (Z.cipher ∈ I.ciphers → Z.cipher ∈ A.ciphers) := by
  obtain complete | mayCut := undoable Z hZ
  · exact ⟨fun j _ => .inl ((h.round_mem_iff hZ).1 (complete.rounds j)), fun _ => complete.cipher⟩
  have := net.bounds
  have := (h.isChain hZ).short
  obtain ⟨β, prolongs⟩ := (A.chain Z).exists_prolonged
  have within : I.Within Z β := hI.cut Z β (mayCut β prolongs) (h.supports_prolonged hZ prolongs sub)
  refine ⟨fun j mem => ?_, fun mem => (h.isChain hZ).wraps ?_⟩
  · have := within.round j mem
    omega
  · have := within.cipher mem
    omega

/-- Nor has it a boundary entry, which would be useless. -/
theorem Stripped.sub_of_extend (hI : I.Stripped F allowed) (h : A.Admissible F) (undoable : A.Undoable F allowed)
    (sub : I.Sub ((A.extend F).withSpace A.space)) : I.Sub A := by
  have near {Z : Cycle F} (hZ : Z.Touches A.space) := (hI.no_interior h undoable sub hZ).1
  have ciphers : I.ciphers ⊆ A.ciphers := by
    intro e he
    obtain ⟨Z, hZ, rfl⟩ := sub.ciphers he
    exact (hI.no_interior h undoable sub hZ).2 he
  refine ⟨sub.space, fun w hw => by_contra fun new => ?_, ciphers⟩
  obtain ⟨Z, hZ, j, rfl⟩ := sub.rounds hw
  obtain ⟨f, detects⟩ := h.exists_detects (Z.round j)
  obtain ⟨back, point, answer⟩ := h.detects_answer hZ detects (near hZ j hw) new
  have outside : I.space ⊔ spanOf I.ciphers ≤ A.space :=
    sup_le sub.space (spanOf_le.2 fun e he => h.ciphers_in e (ciphers he))
  refine hI.rounds _ hw (useless_round (outside.trans detects.space) point answer fun w' hw' other => ?_)
  obtain ⟨Z', hZ', j', rfl⟩ := sub.rounds hw'
  exact h.near_in_ker detects hZ' (near hZ' j' hw') other

/-! ## Descending the tower -/

/-- Finitely many true entries. -/
structure FiniteIn (I : Database net V) (F : Oracle net.roundShape V) : Prop where
  rounds : I.rounds.Finite
  ciphers : I.ciphers.Finite
  rounds_mem : I.rounds ⊆ F.entries
  ciphers_mem : I.ciphers ⊆ F.cipher.entries

theorem Presents.finiteIn (h : A.Presents F) (K : Submodule F2 V) : (A.withSpace K).FiniteIn F :=
  ⟨(finite_in h.fg).subset h.rounds_in, (finite_in h.fg).subset h.ciphers_in, h.rounds_mem, h.ciphers_mem⟩

/-- True entries whose words are known lie in the next extension. -/
theorem FiniteIn.sub_extend (h : I.FiniteIn F) (le : I.space ≤ A.space)
    (known : spanOf I.rounds ⊔ spanOf I.ciphers ≤ A.space) : I.Sub ((A.extend F).withSpace A.space) where
  space := le
  rounds w hw := mem_roundsOf_touching (h.rounds_mem hw) ((spanOf_le.1 (le_sup_left.trans known) w hw).point false)
  ciphers e he := by
    obtain ⟨Z, rfl⟩ := Cycle.exists_of_cipher (h.ciphers_mem he)
    exact ⟨Z, Cycle.touches_of_cipher_point ((spanOf_le.1 (le_sup_right.trans known) _ he).point false), rfl⟩

/-- A stripped database lies in a presentation if all the extensions in its tower can be undone. -/
theorem Stripped.sub (hI : I.Stripped F allowed) (finite : I.FiniteIn F) (h : A.Admissible F) (le : I.space ≤ A.space)
    (undoable : A.Undoable F allowed) (above : ∀ B : Database net V, B.Admissible F → (B.extend F).Undoable F allowed) :
    I.Sub A := by
  refine h.descend (P := fun B => I.space ≤ B.space → B.Undoable F allowed → I.Sub B)
    ((spanOf_fg finite.rounds).sup (spanOf_fg finite.ciphers)) ?_ ?_ le undoable
  · intro B hB known le undoable
    exact hI.sub_of_extend hB undoable (finite.sub_extend le known)
  · intro B hB ih le undoable
    have sub : I.Sub (B.extend F) := ih (le.trans le_reach) (above B hB)
    exact hI.sub_of_extend hB undoable ⟨le, sub.rounds, sub.ciphers⟩

/-- A database that is stripped by the rules of the ideal world lies in every closed presentation. -/
theorem Stripped.sub_closed (hI : I.Stripped F (·.Short (net.d + 3))) (finite : I.FiniteIn F) (h : A.Closed F)
    (le : I.space ≤ A.space) : I.Sub A :=
  hI.sub finite h.toAdmissible le h.undoable fun _ hB => hB.closed_extend.undoable

/-- The real table lies in every presentation whose cipher entries are all on complete cycles. -/
theorem Admissible.held_subset (h : A.Admissible F) (real : A.Real F) (le : K ≤ A.space) : F.held K ⊆ A.rounds := by
  rintro w ⟨R, mem, finite, reduced, hw⟩
  have sub : (Database.mk K R ∅).Sub A :=
    (stripped_of_reduced reduced).sub ⟨finite, Set.finite_empty, mem, Set.empty_subset _⟩ h le (h.undoable real)
      fun _ hB => hB.admissible_extend.undoable real_extend
  exact sub.rounds hw

/-- The cipher's table lies in every closed presentation. -/
theorem Closed.held_subset_ciphers (h : A.Closed F) (le : K ≤ A.space) : F.cipher.held K ⊆ A.ciphers := by
  rintro e ⟨H, mem, finite, reduced, he⟩
  have sub : (Database.mk K ∅ H).Sub A :=
    (stripped_of_reduced_ciphers reduced).sub_closed ⟨Set.finite_empty, finite, Set.empty_subset _, mem⟩ h le
  exact sub.ciphers he

end QuantumIdealCipher.Database
