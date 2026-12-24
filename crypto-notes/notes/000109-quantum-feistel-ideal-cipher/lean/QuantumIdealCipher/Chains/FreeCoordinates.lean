import QuantumIdealCipher.Chains.Extensions
import QuantumIdealCipher.Chains.Unravel

/-! # Free coordinates, and databases from which nothing can be removed

There are two ways to make a database smaller (Definition 11.3). One removes a useless entry. The other cuts a cycle
back to a supporting arc, off which all its coordinates are free. A database is stripped if neither is possible.

In this file the space of a database is just the span `K` of the words known outside it. -/

noncomputable section
namespace QuantumIdealCipher
open LinearMap
variable {net : Network} {V : Type} [AddCommGroup V] [Module F2 V] {F : Oracle net.roundShape V} {A B : Database net V}
  {Z Z' : Cycle F} {j : Fin net.r} {c : ℕ} {back : Bool} {α β : Arc net} {K U : Submodule F2 V} {f : V →ₗ[F2] F2}

/-! ## Recognizing useless entries -/

/-- A round entry is useless if a functional detects its answer and nothing else. -/
theorem useless_round {R : Set (net.Round V)} {w : net.Round V} (hK : K ≤ ker f) (point : (w.point back).In (ker f))
    (answer : f (w.answer back 0) = 1) (others : ∀ w' ∈ R, w' ≠ w → w'.In (ker f)) : Useless K R w := by
  refine ⟨back, fun l => ?_⟩
  obtain rfl : l = 0 := Subsingleton.elim _ _
  refine ⟨f, hK, answer, fun w' hw' p ne => ?_⟩
  obtain rfl | other := eq_or_ne w' w
  · obtain ⟨i, rfl⟩ | ⟨l, rfl⟩ := net.roundShape.asked_or_answered back p
    exacts [point i, (ne (by rw [Subsingleton.elim l 0])).elim]
  · exact others w' hw' other p

/-- A cipher entry is useless if there is such a functional for each coordinate at one end. -/
theorem useless_cipher {H : Set (net.Cipher V)} (back : Bool)
    (free : ∀ l : Fin net.d, ∃ f : V →ₗ[F2] F2,
      K ≤ ker f ∧ Z.Marks f (net.outer (!back) + l) ∧ ∀ e ∈ H, Z.cipher ≠ e → e.In (ker f)) :
    Useless K H Z.cipher := by
  refine ⟨back, fun l => ?_⟩
  obtain ⟨f, hK, marks, others⟩ := free l
  refine ⟨f, hK, (congrArg f (Z.cipher_answer back l)).trans marks.one, fun e he p ne => ?_⟩
  obtain other | rfl := ne_or_eq Z.cipher e
  · exact others e he other p
  obtain _ | ⟨b, l'⟩ := p
  · exact marks.mask
  -- Every other word of the entry is another coordinate.
  refine marks.zero _ fun (same : net.outer b + l'.val = net.outer (!back) + l.val) => ne ?_
  have := net.bounds
  have : l.val < net.d ∧ l'.val < net.d := ⟨l.2, l'.2⟩
  cases b <;> cases back <;> simp [Network.outer, Shape.answered, Fin.ext_iff] at same ⊢ <;> omega

/-- The first coordinate of a round is a word of the entry before it. -/
theorem Cycle.first_mem (start : Z.VertexIn U 0) (before : ∀ i : Fin net.r, j.val = i + 1 → (Z.round i).In U) :
    Z.x j ∈ U := by
  have := net.bounds
  by_cases first : j.val = 0
  · exact start.x _ (Nat.zero_le _) (by omega)
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero first
  have previous := round_in_iff.1 (before ⟨i, by omega⟩ hi)
  simp only [Entry.sideWord, Trace.round_word, Trace.side] at previous
  rw [hi]
  split_ifs at previous
  exacts [previous.1, previous.2]

/-- The last coordinate of a round is, up to the key, a word of the entry after it. -/
theorem Cycle.last_mem (finish : Z.VertexIn U net.r) (after : ∀ i : Fin net.r, i.val = j + 1 → (Z.round i).In U) :
    Z.x (j + net.d) ∈ U := by
  have := net.bounds
  by_cases last : j.val + 1 = net.r
  · exact finish.x _ (by omega) (by omega)
  have next := (round_in_iff.1 (after ⟨j + 1, by omega⟩ rfl)).1
  rcases net.d_eq with d | d <;> simpa [Trace.side, d, U.add_mem_iff_left finish.mask] using next

/-- So the answer of a round entry is determined by its neighbours on a cycle. -/
theorem Cycle.answer_mem (cipher : Z.cipher.In U)
    (beside : ∀ i : Fin net.r, j.val = i + 1 ∨ i.val = j + 1 → (Z.round i).In U) (back : Bool) :
    (Z.round j).answer back 0 ∈ U := by
  obtain ⟨start, finish⟩ := cipher_in_iff.1 cipher
  have first : Z.x j ∈ U := first_mem start fun i next => beside i (.inl next)
  have last : Z.x (j + net.d) ∈ U := last_mem finish fun i next => beside i (.inr next)
  rcases net.d_eq with d | d <;> rw [d] at last <;> cases back <;>
    simp [Entry.answer, Shape.answered, Trace.side, d, U.add_mem, first, last, start.mask]

namespace Database

/-! ## Supporting arcs -/

/-- The database, with `K` as the words known outside it. -/
@[reducible] def withSpace (A : Database net V) (K : Submodule F2 V) : Database net V := ⟨K, A.rounds, A.ciphers⟩

/-- One database is part of another. -/
structure Sub (A B : Database net V) : Prop where
  space : A.space ≤ B.space
  rounds : A.rounds ⊆ B.rounds
  ciphers : A.ciphers ⊆ B.ciphers

/-- The functional shows that the coordinate `c` of `Z` is independent of its other coordinates and of everything off
`Z` (Definition 11.1). -/
structure Witness (A : Database net V) (Z : Cycle F) (c : ℕ) (f : V →ₗ[F2] F2) : Prop extends Z.Marks f c where
  space : A.space ≤ ker f
  rounds : ∀ w ∈ A.rounds, (∀ j, Z.round j ≠ w) → w.In (ker f)
  ciphers : ∀ e ∈ A.ciphers, Z.cipher ≠ e → e.In (ker f)

/-- A coordinate is free if it has a witness. -/
def FreeCoordinate (A : Database net V) (Z : Cycle F) (c : ℕ) : Prop := ∃ f, A.Witness Z c f

/-- All coordinates off the arc are free. -/
def Supports (A : Database net V) (Z : Cycle F) (α : Arc net) : Prop :=
  ∀ c < net.r + net.d, ¬ α.Has c → A.FreeCoordinate Z c

theorem Witness.mono (h : B.Witness Z c f) (sub : A.Sub B) : A.Witness Z c f where
  toMarks := h.toMarks
  space := sub.space.trans h.space
  rounds w hw := h.rounds w (sub.rounds hw)
  ciphers e he := h.ciphers e (sub.ciphers he)

theorem Supports.mono (h : B.Supports Z α) (sub : A.Sub B) : A.Supports Z α :=
  fun c lt off => (h c lt off).imp fun _ witness => witness.mono sub

/-- Part of Lemma 11.2. A witness vanishes on the round entries in which its coordinate does not occur. -/
theorem Witness.round_in_of (hf : A.Witness Z c f) {w : net.Round V} (hw : w ∈ A.rounds)
    (off : ∀ j : Fin net.r, Z.round j = w → c < j ∨ j + net.d < c) : w.In (ker f) := by
  by_cases onCycle : ∃ j, Z.round j = w
  · obtain ⟨j, rfl⟩ := onCycle
    exact hf.round_in (off j rfl)
  · exact hf.rounds w hw fun j same => onCycle ⟨j, same⟩

/-- The same for cipher entries. -/
theorem Witness.cipher_in_of (hf : A.Witness Z c f) {e : net.Cipher V} (he : e ∈ A.ciphers)
    (off : Z.cipher = e → net.d ≤ c ∧ c < net.r) : e.In (ker f) := by
  obtain rfl | other := eq_or_ne Z.cipher e
  exacts [hf.cipher_in (off rfl).1 (off rfl).2, hf.ciphers e he other]

/-- **Lemma 11.4 (b).** An entry that can be cut from one cycle lies on no other complete cycle. Its answer involves a
free coordinate, and on another cycle its neighbours would determine that answer. -/
theorem Supports.eq_of_round (h : A.Supports Z α) (allowed : α.Wraps → α.Short (net.d + 3)) (off : ¬ α.HasRound j)
    (complete : A.Complete Z') (same : Z'.round j = Z.round j) : Z' = Z := by
  have := net.bounds
  obtain ⟨back, lt, off⟩ := net.exists_far (P := fun c => c < net.r + net.d ∧ ¬ α.Has c) (j := j) (by omega)
  obtain ⟨f, witness⟩ := h _ lt off
  by_contra other
  have cipher : Z'.cipher.In (ker f) := witness.ciphers _ complete.cipher fun e => other (Cycle.eq_of_cipher e.symm)
  have neighbours (i : Fin net.r) (next : j.val = i + 1 ∨ i.val = j + 1) : (Z'.round i).In (ker f) := by
    refine witness.rounds _ (complete.rounds i) fun i' shared => other ?_
    obtain rfl := Cycle.position_eq shared
    exact Cycle.eq_of_rounds next shared.symm same
  have zero : f ((Z.round j).answer back 0) = 0 := same ▸ Z'.answer_mem cipher neighbours back
  exact zero_ne_one (zero.symm.trans (witness.answer 0))

/-! ## Databases with no useless entry -/

/-- No entry is useless. -/
structure NoUseless (A : Database net V) : Prop where
  rounds : Reduced (A.space ⊔ spanOf A.ciphers) A.rounds
  ciphers : Reduced (A.space ⊔ spanOf A.rounds) A.ciphers

/-- A free coordinate at one end of a round entry occurs in another entry. -/
theorem NoUseless.occurs_again (h : A.NoUseless) (mem : Z.round j ∈ A.rounds) (back : Bool) (far : c = net.far back j)
    (free : A.FreeCoordinate Z c) :
    (∃ i : Fin net.r, Z.round i ∈ A.rounds ∧ i.val ≠ j ∧ i ≤ c ∧ c ≤ i + net.d) ∨
      (c < net.d ∨ net.r ≤ c) ∧ Z.cipher ∈ A.ciphers := by
  obtain ⟨f, witness⟩ := free
  by_contra alone
  have ciphers : spanOf A.ciphers ≤ ker f := spanOf_le.2 fun e he => witness.cipher_in_of he fun same =>
    by_contra fun _ => alone (.inr ⟨by omega, same ▸ he⟩)
  have rounds (w) (hw : w ∈ A.rounds) (other : w ≠ Z.round j) : w.In (ker f) := by
    refine witness.round_in_of hw ?_
    rintro i rfl
    exact by_contra fun _ => alone (.inl ⟨i, hw, fun same => other (by rw [Fin.ext same]), by omega⟩)
  subst far
  exact h.rounds _ mem (useless_round (sup_le witness.space ciphers) witness.near.point (witness.answer 0) rounds)

/-- If all the coordinates at one end of a cipher entry are free, one of them occurs in a round entry. -/
theorem NoUseless.end_occurs_again (h : A.NoUseless) (mem : Z.cipher ∈ A.ciphers) (back : Bool) {level : ℕ}
    (outer : level = net.outer (!back)) (free : ∀ l < net.d, A.FreeCoordinate Z (level + l)) :
    ∃ i : Fin net.r, Z.round i ∈ A.rounds ∧ i < level + net.d ∧ level ≤ i + net.d := by
  subst outer
  by_contra alone
  refine h.ciphers _ mem (useless_cipher back fun l => ?_)
  obtain ⟨f, witness⟩ := free l l.2
  have rounds : spanOf A.rounds ≤ ker f := spanOf_le.2 fun w hw => witness.round_in_of hw fun i same =>
    by_contra fun _ => alone ⟨i, same ▸ hw, by omega⟩
  exact ⟨f, sup_le witness.space rounds, witness.toMarks, witness.ciphers⟩

/-- These two facts are all that the counting in `Unravel` needs. -/
theorem NoUseless.pinned (h : A.NoUseless) (supports : A.Supports Z α) :
    α.Pinned (fun j => ∃ i : Fin net.r, i.val = j ∧ Z.round i ∈ A.rounds) (Z.cipher ∈ A.ciphers) where
  lt := fun _ ⟨i, same, _⟩ => same ▸ i.2
  right := by
    rintro _ ⟨j, rfl, mem⟩ off
    obtain ⟨i, present, _⟩ | ⟨_, cipher⟩ :=
      h.occurs_again (c := j + net.d) mem false rfl (supports _ (by omega) off)
    exacts [.inl ⟨i, ⟨i, rfl, present⟩, by omega⟩, .inr ⟨by omega, cipher⟩]
  left := by
    rintro _ ⟨j, rfl, mem⟩ off
    obtain ⟨i, present, _⟩ | ⟨_, cipher⟩ := h.occurs_again (c := j) mem true rfl (supports _ (by omega) off)
    exacts [.inl ⟨i, ⟨i, rfl, present⟩, by omega⟩, .inr ⟨by omega, cipher⟩]
  output mem _ _ := by
    obtain ⟨i, present, _⟩ :=
      h.end_occurs_again mem false (level := net.r) rfl fun l _ => supports _ (by omega) (by omega)
    exact ⟨i, ⟨i, rfl, present⟩, by omega⟩
  input mem _ _ := by
    obtain ⟨i, present, _⟩ := h.end_occurs_again mem true (level := 0) rfl fun l _ => supports _ (by omega) (by omega)
    exact ⟨i, ⟨i, rfl, present⟩, by omega⟩

/-- If no entry is useless, a cycle that has been cut back to a short arc lies on every short arc that supports it. -/
theorem NoUseless.within (h : A.NoUseless) (supports : A.Supports Z α) (hα : α.Short (net.d + 3))
    (hβ : β.Short (net.d + 3)) (within : A.Within Z β) : A.Within Z α := by
  obtain ⟨rounds, cipher⟩ :=
    (h.pinned supports).unravel hα hβ (fun _ ⟨i, same, mem⟩ => same ▸ within.round i mem) within.cipher
  exact ⟨fun j mem => rounds j ⟨j, rfl, mem⟩, cipher⟩

/-! ## Stripped databases -/

/-- Nothing can be removed: no entry is useless, and no cycle can be cut back to an arc of the allowed kind. The ideal
world allows the short arcs, and the real world those without the cipher entry. -/
structure Stripped (A : Database net V) (F : Oracle net.roundShape V) (allowed : Arc net → Prop) : Prop
    extends A.NoUseless where
  cut : ∀ (Z : Cycle F) α, allowed α → A.Supports Z α → A.Within Z α

/-- The table of a compressed oracle for the round functions is stripped, by the rules of the real world. -/
theorem stripped_of_reduced {R : Set (net.Round V)} (h : Reduced K R) : (Database.mk K R ∅).Stripped F (¬ ·.Wraps) := by
  have noUseless : (Database.mk K R ∅).NoUseless := ⟨h.mono le_sup_left, fun _ he => he.elim⟩
  refine ⟨noUseless, fun Z α straight supports => ⟨fun j mem => ?_, fun he => he.elim⟩⟩
  exact (noUseless.pinned supports).of_no_cipher straight id ⟨j, rfl, mem⟩

/-- The table of a compressed oracle for the cipher is stripped, by the rules of the ideal world. -/
theorem stripped_of_reduced_ciphers {H : Set (net.Cipher V)} (h : Reduced K H) :
    (Database.mk K ∅ H).Stripped F (·.Short (net.d + 3)) := by
  have := net.bounds
  have noUseless : (Database.mk K ∅ H).NoUseless := ⟨fun _ hw => hw.elim, h.mono le_sup_left⟩
  -- The entries of a cycle lie on the arc that consists of the cipher entry alone.
  obtain ⟨β, _, _⟩ : ∃ β : Arc net, β.first.val = net.r ∧ β.last.val = 0 := ⟨⟨Fin.last _, 0⟩, rfl, rfl⟩
  refine ⟨noUseless, fun Z α short supports => ?_⟩
  exact noUseless.within (β := β) supports short (by omega) ⟨fun _ hw => hw.elim, fun _ => by omega⟩

end Database
end QuantumIdealCipher
