import QuantumIdealCipher.Convert.Tests

/-! # The tests undo the strong closure

Let the table hold the strong closure of a database `A`. Only entries of `A` remain after the tests (`mem_of_remains`):
a new cycle can be cut back to its old chain and the two entries next to it, and those are then useless. On the other
hand, every entry of a stripped part of `A` does remain (`remains_of_stripped`). This takes the place of cases (ii) and
(iii) of Lemma 11.11, which serve the map between the worlds. -/

noncomputable section
namespace QuantumIdealCipher.Convert
open Classical Closure Sim LinearMap Database
variable {net : Network} {s : ℕ} {V : Type} [AddCommGroup V] [Module F2 V] {F : Oracle net.roundShape V}

/-- The cells hold a strong closure of `A`, and the first batch of tests has been made. -/
structure Undoing (K : Submodule F2 V) (A : Database net V) (cell : Fin s → Option (net.Round V)) (place : Places net s)
    (cycle : Fin s → Option (Cycle F)) (allowed : Arc net → Prop) (passed : Fin s × Fin (net.r + net.d) → Bool) :
    Prop where
  lists : ListsCycles cell place cycle
  grows : A.GrowsTo F (contents cell)
  le : K ≤ A.space
  /-- The cycles through the cipher entries of `A` have been completed. -/
  complete : ∀ Z : Cycle F, Z.cipher ∈ A.ciphers → Z ∈ cycles F (contents cell)
  /-- Each completion can be undone by a cut to an allowed arc. -/
  undoable : A.Undoable F allowed
  /-- A cut of a new cycle removes no old entry. -/
  within : ∀ Z α, Z ∉ cycles F A.rounds → allowed α → (A.withSpace K).Supports Z α → (A.withSpace K).Within Z α
  passed : ∀ j c, passed (j, c) ↔ ∃ f, K ≤ ker f ∧ Shows cell f (pattern place j c)

variable {cell : Fin s → Option (net.Round V)} {place : Places net s} {cycle : Fin s → Option (Cycle F)}
  {K : Submodule F2 V} {A : Database net V} {allowed : Arc net → Prop} {passed : Fin s × Fin (net.r + net.d) → Bool}
  {j k k' : Fin s} {Z : Cycle F} {w w' : net.Round V}

variable (place cycle allowed passed) in
/-- Every cut of the cycle `Z` keeps its round `i`. -/
def Keeps (Z : Cycle F) (i : ℕ) : Prop := ∀ j, cycle j = some Z → KeepsRound place allowed passed j i

namespace Undoing
variable (h : Undoing K A cell place cycle allowed passed)
include h

theorem touches (listed : cycle j = some Z) : Z.Touches A.space := (h.grows.anchors (h.lists.complete listed)).touches

theorem same_cell_iff (holds' : cell k' = some w') (holds : cell k = some w) : k' = k ↔ w' = w :=
  ⟨fun same => Option.some.inj (holds'.symm.trans (same ▸ holds)),
    fun same => h.lists.cell_once _ _ _ holds' (same ▸ holds)⟩

/-! ## Cuts -/

/-- A cut that the tests permit in the closure is also possible in `A`. -/
theorem supports (listed : cycle j = some Z) {α : Arc net} (cut : Cuttable place allowed passed j α) :
    (A.withSpace K).Supports Z α := by
  intro c lt off
  obtain ⟨passes, spares⟩ := cut.2 ⟨c, lt⟩ off
  obtain ⟨f, known, shows⟩ := (h.passed _ _).1 passes
  obtain ⟨mask, x⟩ := Trace.coordinates_of_round_words (f := f) (t := Z.toTrace) (t' := .single default c 1) <| by
    intro i p
    obtain ⟨k, -, holds⟩ := h.lists.exists_place listed i
    exact (shows.word holds p).trans (pattern_on h.lists listed holds p)
  refine ⟨f, .of_values lt mask x, known, fun w old off p => ?rounds, fun e old other => ?ciphers⟩
  case rounds =>
    obtain ⟨k, holds⟩ := h.grows.base old
    refine (shows.word holds p).trans (pattern_off h.lists listed (fun i same => ?_) p)
    exact off i (Option.some.inj (same.symm.trans holds))
  case ciphers =>
    obtain ⟨Y, rfl⟩ := Cycle.exists_of_cipher (h.grows.admissible.ciphers_mem old)
    obtain ⟨j', listed'⟩ := h.lists.exists_number (h.complete Y old)
    have ne : j' ≠ j := fun same => other (by rw [Option.some.inj (listed.symm.trans (same ▸ listed'))])
    exact (spares_iff h.lists shows).1 (spares j' ne) Y listed'

/-- A new cycle can be cut back to its old chain and the entries next to it. -/
theorem cuttable (listed : cycle j = some Z) :
    A.Complete Z ∨ ∃ β : Arc net, Cuttable place allowed passed j β ∧ β.Prolongs (A.chain Z) := by
  have bounds := net.bounds
  have touches := h.touches listed
  have short := (h.grows.admissible.isChain touches).short
  obtain ⟨β, prolongs⟩ := (A.chain Z).exists_prolonged
  refine (h.undoable Z touches).imp_right fun may => ⟨β, ⟨may β prolongs, fun c _ => ?_⟩, prolongs⟩
  obtain ⟨f, isolates⟩ := h.grows.admissible.exists_isolates touches (c := c) (by omega)
  have shows : Shows cell f (pattern place j c) := by
    intro k p
    by_cases onCycle : ∃ i, cell k = some (Z.round i)
    · obtain ⟨i, holds⟩ := onCycle
      rw [pattern_on h.lists listed holds, holds]
      exact Trace.round_word_of_coordinates isolates.mask isolates.x i p
    rw [pattern_off h.lists listed (not_exists.1 onCycle)]
    rcases holds : cell k with _ | w
    · exact f.map_zero
    obtain ⟨Y, touches', i, rfl⟩ := h.grows.subset_extend ⟨k, holds⟩
    exact (isolates.others Y touches' fun same => onCycle ⟨i, same ▸ holds⟩).round i p
  refine ⟨(h.passed _ _).2 ⟨f, h.le.trans isolates.space, shows⟩, fun j' ne => ?_⟩
  refine (spares_iff h.lists shows).2 fun Y listed' => (isolates.others Y (h.touches listed') ?_).cipher
  exact fun same => ne (h.lists.cycle_once _ _ _ listed' (same ▸ listed))

/-- Only old cipher entries survive the cuts. -/
theorem cipher_mem (listed : cycle j = some Z) (keeps : KeepsCipher place allowed passed j) : Z.cipher ∈ A.ciphers := by
  rcases h.cuttable listed with complete | ⟨β, cut, prolongs⟩
  · exact complete.cipher
  have wraps := keeps β cut
  exact (h.grows.admissible.isChain (h.touches listed)).wraps (by omega)

theorem keeps_eq (listed : cycle j = some Z) :
    Keeps place cycle allowed passed Z = KeepsRound place allowed passed j := by
  ext i
  exact ⟨fun all => all j listed, fun one j' listed' => h.lists.cycle_once _ _ _ listed listed' ▸ one⟩

/-- What survives of a new cycle lies between its old chain and that chain with the entries next to it. -/
theorem cutsBack : A.CutsBack (contents cell) (Keeps place cycle allowed passed) := by
  refine ⟨h.grows, fun Z complete new i kept => ?_, fun Z complete new i old j listed α cut => ?_⟩
  · obtain ⟨j, listed⟩ := h.lists.exists_number complete
    obtain ⟨β, cut, prolongs⟩ := (h.cuttable listed).resolve_left fun old => new old.rounds
    have bounds := net.bounds
    have short := (h.grows.admissible.isChain (h.touches listed)).short
    have inArc := kept j listed β cut
    omega
  · exact (h.within Z α new cut.1 (h.supports listed cut)).round i old

theorem kept (holds : cell k = some w) (stays : KeepsCell place allowed passed k) :
    Kept (contents cell) (Keeps place cycle allowed passed) w :=
  ⟨⟨k, holds⟩, fun Z _ i same j listed => stays j i ((h.lists.place_eq _ _ _).2 ⟨Z, listed, same ▸ holds⟩)⟩

/-! ## Useless entries -/

/-- A new entry that is not cut passes its test. -/
theorem shows_leaf (holds : cell k = some w) (stays : KeepsCell place allowed passed k) (new : w ∉ A.rounds) :
    ∃ f back, A.space ≤ ker f ∧ Shows cell f (leaf place allowed passed k back) := by
  obtain ⟨f, detects⟩ := h.grows.admissible.exists_detects w
  obtain ⟨back, answer⟩ := h.cutsBack.exists_answer (h.kept holds stays) new detects
  -- On each cycle through the entry, `f` marks one coordinate.
  have through {j i i' k'} (p) (placed : place j i = some k) (placed' : place j i' = some k') :
      pattern place j (net.leafCoordinate (KeepsRound place allowed passed j) i) k' p = f (wordOf (cell k') p) := by
    obtain ⟨Z, listed, entry⟩ := (h.lists.place_eq _ _ _).1 placed
    obtain rfl := Option.some.inj (holds.symm.trans entry)
    have entry' := (h.lists.place_iff listed).1 placed'
    have marks := h.cutsBack.marks (h.kept holds stays) new detects (h.lists.complete listed) rfl
    rw [pattern_on h.lists listed entry', entry', ← h.keeps_eq listed]
    exact (Trace.round_word_of_coordinates marks.mask marks.x i' p).symm
  refine ⟨f, back, detects.space, fun k' p => ?_⟩
  by_cases stays' : KeepsCell place allowed passed k'
  · -- Among the cells that are kept, `f` sees only the answer.
    rw [leaf, ite_eq_left stays']
    rcases holds' : cell k' with _ | w'
    · exact f.map_zero.trans (ite_eq_right fun same => by simp [same.1, holds] at holds').symm
    · exact (answer w' (h.kept holds' stays') p).trans
        (if_congr (and_congr_left' (h.same_cell_iff holds' holds).symm) rfl rfl)
  -- A cell that is cut lies on some cycle, which may or may not pass through the entry.
  rw [leaf, ite_eq_right stays']
  split_ifs with selected
  · obtain ⟨j, i, placed, one⟩ := selected
    obtain ⟨i', placed', -⟩ := of_not_not fun no => zero_ne_one ((ite_eq_right no).symm.trans one)
    exact (through p placed placed').symm.trans one
  obtain ⟨j, i', placed'⟩ : ∃ j i, place j i = some k' :=
    by_contra fun nowhere => stays' fun j i placed' => (nowhere ⟨j, i, placed'⟩).elim
  obtain ⟨Z, listed, entry⟩ := (h.lists.place_eq _ _ _).1 placed'
  by_cases passesThrough : Z.round w.tag.1 = w
  · have placed := (h.lists.place_eq j w.tag.1 k).2 ⟨Z, listed, by rw [passesThrough, holds]⟩
    exact (F2.eq_zero_or_one _).resolve_right fun one => selected ⟨j, _, placed, (through p placed placed').trans one⟩
  · rw [entry]
    exact (detects.in_ker (h.touches listed) passesThrough).round i' p

variable {useless : Fin s × Bool → Bool}
  (tests : ∀ k back, useless (k, back) ↔ ∃ f, K ≤ ker f ∧ Shows cell f (leaf place allowed passed k back))
include tests

/-- **Only old entries remain.** -/
theorem mem_of_remains (holds : cell k = some w) (remains : Remains place allowed passed useless k) : w ∈ A.rounds := by
  by_contra new
  obtain ⟨stays, useful⟩ := remains
  obtain ⟨f, back, space, shows⟩ := h.shows_leaf holds stays new
  refine useful back ((tests _ _).2 ⟨f, h.le.trans space, shows⟩) fun j keeps => ?_
  exact (spares_iff h.lists shows).2 fun Z listed =>
    (h.grows.admissible.ciphers_in _ (h.cipher_mem listed keeps)).mono space

/-- **Every entry of a stripped database remains.** -/
theorem remains_of_stripped {R : Set (net.Round V)} {H : Set (net.Cipher V)}
    (stripped : (Database.mk K R H).Stripped F allowed) (rounds : R ⊆ A.rounds) (ciphers : H ⊆ A.ciphers)
    (holds : cell k = some w) (mem : w ∈ R) : Remains place allowed passed useless k := by
  have within {j Z α} (listed : cycle j = some Z) (cut : Cuttable place allowed passed j α) :=
    stripped.cut Z α cut.1 ((h.supports listed cut).mono ⟨le_rfl, rounds, ciphers⟩)
  have stays {k w} (holds : cell k = some w) (mem : w ∈ R) : KeepsCell place allowed passed k := by
    intro j i placed α cut
    obtain ⟨Z, listed, entry⟩ := (h.lists.place_eq _ _ _).1 placed
    exact (within listed cut).round i (Option.some.inj (holds.symm.trans entry) ▸ mem)
  refine ⟨stays holds mem, fun back passes spares => ?_⟩
  -- A passed test would show the entry to be useless in the stripped database.
  obtain ⟨f, known, shows⟩ := (tests _ _).1 passes
  have kills (e) (mem : e ∈ H) : e.In (ker f) := by
    obtain ⟨Z, rfl⟩ := Cycle.exists_of_cipher (h.grows.admissible.ciphers_mem (ciphers mem))
    obtain ⟨j, listed⟩ := h.lists.exists_number (h.complete Z (ciphers mem))
    exact (spares_iff h.lists shows).1 (spares j fun α cut => (within listed cut).cipher mem) Z listed
  refine stripped.rounds w mem (useless_of_values (f := f) (back := back) (sup_le known (spanOf_le.2 kills)) mem ?_)
  intro w' mem' p
  obtain ⟨k', holds'⟩ := h.grows.base (rounds mem')
  rw [shows.word holds', leaf, ite_eq_left (stays holds' mem')]
  exact if_congr (and_congr_left' (h.same_cell_iff holds' holds)) rfl rfl

end Undoing
end QuantumIdealCipher.Convert
