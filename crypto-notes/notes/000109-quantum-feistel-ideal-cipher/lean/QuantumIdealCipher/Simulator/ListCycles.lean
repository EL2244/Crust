import QuantumIdealCipher.Simulator.Closure
import Shared.Complexity.PolyTime.Search.Graphs

/-! # The complete cycles in a table

Equality tests on triples of cells show which cells lie on which complete cycle. From this, and with no further test,
a program can work out what any set of cells generates. -/

noncomputable section
namespace QuantumIdealCipher.Sim
open Complexity Closure
variable {net : Network} {s : ℕ} {V : Type} [AddCommGroup V] [Module F2 V] {F : Oracle net.roundShape V}

/-- For each complete cycle, by number, and each round, the cell of that entry. -/
abbrev Places (net : Network) (s : ℕ) : Type := Fin s → Fin net.r → Option (Fin s)

/-- The sum that vanishes if three entries of consecutive rounds, given by their words, lie on one chain. -/
def link (u v w : net.roundShape.Part → V) : V :=
  (if net.d = 2 then u (.inr (false, 0)) else u (.inr (true, 0)) + v (.inr (false, 0))) +
    v (.inr (true, 0)) + w (.inr (false, 0))

theorem link_eq_zero_iff (t : Trace net V) {i j : Fin net.r} (next : j.val = i + 1) (w : net.Round V) :
    link (t.round i).word (t.round j).word w.word = 0 ↔ t.side (i + 2) false = w.sideWord false := by
  rw [link, xor_eq_zero]
  rcases net.d_eq with d | d <;> simp [Trace.side, d, next, add_add_cancel_left, add_comm t.mask]

/-- The cells `τ` hold the rounds in order under one key, and any three in a row are linked. -/
def isChain (tag : Fin s → Option net.roundShape.Tag) (linked : Fin s × Fin s × Fin s → Bool)
    (τ : Fin net.r → Fin s) : Bool :=
  (∀ i, tag (τ i) = some (i, (tag (τ 0)).elim default Prod.snd)) ∧
    ∀ i j k : Fin net.r, j.val = i + 1 → k.val = i + 2 → linked (τ i, τ j, τ k)

/-- Numbers the lists of cells that are complete cycles. -/
def places (tag : Fin s → Option net.roundShape.Tag) (linked : Fin s × Fin s × Fin s → Bool) : Places net s :=
  fun j i => ((allOf (Fin net.r → Fin s)).filter (isChain tag linked))[j.val]?.map (· i)

/-- `place` lists the complete cycles among the entries in `cell`, each once, and cycle number `j` is `cycle j`. -/
structure ListsCycles (cell : Fin s → Option (net.Round V)) (place : Places net s)
    (cycle : Fin s → Option (Cycle F)) : Prop where
  place_eq : ∀ j i k, place j i = some k ↔ ∃ Z, cycle j = some Z ∧ cell k = some (Z.round i)
  all : contents cycle = cycles F (contents cell)
  cycle_once : ∀ j j' Z, cycle j = some Z → cycle j' = some Z → j = j'
  cell_once : ∀ k k' w, cell k = some w → cell k' = some w → k = k'

variable {cell : Fin s → Option (net.Round V)} {linked : Fin s × Fin s × Fin s → Bool}

/-- True entries, one for each round, lie on a cycle if any three in a row are linked. -/
theorem exists_cycle_of_links {w : Fin net.r → net.Round V} {key : net.Key} (mem : ∀ i, w i ∈ F.entries)
    (tag : ∀ i, (w i).tag = (i, key))
    (links : ∀ i j k : Fin net.r, j.val = i + 1 → k.val = i + 2 → link (w i).word (w j).word (w k).word = 0) :
    ∃ Z : Cycle F, ∀ i, Z.round i = w i := by
  have := net.bounds
  obtain ⟨Z, first, second⟩ :=
    Cycle.exists_of_pair (j := ⟨1, by omega⟩) (mem ⟨0, by omega⟩) (mem ⟨1, by omega⟩) (by rw [tag]) (by rw [tag, tag])
  rw [tag] at first
  have sameKey : Z.key = key := congrArg Prod.snd ((congrArg Entry.tag first).trans (tag _))
  refine ⟨Z, fun ⟨i, hi⟩ => ?_⟩
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    obtain _ | _ | i := i
    · exact first
    · exact second
    -- The two entries before it give the input of this one.
    have linked := links ⟨i, by omega⟩ ⟨i + 1, by omega⟩ ⟨i + 2, hi⟩ rfl rfl
    rw [← ih i (by omega), ← ih (i + 1) (by omega), link_eq_zero_iff Z.toTrace rfl] at linked
    rw [← F.entryAt_point (mem _) false, ← F.entryAt_point (Z.round_mem _) false]
    refine congrArg _ (Point.ext rfl (by simp [Entry.point, tag, sameKey]) (funext ?_))
    rintro (l | l)
    exacts [l.elim0, Subsingleton.elim (α := Fin 1) 0 l ▸ linked]

theorem isChain_iff (sound : contents cell ⊆ F.entries)
    (tests : ∀ a b c, linked (a, b, c) ↔ link (wordOf (cell a)) (wordOf (cell b)) (wordOf (cell c)) = 0)
    (τ : Fin net.r → Fin s) :
    isChain (fun k => (cell k).map Entry.tag) linked τ ↔ ∃ Z : Cycle F, ∀ i, cell (τ i) = some (Z.round i) := by
  simp only [isChain, decide_eq_true_eq, tests]
  constructor
  · rintro ⟨tags, links⟩
    choose w inCell tag using fun i => Option.map_eq_some_iff.1 (tags i)
    simp only [inCell] at links
    obtain ⟨Z, same⟩ := exists_cycle_of_links (fun i => sound ⟨_, inCell i⟩) tag links
    exact ⟨Z, fun i => by rw [inCell, same]⟩
  · rintro ⟨Z, inCell⟩
    simp only [inCell]
    exact ⟨fun _ => rfl, fun i j k next hk => (link_eq_zero_iff Z.toTrace next (Z.round k)).2 (hk ▸ rfl)⟩

/-- Any list of the complete cycles, as lists of cells, numbers them. -/
theorem listsCycles_of_list (once : ∀ k k' w, cell k = some w → cell k' = some w → k = k')
    {cycleOf : (Fin net.r → Fin s) → Option (Cycle F)}
    (spec : ∀ τ Z, cycleOf τ = some Z ↔ ∀ i, cell (τ i) = some (Z.round i)) {L : List (Fin net.r → Fin s)}
    (mem : ∀ τ, τ ∈ L ↔ ∃ Z, cycleOf τ = some Z) (nodup : L.Nodup) (finite : (cycles F (contents cell)).Finite)
    (few : (cycles F (contents cell)).ncard ≤ s) :
    ListsCycles cell (fun j i => L[j.val]?.map (· i)) fun j => L[j.val]?.bind cycleOf := by
  have complete {τ Z} (h : cycleOf τ = some Z) : Z ∈ cycles F (contents cell) := fun i => ⟨_, (spec _ _).1 h i⟩
  have determined {τ τ' Z} (h : cycleOf τ = some Z) (h' : cycleOf τ' = some Z) : τ = τ' :=
    funext fun i => once _ _ _ ((spec _ _).1 h i) ((spec _ _).1 h' i)
  have short : L.length ≤ s := by
    rw [← List.toFinset_card_of_nodup nodup, ← Set.ncard_coe_finset]
    refine le_trans ?_ ((Set.ncard_image_le (f := some) finite).trans few)
    refine Set.ncard_le_ncard_of_injOn cycleOf (fun τ listed => ?_) (fun τ listed τ' _ same => ?_) (finite.image _)
    all_goals obtain ⟨Z, hZ⟩ := (mem τ).1 (by simpa using listed)
    exacts [⟨Z, complete hZ, hZ.symm⟩, determined hZ (same ▸ hZ)]
  refine ⟨fun j i k => ?place, Set.ext fun Z => ?all, fun j j' Z hj hj' => ?once, once⟩
  case place =>
    cases listed : L[j.val]? with
    | none => simp
    | some τ =>
      obtain ⟨Z, hZ⟩ := (mem τ).1 (List.mem_of_getElem? listed)
      have inCell := (spec _ _).1 hZ i
      have : τ i = k ↔ cell k = some (Z.round i) := ⟨fun same => same ▸ inCell, once _ _ _ inCell⟩
      simpa [hZ] using this
  case all =>
    refine ⟨fun ⟨j, hj⟩ => (Option.bind_eq_some_iff.1 hj).elim fun _ h => complete h.2, fun whole => ?_⟩
    choose τ inCell using whole
    obtain ⟨j, lt, rfl⟩ := List.getElem_of_mem ((mem τ).2 ⟨Z, (spec _ _).2 inCell⟩)
    exact ⟨⟨j, lt.trans_le short⟩, by simpa [lt] using (spec _ _).2 inCell⟩
  case once =>
    obtain ⟨τ, listed, hτ⟩ := Option.bind_eq_some_iff.1 hj
    obtain ⟨τ', listed', hτ'⟩ := Option.bind_eq_some_iff.1 hj'
    obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 listed
    obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 listed'
    exact Fin.ext (nodup.getElem_inj_iff.1 (determined hτ hτ'))

/-- The tests list the complete cycles, if there are at most `s` of them. -/
theorem exists_listsCycles (sound : contents cell ⊆ F.entries)
    (once : ∀ k k' w, cell k = some w → cell k' = some w → k = k')
    (tests : ∀ a b c, linked (a, b, c) ↔ link (wordOf (cell a)) (wordOf (cell b)) (wordOf (cell c)) = 0)
    (finite : (cycles F (contents cell)).Finite) (few : (cycles F (contents cell)).ncard ≤ s) :
    ∃ cycle : Fin s → Option (Cycle F), ListsCycles cell (places (fun k => (cell k).map Entry.tag) linked) cycle := by
  have atMostOne (τ : Fin net.r → Fin s) :
      ∃ o : Option (Cycle F), ∀ Z, o = some Z ↔ ∀ i, cell (τ i) = some (Z.round i) := by
    obtain ⟨Z, hZ⟩ | no := em (∃ Z : Cycle F, ∀ i, cell (τ i) = some (Z.round i))
    · refine ⟨some Z, fun Y => ⟨fun same => Option.some.inj same ▸ hZ, fun hY => congrArg some ?_⟩⟩
      exact Cycle.eq_of_all_rounds fun i => Option.some.inj ((hZ i).symm.trans (hY i))
    · exact ⟨none, fun Z => by simpa using not_exists.1 no Z⟩
  choose cycleOf spec using atMostOne
  refine ⟨_, listsCycles_of_list once spec (fun τ => ?_) (nodup_allOf.filter _) finite few⟩
  simp only [List.mem_filter, mem_allOf, true_and, isChain_iff sound tests, spec]

/-! ## What a set of cells generates -/

/-- Adds the cells of every cycle that has a window in `Q`. -/
def grow (place : Places net s) (Q : Fin s → Bool) (k : Fin s) : Bool :=
  Q k ∨ ∃ (j : Fin s) (i start : Fin net.r), place j i = some k ∧
    ∀ i' : Fin net.r, net.InWindow start i' → ∃ k', place j i' = some k' ∧ Q k'

/-- A subset of `s` cells cannot grow more than `s` times. -/
theorem grow_fixed (place : Places net s) (Q : Fin s → Bool) :
    grow place ((grow place)^[s] Q) = (grow place)^[s] Q := by
  let cells (Q : Fin s → Bool) : Finset (Fin s) := {k | Q k}
  let onCells (S : Finset (Fin s)) := cells (grow place (· ∈ S))
  have same : Function.Semiconj cells (grow place) onCells := fun Q => by simp [onCells, cells]
  have fixed := iterate_card_fixed (f := onCells) (fun S k mem => by simp [onCells, cells, grow, mem]) (cells Q)
  rw [Fintype.card_fin, ← same.iterate_right, ← same] at fixed
  simpa [cells, Finset.ext_iff, funext_iff] using fixed

namespace ListsCycles
variable {place : Places net s} {cycle : Fin s → Option (Cycle F)} {j k : Fin s} {i : Fin net.r} {Z : Cycle F}
  {A : Set (net.Round V)} {Q : Fin s → Bool} (h : ListsCycles cell place cycle)
include h
omit [Module F2 V]

theorem complete (hj : cycle j = some Z) : Z ∈ cycles F (contents cell) := h.all.subset ⟨j, hj⟩

theorem exists_number (complete : Z ∈ cycles F (contents cell)) : ∃ j, cycle j = some Z := h.all.superset complete

theorem place_iff (hj : cycle j = some Z) : place j i = some k ↔ cell k = some (Z.round i) := by simp [h.place_eq, hj]

theorem place_eq_none (hj : cycle j = none) : place j i = none := by
  simp [Option.eq_none_iff_forall_ne_some, h.place_eq, hj]

theorem exists_place (hj : cycle j = some Z) (i : Fin net.r) : ∃ k, place j i = some k ∧ cell k = some (Z.round i) :=
  (h.complete hj i).imp fun _ inCell => ⟨(h.place_iff hj).2 inCell, inCell⟩

/-- Growing does not leave a saturated set. -/
theorem grow_sound (saturated : Saturated F A) (inside : ∀ k, Q k = true → ∃ w ∈ A, cell k = some w)
    (grown : grow place Q k = true) : ∃ w ∈ A, cell k = some w := by
  obtain old | ⟨j, i, start, there, window⟩ := of_decide_eq_true grown
  · exact inside k old
  obtain ⟨Z, hj, inCell⟩ := (h.place_eq _ _ _).1 there
  refine ⟨_, saturated Z ⟨start, fun i' hi' => ?_⟩ i, inCell⟩
  obtain ⟨k', there', old⟩ := window i' hi'
  simpa [(h.place_iff hj).1 there'] using inside k' old

/-- A set of cells that has stopped growing is saturated. -/
theorem saturated_of_fixed (saturated : Saturated F (contents cell)) (fixed : grow place Q = Q) :
    Saturated F {w | ∃ k, Q k = true ∧ cell k = some w} := by
  intro Z window i
  obtain ⟨j, hj⟩ := h.exists_number (saturated Z (window.mono fun _ hw => hw.imp fun _ => And.right))
  obtain ⟨k, there, inCell⟩ := h.exists_place hj i
  obtain ⟨start, window⟩ := window
  refine ⟨k, congrFun fixed k ▸ decide_eq_true (.inr ⟨j, i, start, there, fun i' hi' => ?_⟩), inCell⟩
  obtain ⟨k', old, inCell'⟩ := window i' hi'
  exact ⟨k', (h.place_iff hj).2 inCell', old⟩

/-- So growing `s` times gives the generated set. -/
theorem iterate_grow (sub : A ⊆ contents cell) (saturated : Saturated F (contents cell))
    (hQ : ∀ k, Q k ↔ ∃ w ∈ A, cell k = some w) (k : Fin s) :
    (grow place)^[s] Q k ↔ ∃ w ∈ generated F A, cell k = some w := by
  have grows (Q : Fin s → Bool) (k) (old : Q k = true) : grow place Q k = true := decide_eq_true (.inl old)
  constructor
  · exact Function.Iterate.rec (fun Q : Fin s → Bool => ∀ k, Q k = true → ∃ w ∈ generated F A, cell k = some w)
      (fun k start => ((hQ k).1 start).imp fun _ hw => ⟨subset_generated hw.1, hw.2⟩)
      (fun Q inside k => h.grow_sound saturated_generated inside) s k
  · rintro ⟨w, hw, inCell⟩
    have start : A ⊆ {w | ∃ k, (grow place)^[s] Q k = true ∧ cell k = some w} := fun w hw =>
      (sub hw).imp fun k hk =>
        ⟨Function.Iterate.rec (fun Q : Fin s → Bool => Q k = true) ((hQ k).2 ⟨w, hw, hk⟩) (fun Q => grows Q k) s, hk⟩
    obtain ⟨k', grown, inCell'⟩ := generated_subset start (h.saturated_of_fixed saturated (grow_fixed place Q)) hw
    rwa [h.cell_once _ _ _ inCell inCell']

end ListsCycles
end QuantumIdealCipher.Sim
