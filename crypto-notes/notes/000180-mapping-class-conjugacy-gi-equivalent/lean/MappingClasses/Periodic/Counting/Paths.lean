import MappingClasses.Periodic.Counting.Angle
import MappingClasses.Periodic.Counting.Formula

/-!
# Sums along exponentially long paths

The path between two edges of the Farey tessellation is a word of left and right turns, which we can compute in
compressed form. A sum over the letters of a compressed word takes polynomial time, and the Rademacher function is such
a sum. If a finite automaton can follow the colours of the edges along a path, then so is the flow through the edges of
one colour, once the automaton has been run over the word.
-/

noncomputable section

namespace MappingClasses.Lefschetz

open Complexity Equiv Triangulation

variable {A : Type} {e : A → Tree} {K : Set Chord} {E F M M' : Chord}

open Classical in
/-- The change of a function from the edge `E` to the edge `F`, if `flip` gives its change when an edge is reversed, and
`walk` its change along a word of turns. -/
def integrate (flip : Chord → ℤ) (walk : Chord → Word Bool → ℤ) (E F : Chord) : ℤ :=
  let E' := if Reaches F E then E else E.swap
  let F' := if Beyond E'.1 E'.2 F.1 F.2 then F else F.swap
  (if E' = E then 0 else flip E) + walk E' (turnWord E' (apex F'.1 F'.2)) - if F' = F then 0 else flip F

theorem integrate_eq {flip : Chord → ℤ} {walk : Chord → Word Bool → ℤ} (Φ : Chord → ℤ)
    (hflip : ∀ E : Chord, Farey E.1 E.2 → flip E = Φ E.swap - Φ E)
    (hwalk : ∀ (E : Chord) w, Farey E.1 E.2 → walk E ⟨w⟩ = Φ (walkEdge E w) - Φ E)
    (hE : Farey E.1 E.2) (hF : Farey F.1 F.2) : integrate flip walk E F = Φ F - Φ E := by
  have turn {E : Chord} (hE : Farey E.1 E.2) (p : Prop) [Decidable p] {E' : Chord} (eq : E' = if p then E else E.swap) :
      Farey E'.1 E'.2 ∧ (if E' = E then 0 else flip E) = Φ E' - Φ E := by
    by_cases same : E' = E
    · simp [same, hE]
    · obtain rfl : E' = E.swap := by grind
      exact ⟨hE.symm, by rw [ite_eq_right same, hflip E hE]⟩
  unfold integrate
  extract_lets E' F'
  classical
  obtain ⟨hE', first⟩ := turn hE _ (E' := E') rfl
  obtain ⟨hF', last⟩ := turn hF _ (E' := F') rfl
  have either : Beyond E'.1 E'.2 F.1 F.2 ∨ Beyond E'.1 E'.2 F.2 F.1 := by
    by_cases left : Reaches F E <;> simp only [E', left, ite_true, ite_false, Prod.fst_swap, Prod.snd_swap] <;>
      by_picture [hE.ne, hF.ne, left, hE.not_linked hF]
  obtain ⟨w, eq⟩ := exists_walkEdge hE' hF' (by
    by_cases beyond : Beyond E'.1 E'.2 F.1 F.2 <;> simpa [F', beyond] using either)
  rw [first, last, ← eq, ← walkApex, turnWord_walkApex hE', hwalk _ _ hE']
  omega

/-! ## The Rademacher function -/

/-- The Rademacher function, as it is computed. -/
@[irreducible] def countTurns : Chord → ℤ :=
  integrate (fun E => 3 - 6 * wraps E.1 E.2)
    (fun E w => w.sum (fun t => if t then 1 else -1) + 6 * wraps (walkWord E w).1 E.1) (⊤, 0)

theorem countTurns_eq (hF : Farey F.1 F.2) : countTurns F = rademacher F := by
  rw [countTurns, integrate_eq rademacher _ _ farey_base hF, rademacher_base, sub_zero]
  · rintro ⟨x, y⟩ e
    simp only [Prod.swap_prod_mk, rademacher_rev e]
    omega
  · intro E w hE
    rw [rademacher_walkEdge hE, walkWord_eq hE]
    rfl

@[polytime] theorem btime_countTurns {F : A → Chord} (hF : PTime e F) : BTime e fun a => countTurns (F a) := by
  unfold countTurns
  polytime

/-! ## Crossings with the edges of one colour -/

variable {σ : Type} [DecidableEq σ]

/-- The signed number of crossings with edges of colour `k`, if the colours change by `rev` and `turn`. -/
@[irreducible] def countCrossings (colour : Chord → σ) (rev : σ → σ) (turn : σ → Bool → σ) (k : σ) :
    Chord → Chord → ℤ :=
  integrate (fun E => (if rev (colour E) = k then 1 else 0) - if colour E = k then 1 else 0) fun E w =>
    (w.transduce turn (fun s t => ⟨[(decide (turn s t = k), decide (rev (turn s t) = k))]⟩) (colour E)).sum fun b =>
      (if b.1 then 1 else 0) - if b.2 then 1 else 0

/-- This computes the flow through the edges of colour `k`. -/
theorem countCrossings_eq {colour : Chord → σ} {rev : σ → σ} {turn : σ → Bool → σ} (k : σ)
    (hrev : ∀ E : Chord, Farey E.1 E.2 → rev (colour E) = colour E.swap)
    (hturn : ∀ (E : Chord) t, Farey E.1 E.2 → turn (colour E) t = colour (turnEdge E t))
    (hM : Farey M.1 M.2) (hM' : Farey M'.1 M'.2) :
    countCrossings colour rev turn k M M' = flow {E | Farey E.1 E.2 ∧ colour E = k} M M' := by
  generalize eq : {E : Chord | Farey E.1 E.2 ∧ colour E = k} = K
  have hK : ∀ E ∈ K, Farey E.1 E.2 := eq ▸ fun _ h => h.1
  have jump {E : Chord} (hE : Farey E.1 E.2) :
      flow K E E.swap = (if rev (colour E) = k then 1 else 0) - if colour E = k then 1 else 0 := by
    simp [flow_swap hE, ← eq, hE, hE.symm, hrev E hE]
  rw [countCrossings, integrate_eq (flow K M) (fun E hE => ?_) (fun E w hE => ?_) hM hM', sub_eq_iff_eq_add',
    flow_add hK hM hM hM']
  · rw [← jump hE, ← flow_add (F := E.swap) hK hM hE hE.symm, add_sub_cancel_left]
  simp only [Word.sum, Word.toList_transduce]
  induction w generalizing E with
  | nil => simp [transduce]
  | cons t w ih =>
    have hF := farey_turnEdge hE t
    rw [transduce, List.map_append, List.sum_append, hturn E t hE, ih _ hF, walkEdge_cons, ← flow_add hK hM hE hF,
      flow_turnEdge hK hE, jump hF]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, decide_eq_true_eq]
    omega

@[polytime] theorem btime_countCrossings {σ : A → Type} [∀ a, Coded (σ a)] [∀ a, Finite (σ a)] [∀ a, DecidableEq (σ a)]
    {colour : ∀ a, Chord → σ a} {rev : ∀ a, σ a → σ a} {turn : ∀ a, σ a → Bool → σ a} {k : ∀ a, σ a} {M M' : A → Chord}
    (hσ : Listed e σ) (hcolour : PTime (ext e fun _ => Chord) fun p => colour p.1 p.2)
    (hrev : PTime e rev) (hturn : PTime e turn) (hk : PTime e k) (hM : PTime e M) (hM' : PTime e M') :
    BTime e fun a => countCrossings (colour a) (rev a) (turn a) (k a) (M a) (M' a) := by
  unfold countCrossings
  polytime

end MappingClasses.Lefschetz
