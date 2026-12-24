import NashFromLpn.Boxes.ChangingALeaf
import NashFromLpn.Boxes.Lock
import NashFromLpn.Boxes.Weldable

/-!
# Removing one box unseen (Section 9.1)

A box lies on a single path, which consists of its address and its combination. It can be welded shut if that path is random and
secret. For a leaf we choose the address at random. For any other box, the combination is random once the share of one child has
disappeared.

From here on the tree has the depth `d = 3 N`, where `N` is the length of a key. The notation `∼[A, e]`, for
indistinguishability with a polynomial loss, is explained at the top of `PuncturedKeys`.
-/

noncomputable section
namespace NashFromLpn
open Complexity Cryptography PathHiding Spare

variable {N : ℕ}

abbrev BoxState (N : ℕ) : Type := Weldable.State (Lock.State N (3 * N)) (2 * (3 * N))

/-- The lock, with room for a welded box. -/
def boxProgram (G : Generator N) : TreeProgram (BoxState N) (F2 × Str (3 * N)) := Weldable.program (Lock.program G _) _

/-- An encoding of that program with a spare box. -/
abbrev BoxEncoding (N : ℕ) : Type :=
  SimEncoding (Spare.State N (2 * (3 * N)) (BoxState N) (F2 × Str (3 * N))) (F2 × Str (3 * N)) (2 * (3 * N))

section
variable (G : Generator N)

/-- The paper's `aᵢ`: all the boxes of level `i`. The key `k` gives their shares, and `k'` those of the level below. -/
def level (i : ℕ) (k k' : Str N) : BoxState N := Weldable.intact (Lock.start G _ i k k')

/-- The paper's `L`: what a level consists of apart from the box at `p`. -/
def otherBoxes (p : List F2) (k k' : Str N) : Fin (2 * (3 * N)) → Lock.State N (3 * N) :=
  register _ (Co (Lock.program G _) (Lock.start G _ p.length k k') p)

/-- The paper's `aᵢ'`: the level of `p`, with the box at `p` welded shut. -/
def weld (p : List F2) (k k' : Str N) : BoxState N := Weldable.welded p (otherBoxes G p k k')

variable {p : List F2} (short : p.length ≤ 3 * N) (k k' : Str N) (w : Str (3 * N))
include short

theorem value_level : (boxProgram G).value (level G p.length k k') (attempt p w) =
    if w = combination (share G _ k') p then (1, share G _ k p) else 0 :=
  (Weldable.value_intact ..).trans (Lock.opens_for_combination G short ..)

theorem coPath_level : (boxProgram G).coPath (level G p.length k k') (attempt p (combination (share G (3 * N) k') p)) =
    fun j => Weldable.intact (otherBoxes G p k k' j) := by
  rw [boxProgram, level, Weldable.coPath_intact, Lock.box_on_one_path G short, otherBoxes]

/-- Welding leaves everything off the path as it is, whatever the guess. -/
theorem coPath_weld :
    (boxProgram G).coPath (weld G p k k') (attempt p w) = fun j => Weldable.intact (otherBoxes G p k k' j) :=
  (Weldable.below_welded (Lock.next_dead G) (length_Co ..) (ofFn_attempt short w)).1

theorem value_weld : (boxProgram G).value (weld G p k k') (attempt p w) = 0 :=
  (Weldable.below_welded (Lock.next_dead G) (length_Co ..) (ofFn_attempt short w)).2

end

/-- A combination is the share of one child, plus a string that the key punctured at that child determines. -/
theorem combination_eq (G : Generator N) {p : List F2} (inner : p.length < 3 * N) (b : F2) (k : Str N) :
    combination (share G (3 * N) k) p =
      share G _ k (p ++ [b]) + expand G _ (puncture G (2 * (3 * N)) k (p ++ [b]) ⟨p.length, by omega⟩) := by
  rcases F2.eq_zero_or_one b with rfl | rfl <;>
    simp [combination, inner, share, puncture, register, Co_append, Co, TreeProgram.walk_append, add_comm,
      show (1 + 1 : F2) = 0 from rfl]

/-- The circuit of Lemma 8.1(b) is small. -/
theorem small_siblings : ∃ e, ∀ {N d : ℕ} (G : Generator N) (i : ℕ),
    Small (N + d + G.1) e fun K : (Fin (2 * d) → Str N) × (Fin (2 * d) → Str N) => Lock.siblings G i K.1 K.2 := by
  unfold Lock.siblings Lock.reading Lock.keys Lock.test tree
  small

/-- **Welding a random leaf shut** goes unnoticed. The paper only empties it, which removes its share just as well. -/
theorem weld_leaf : ∃ e, ∀ {N : ℕ} {G : Generator N} {E : BoxEncoding N} {A : Budget}, Secure G (boxProgram G) E A → ∀ k k',
    law (publish E (level G (3 * N) k k')) ∼[A, e]
      (unif (Str (3 * N))).bind fun z => law (publish E (weld G (List.ofFn z) k k')) := by
  obtain ⟨e, unnoticed⟩ := change_random_path
  refine ⟨e, fun {N G E A} h k k' => unnoticed h _ 0 (fun z => attempt (List.ofFn z) 0) _ (fun z z' same => ?_) fun z => ?_⟩
  · simpa [ofFn_attempt] using congrArg List.ofFn same
  · have before := coPath_level G (List.length_ofFn (f := z)).le k k'
    rw [combination, List.length_ofFn, ite_eq_right (lt_irrefl _)] at before
    exact ⟨(coPath_weld G List.length_ofFn.le ..).trans before.symm, value_weld G List.length_ofFn.le ..⟩

/-- **Welding a box shut** goes unnoticed, if the key of the level below is known only as punctured at a child of the box. -/
theorem weld_box : ∃ e, ∀ {N : ℕ} {G : Generator N} {E : BoxEncoding N} {A : Budget}, Secure G (boxProgram G) E A →
    ∀ (p : List F2) (b : F2) (k : Str N), p.length < 3 * N →
      ((unif _).bind fun k' => (law (publish E (level G p.length k k'))).map (puncture G (2 * (3 * N)) k' (p ++ [b]), ·)) ∼[A, e]
        (unif _).bind fun k' => (law (publish E (weld G p k k'))).map (puncture G (2 * (3 * N)) k' (p ++ [b]), ·) := by
  apply Exists.intro
  intro N G E A h p b k inner
  have generator := h.generator
  have depth := h.depth
  let known (k' : Str N) := puncture G (2 * (3 * N)) k' (p ++ [b])
  let sibling (K : Fin (2 * (3 * N)) → Str N) : Str (3 * N) := expand G _ (K ⟨p.length, by omega⟩)
  -- A simulation of the level in which the box has the combination `w`. It needs only the punctured key `K`.
  let simulated (K : Fin (2 * (3 * N)) → Str N) (w : Str (3 * N)) c := (K, simulate G E (attempt p w)
    (fun j => Weldable.intact (Lock.siblings G p.length (puncture G _ k p) K j)) (1, share G _ k p) c)
  have others (k' : Str N) : otherBoxes G p k k' = _ := Lock.coPath_from_punctured_keys G inner.le k k' [b]
  -- Lemmas 7.2(b), 6.2 and 7.2(c), as they apply here.
  have truth (k' : Str N) := simulate_truth h (level G p.length k k') (attempt p (combination (share G _ k') p))
  simp only [coPath_level G inner.le, value_level G inner.le, ite_true, others] at truth
  simp only [combination_eq G inner b] at truth
  have lostShare := punctured_key.choose_spec generator (Y := Str (3 * N)) (by simp; omega) (2 * (3 * N)) (p ++ [b])
    (by simp; omega) 0 0
  simp only [zero_add, add_zero] at lostShare
  have lie (k' : Str N) := simulate_lie.choose_spec h (weld G p k k') (1, share G _ k p) _ (attempt_injective inner.le)
  simp only [coPath_weld G inner.le, others] at lie
  exact calc _
    -- Simulate the level along the path of the box.
    _ ∼[A, _] (unif _).bind fun k' => law (simulated (known k') (share G _ k' (p ++ [b]) + sibling (known k'))) :=
      .fix fun k' => (truth k').map (known k', ·) (by small)
    -- The share of the child now occurs only in the combination, so the combination looks uniform.
    _ ∼[A, _] (unif _).bind fun k' => (unif _).bind fun s => law (simulated (known k') (s + sibling (known k'))) :=
      lostShare.bind (.of_small (unif _) (F := fun Ks => simulated Ks.1 (Ks.2 + sibling Ks.1)) (by
        unfold simulated sibling Weldable.intact
        small [small_simulate.choose_spec G h.size, small_siblings]))
    _ = (unif _).bind fun k' => (unif _).bind fun w => law (simulated (known k') w) :=
      congrArg _ (funext fun k' => congrArg (Law.bind · fun w => law (simulated (known k') w)) (law_add_right _))
    -- This is a simulation of the welded level that is given a false value at a uniform guess.
    _ ∼[A, _] _ := .fix fun k' => (lie k').map (known k', ·) (by small)

end NashFromLpn
