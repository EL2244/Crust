import MappingClasses.Growth.Monogon
import MappingClasses.Frames.Crossings

/-!
# Three searches along a chord

The chords of an arc system that a given chord crosses can be looked up by their number. That is enough to slide along
the first of them, to find the next corner of a face, and to find the first segment that escapes across an axis.
-/

noncomputable section

namespace MappingClasses.Growth

open Complexity Equiv Triangulation

variable {T : Triangulation} {E : Set Chord} {L : List Chord} {γ : Perm Cusp} {r : Chord} {q t x y z : Cusp}

/-- One can follow a chord until it meets an arc system, and slide to the left. -/
theorem canFind_slide : CanFind (fun ((T, L, _) : Triangulation × List Chord × Chord) => T.IsArcSystem {a | a ∈ L})
    fun (T, L, c) (v : Cusp) => Slides (T.arcs {a | a ∈ L}) c.1 c.2 v := by
  classical
  refine ⟨fun (T, L, c) => if ∀ a ∈ L, canFind_apart.run (T, c, a) then c.2 else (canFind_firstCrossed.run (T, L, c)).2,
    by polytime, fun (T, L, c) system => ?_⟩
  have test : (∀ a ∈ L, canFind_apart.run (T, c, a)) ↔ Misses (T.arcs {a | a ∈ L}) c.1 c.2 :=
    (forall₂_congr fun a mem => canFind_apart.spec (T, c, a) (system.isArc mem)).trans
      ((forall_apart_iff (A := {a | a ∈ L})).trans ⟨fun h _ _ mem => h _ mem, fun h _ mem => h mem⟩)
  dsimp only
  split_ifs with apart
  exacts [.inl ⟨test.1 apart, rfl⟩, .inr ⟨_, canFind_firstCrossed.spec (T, L, c) ⟨system, mt test.2 apart⟩⟩]

/-- To find the next corner after the side `x y`, we walk from `x` once around `y`. -/
theorem Slides.isCorner (h : Slides E x ((T.loop y)⁻¹ x) z) (hE : T.IsLiftedSystem E) (mem : (x, y) ∈ E) :
    IsCorner E x y z := by
  obtain ⟨r, corner⟩ := hE.exists_isCorner mem
  obtain ⟨s, rfl⟩ := (T.loop y).surjective x
  have around : Ccw y s (T.loop y s) := T.ccw_loop fun eq => hE.ne mem (by rw [eq, loop_apply_self])
  have side : (y, s) ∈ E := hE.mem_of_sameArc (.symm ⟨_, T.loop_mem y, T.loop_apply_self y, rfl⟩) (hE.swap_mem mem)
  have position : r = s ∨ Ccw s r (T.loop y s) := by by_picture [around, corner.ccw, corner.empty side]
  have slides : Slides E (T.loop y s) s r := by
    obtain rfl | left := position
    · exact .inl ⟨corner.misses hE, rfl⟩
    · exact .inr ⟨y, corner.second, around.rotate.rotate, left, hE.not_linked mem, corner.misses hE⟩
  exact slides.unique (v' := z) (by simpa using h) ▸ corner

/-- Walk from `x` to `z` past `n` chords, whose left ends are `s 0, s 1, …`. Those that end before the axis of `γ` come
first, so a binary search finds the next one. The cusp `t` lies beyond the axis. -/
def pastCorners (γ : Perm Cusp) (x t : Cusp) (n : ℕ) (s : ℕ → Cusp) : ℕ :=
  bisect (fun k => k = 0 ∨ k ≤ n ∧ s (k - 1) ∈ leftOf γ ∧ Ccw t (s (k - 1)) x) (n + 1)

/-- If one of the chords escapes, then the search finds the first that does. -/
theorem pastCorners_spec (hγ : IsHyperbolic γ) (near : x ∈ leftOf γ) (far : t ∉ leftOf γ) {n i : ℕ} {s : ℕ → Cusp}
    (left : ∀ i < n, Ccw z (s i) x) (sorted : ∀ j < n, ∀ i ≤ j, ¬ Ccw z (s i) (s j)) (lt : i < n)
    (escapes : s i ∉ leftOf γ) : pastCorners γ x t n s ≤ i ∧ s (pastCorners γ x t n s) ∉ leftOf γ := by
  obtain ⟨-, before, after⟩ := bisect_spec (N := n + 1)
    (p := fun k => k = 0 ∨ k ≤ n ∧ s (k - 1) ∈ leftOf γ ∧ Ccw t (s (k - 1)) x) (.inl rfl) (by simp)
  rw [← pastCorners] at before after
  generalize pastCorners γ x t n s = k at before after ⊢
  have le : k ≤ i := not_lt.1 fun gt => by
    obtain ⟨le, inside, -⟩ := before.resolve_left (by omega)
    by_picture [left i lt, left (k - 1) (by omega), sorted (k - 1) (by omega) i (by omega),
      (before.resolve_left (by omega)).2.2, hγ.not_linked near inside far escapes, ne_of_mem_of_not_mem inside escapes]
  refine ⟨le, fun inside => after (.inr ⟨by omega, inside, show Ccw t (s k) x from ?_⟩)⟩
  by_picture [left i lt, left k (by omega), sorted i lt k le, hγ.not_linked near inside far escapes,
    ne_of_mem_of_not_mem inside escapes, ne_of_mem_of_not_mem inside far, ne_of_mem_of_not_mem near far]

open Classical in
/-- The far end of the first lift of the arc `r` that escapes, if there is one. -/
def firstEscape (T : Triangulation) (r : Chord) (γ : Lift) (x z t : Cusp) : Option Cusp :=
  let n := (canFind_length_crossed.run (T, [r], x, z)).val
  let s (k : ℕ) := (canFind_get_crossed.run (T, [r], (x, z), ⟨k⟩)).2
  let k := pastCorners γ.1 x t n s
  if k < n ∧ s k ∉ leftOf γ.1 then some (s k) else none

@[polytime] theorem polyTime_firstEscape : PolyTime fun p : Triangulation × Chord × Lift × Cusp × Cusp × Cusp =>
    firstEscape p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 := by
  simp only [firstEscape, pastCorners, leftOf, Set.mem_ofPred_eq]
  polytime

/-- The search finds the first escape, or shows that there is none. -/
theorem firstEscape_spec {γ : Lift} (h : IsMonogon T E γ.1 x y z) (free : ∀ p, γ.1 p ≠ p) (far : t ∉ leftOf γ.1)
    (hr : T.IsArc r) : (firstEscape T r γ x z t).elim (∀ q, ¬ Escapes (T.arcs {r}) γ.1 x z q)
      (IsFirstEscape (T.arcs {r}) γ.1 x z) := by
  have system : T.IsArcSystem {a | a ∈ [r]} := hr.isArcSystem.mono fun _ => List.mem_singleton.1
  rw [show ({r} : Set Chord) = {a | a ∈ [r]} from Set.ext fun _ => List.mem_singleton.symm]
  unfold firstEscape
  extract_lets n s k
  have length : n = (T.crossed {a | a ∈ [r]} x z).length := canFind_length_crossed.spec (T, [r], x, z) system
  have get (i : ℕ) (lt : i < n) : s i = (T.crossed {a | a ∈ [r]} x z)[i].2 :=
    congrArg Prod.snd (canFind_get_crossed.spec (T, [r], (x, z), ⟨i⟩) system _)
  have crossed (i : ℕ) (lt : i < n) := system.mem_crossed.1 (List.getElem_mem (length ▸ lt))
  have sorted (j : ℕ) (lt : j < n) (i : ℕ) (le : i ≤ j) : ¬ Ccw z (s i) (s j) := by
    obtain rfl | earlier := le.eq_or_lt
    · exact not_ccw_self_right
    have hi := crossed i (by omega)
    rw [get j lt, get i (by omega)]
    by_picture [hi.2, (crossed j lt).2, system.lifted.not_linked hi.1 (crossed j lt).1,
      List.pairwise_iff_getElem.1 (system.pairwise_crossed x z) i j (by omega) (by omega) earlier]
  have found {q} (escapes : Escapes (T.arcs {a | a ∈ [r]}) γ.1 x z q) :
      (k < n ∧ s k ∉ leftOf γ.1) ∧ ¬ Ccw z (s k) q := by
    obtain ⟨beyond, p, mem, between⟩ := escapes
    have left : Ccw z q x := by by_picture [(h.order_of_far free beyond).2]
    obtain ⟨i, lt, eq⟩ := List.getElem_of_mem (system.mem_crossed.2 ⟨mem, between, left⟩)
    obtain rfl : s i = q := by rw [get i (by omega), eq]
    have ⟨le, escapes⟩ := pastCorners_spec (isHyperbolic h.mem free) (h.corners_near free).1 far
      (fun i lt => get i lt ▸ (crossed i lt).2.2) sorted (length ▸ lt) beyond
    exact ⟨⟨le.trans_lt (length ▸ lt), escapes⟩, sorted i (length ▸ lt) k le⟩
  split_ifs with yes
  · refine ⟨⟨yes.2, ?_⟩, fun escapes => (found escapes).2⟩
    rw [get k yes.1]
    exact ⟨_, (crossed k yes.1).imp_right And.left⟩
  · exact fun q escapes => yes (found escapes).1

end MappingClasses.Growth
