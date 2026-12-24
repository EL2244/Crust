import NashFromLpn.Definitions
import NashFromLpn.Games.FixedPoints

/-!
# From a line to a rule on a grid

Following Hirsch, Papadimitriou and Vavasis, we thicken the lines into tubes, and push in such a way that a point can come to
rest only where a tube ends. The case analysis is short because all tubes are wound around one ring in a plane, with one turn
for each edge.

A point has two coordinates `s` and `t` in that plane, and two registers `a` and `b` that can each hold a vertex. The left
picture shows the ring, and the right one shows how `s` is pushed.

    t
    8   . . . . . .                       → → → → → →
    7   a = = b b .    =  b = a           → → → → → →
    6   a = = b b .                       ← ← ← ← → →
    5   a . . b b .                       ← ← ← ← → →
    4   a . . b b .                       ← ← ← ← → →
    3   a + + b b .    +  a = succ b      ← ← ← ← → →
    2   a + + b b .       b = pred a      → → → → → →
    1   . . . . . .                       → → → → → →
    0   . . . . . .                       ← ← ← ← ← ←
        0 1 2 3 4 5  s

On the left side of the ring the vertex is in `a`, and `b` is free to change. On the right side it is the other way around. So
one clockwise turn leads from a vertex to its successor. When `a` holds the vertex 0, which has no predecessor, the lower left
corner of the ring is cut open, and a stem leads from there down to the origin.

The coordinate `t` is pushed up inside the tubes and down outside. On the floor `t = 0` everything is pushed into the stem, so a
stable cluster meets a tube. No tube reaches the ceiling, so the cluster also has a point outside. But it cannot lie across the
side of a tube. On the inner edge of the ring `s` is pushed to the left, on the outer edge it is pushed to the right, and the
registers are pushed toward the middle of the tube. What remains are the open ends.
-/

noncomputable section
namespace NashFromLpn.Tube
open Complexity Cryptography Grid

variable {n : ℕ}

/-! ## Points -/

abbrev Axis (n : ℕ) : Type := Bool ⊕ Fin n ⊕ Fin n

@[match_pattern] abbrev Axis.s : Axis n := .inl false
@[match_pattern] abbrev Axis.t : Axis n := .inl true
@[match_pattern] abbrev Axis.a (i : Fin n) : Axis n := .inr (.inl i)
@[match_pattern] abbrev Axis.b (i : Fin n) : Axis n := .inr (.inr i)

abbrev Point (n : ℕ) : Type := Axis n → ℕ

def Point.s (p : Point n) : ℕ := p Axis.s
def Point.t (p : Point n) : ℕ := p Axis.t
def Point.a (p : Point n) : Fin n → ℕ := fun i => p (Axis.a i)
def Point.b (p : Point n) : Fin n → ℕ := fun i => p (Axis.b i)

/-- The vertex `x` is stored as a corner of the cube. -/
def corner (x : Str n) : Fin n → ℕ := fun i => wall (x i)

/-- A register is read by rounding it to the nearest corner. -/
def vertex (r : Fin n → ℕ) : Str n := fun i => if r i ≤ 4 then 0 else 1

theorem vertex_of_near_corner {r r' : Fin n → ℕ} {x : Str n} (stored : r = corner x) (up : ∀ i, r' i ≤ r i + 1)
    (down : ∀ i, r i ≤ r' i + 1) : vertex r' = x := funext fun i => by
  have cases : x i = 0 ∧ r i = 0 ∨ x i = 1 ∧ r i = 8 :=
    stored ▸ (by decide : ∀ b : F2, b = 0 ∧ wall b = 0 ∨ b = 1 ∧ wall b = 8) (x i)
  have := up i
  have := down i
  obtain ⟨bit, place⟩ | ⟨bit, place⟩ := cases
  exacts [bit ▸ ite_eq_left (by omega), bit ▸ ite_eq_right (by omega)]

/-! ## The rule -/

/-- The lower left corner of the plane, while `a` holds the start of the line. This is the exception to both pictures. -/
def NearStem (p : Point n) : Prop := vertex p.a = 0 ∧ p.s ≤ 1 ∧ p.t ≤ 3

/-- The left picture, with the stem. -/
def OnRing (p : Point n) : Prop :=
  NearStem p ∧ p.s = 0 ∨ ¬NearStem p ∧ p.s ≤ 4 ∧ 2 ≤ p.t ∧ p.t ≤ 7 ∧ (p.s = 0 ∨ 3 ≤ p.s ∨ p.t ≤ 3 ∨ 6 ≤ p.t)

/-- The right picture. -/
def Leftward (p : Point n) : Prop := NearStem p ∨ p.t = 0 ∨ p.s ≤ 3 ∧ 3 ≤ p.t ∧ p.t ≤ 6

variable (I : Line)

/-- Where `a` is pushed. It is cleared on the floor, keeps its vertex in the left half, and follows `b` in the right half. -/
def targetA (p : Point I.n) : Str I.n :=
  if p.t = 0 then 0 else if p.s ≤ 1 then vertex p.a else if p.t ≤ 4 then I.succ.run (vertex p.b) else vertex p.b

/-- Where `b` is pushed. It keeps its vertex in the right half, and follows `a` in the left half. -/
def targetB (p : Point I.n) : Str I.n :=
  if 2 ≤ p.s then vertex p.b else if p.t ≤ 4 then I.pred.run (vertex p.a) else vertex p.a

/-- The point lies over the ring, and the registers that are in use there have reached their targets. -/
def InTube (p : Point I.n) : Prop :=
  OnRing p ∧ (p.s ≤ 2 → p.a = corner (targetA I p)) ∧ (1 ≤ p.s → p.b = corner (targetB I p))

open Classical in
def rule : Rule (Axis I.n) := fun p => fun
  | Axis.s => if Leftward p then 0 else 1
  | Axis.t => if InTube I p then 1 else 0
  | Axis.a i => targetA I p i
  | Axis.b i => targetB I p i

/-- One of the two registers holds a loose end. -/
def ShowsEnd (p : Point I.n) : Prop := I.IsEnd (vertex p.a) ∨ I.IsEnd (vertex p.b)

variable {I} {Q : Set (Point I.n)}

/-! ## A stable cluster lies partly inside the tubes and partly outside -/

/-- Outside the tubes a cluster would sink to the floor, and be swept into the stem. -/
theorem meets_tube (stable : IsStable (rule I) Q) : ∃ p ∈ Q, InTube I p := by
  by_contra! outside
  obtain ⟨p, hp⟩ : Q.Nonempty := stable.nonempty
  have floor : ∀ q ∈ Q, q.t = 0 := stable.pinned Axis.t 0 fun q hq => ite_eq_right (outside q hq)
  have left : p.s = 0 := stable.pinned Axis.s 0 (fun q hq => ite_eq_left (.inr (.inl (floor q hq)))) p hp
  have cleared : p.a = corner 0 := funext fun i =>
    stable.pinned (Axis.a i) 0 (fun q hq => congrFun (ite_eq_left (floor q hq) : targetA I q = 0) i) p hp
  have stem : NearStem p :=
    ⟨vertex_of_near_corner cleared (fun _ => Nat.le_succ _) fun _ => Nat.le_succ _, by omega, by simp [floor p hp]⟩
  exact outside p hp ⟨.inl ⟨stem, left⟩, fun _ => by rwa [targetA, ite_eq_left (floor p hp)], by omega⟩

/-- Inside them it would rise to the ceiling, where there is no tube. -/
theorem leaves_tube (stable : IsStable (rule I) Q) : ∃ q ∈ Q, ¬InTube I q := by
  by_contra! inside
  obtain ⟨p, hp⟩ : Q.Nonempty := stable.nonempty
  have ceiling : p.t = 8 := stable.pinned Axis.t 1 (fun q hq => ite_eq_left (inside q hq)) p hp
  simpa [OnRing, NearStem, ceiling] using (inside p hp).1

/-! ## It cannot lie across the side of a tube

In this section the cluster has a point `p` that is in a tube and shows no loose end. -/

section
variable (stable : IsStable (rule I) Q) {p : Point I.n} (hp : p ∈ Q) (inside : InTube I p) (middle : ¬ShowsEnd I p)
include stable

theorem near : ∀ q ∈ Q, ∀ r ∈ Q, q.s ≤ r.s + 1 ∧ q.t ≤ r.t + 1 :=
  fun q hq r hr => ⟨stable.adjacent q hq r hr _, stable.adjacent q hq r hr _⟩

include hp inside

/-- A register that is in use at `p` sits in a corner, so the whole cluster reads the same vertex from it. -/
theorem same_vertices : ∀ q ∈ Q, (p.s ≤ 2 → vertex q.a = targetA I p) ∧ (1 ≤ p.s → vertex q.b = targetB I p) := fun q hq =>
  have up := stable.adjacent q hq p hp
  have down := stable.adjacent p hp q hq
  ⟨fun used => vertex_of_near_corner (inside.2.1 used) (fun _ => up _) fun _ => down _,
    fun used => vertex_of_near_corner (inside.2.2 used) (fun _ => up _) fun _ => down _⟩

include middle

/-- The cluster stays over the ring. On an edge of the ring, all its points would push `s` the same way. -/
theorem stays_on_ring : ∀ q ∈ Q, OnRing q := fun q hq => by_contra fun off => by
  have on := inside.1
  have near := near stable
  have vertices := same_vertices stable hp inside
  -- No tube runs into the cut, since 0 is not a successor.
  have uncut : I.succ.run (vertex p.b) ≠ 0 := fun zero => middle <| .inr <| .inl fun back => by
    rw [zero, I.source.1] at back
    exact I.source.2 (by rwa [← back] at zero)
  have alike (r : Point I.n) (hr : r ∈ Q) : Leftward r ↔ Leftward p := by
    grind (splits := 40) [OnRing, Leftward, NearStem, targetA]
  by_cases left : Leftward p
  · have : ∀ r ∈ Q, r.s = 0 := stable.pinned Axis.s 0 fun r hr => ite_eq_left ((alike r hr).2 left)
    grind (splits := 40) [OnRing, Leftward, NearStem]
  · have : p.s = 8 := stable.pinned Axis.s 1 (fun r hr => ite_eq_right (mt (alike r hr).1 left)) p hp
    simp [OnRing, this] at on

/-- If a register is in use anywhere in the cluster, then all of the cluster has the same target for it. Where the two halves of
the ring meet, this is because `succ` and `pred` undo each other. -/
theorem same_targets {q r : Point I.n} (hq : q ∈ Q) (hr : r ∈ Q) :
    (q.s ≤ 2 → targetA I r = targetA I p) ∧ (1 ≤ q.s → targetB I r = targetB I p) := by
  have near := near stable
  have vertices := same_vertices stable hp inside r hr
  have ring := stays_on_ring stable hp inside middle
  grind (splits := 40) [targetA, targetB, OnRing, NearStem, ShowsEnd, Line.IsEnd]

/-- So the registers in use reach their targets, and the whole cluster lies within the tube. -/
theorem stays_in_tube : ∀ q ∈ Q, InTube I q := fun q hq => by
  have same {r} (hr : r ∈ Q) := same_targets stable hp inside middle hq hr
  refine ⟨stays_on_ring stable hp inside middle q hq, fun used => funext fun i => ?_, fun used => funext fun i => ?_⟩
  · exact stable.pinned (Axis.a i) _ (fun r hr => congrFun (((same hr).1 used).trans ((same hq).1 used).symm) i) q hq
  · exact stable.pinned (Axis.b i) _ (fun r hr => congrFun (((same hr).2 used).trans ((same hq).2 used).symm) i) q hq

end

/-- **Every stable cluster shows a loose end.** -/
theorem cluster_shows_end (stable : IsStable (rule I) Q) : ∃ p ∈ Q, ShowsEnd I p := by
  obtain ⟨p, hp, inside⟩ := meets_tube stable
  obtain ⟨q, hq, outside⟩ := leaves_tube stable
  exact ⟨p, hp, by_contra fun middle => outside (stays_in_tube stable hp inside middle q hq)⟩

open Classical in
/-- Tries the two vertices that each of the points shows, and returns the first loose end. -/
def firstEnd (I : Line) {K : ℕ} (points : Fin K → Point I.n) : Str I.n :=
  (((List.ofFn points).flatMap fun p => [vertex p.a, vertex p.b]).find? fun x => I.IsEnd x).getD 0

theorem isEnd_firstEnd {K : ℕ} {points : Fin K → Point I.n} (h : ∃ p ∈ Set.range points, ShowsEnd I p) :
    I.IsEnd (firstEnd I points) := by
  obtain ⟨p, mem, shows⟩ := h
  unfold firstEnd
  generalize found : List.find? _ _ = result
  obtain _ | x := result
  · have none (x) (hx : x ∈ [vertex p.a, vertex p.b]) : ¬I.IsEnd x := by
      simpa using List.find?_eq_none.1 found x (List.mem_flatMap.2 ⟨p, List.mem_ofFn.2 mem, hx⟩)
    exact (shows.elim (none _ (by simp)) (none _ (by simp))).elim
  · simpa using List.find?_some found

end NashFromLpn.Tube
