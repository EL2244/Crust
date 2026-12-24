import ConcreteGap.Halves.Network

/-!
# What one half knows about the other

In each turn one half of the circuit works and the other waits. We are generous to the waiting half. It receives as a
*gift* the whole strategy of the working half, which says what would cross the cut until the end of the interval, whatever
the waiting half might send. With this it can play out the interval alone. The gift is fixed by what the working half knew
at the start of the interval, and from this comes a form of the rectangle property of communication complexity.
-/

noncomputable section
namespace ConcreteGap
open Complexity Finset Classical

variable {X : Type} [Fintype X]

/-- A time for each vertex, at which it is evaluated. -/
structure Network.Clock (N : Network X) where
  time : X → ℕ
  mono : ∀ v, ∀ u ∈ N.args v, time u ≤ time v

variable {N : Network X}

/-- A turn of the vertices in `half`. Its interval runs from `start` to `stop`, and the following one ends at `next`. -/
structure Turn (clock : N.Clock) where
  half : X → Prop
  (start stop next : ℕ)

namespace Turn
variable {clock : N.Clock} (t : Turn clock) (P : N.Program)

/-- The vertices of the working half, up to the end of the interval. -/
def side : Finset X := {v | t.half v ∧ clock.time v < t.stop}

/-- Its gates and forks in the interval. -/
def active : Finset X := {v | t.half v ∧ clock.time v < t.stop ∧ t.start ≤ clock.time v ∧ v ∉ N.inputs}

/-- Its vertices whose values have left it by the end of the interval. -/
def exits : Finset X :=
  {u | t.half u ∧ clock.time u < t.stop ∧ (u = N.output ∨ ∃ v, u ∈ N.args v ∧ ¬t.half v ∧ clock.time v < t.stop)}

/-- The inputs of the waiting half that are read by the end of the next interval. -/
def exposed : Finset X := {v | v ∈ N.inputs ∧ ¬t.half v ∧ clock.time v < t.next}

/-- The values at the exits, as a function of what the waiting half sends. -/
def gift (x : X → F2) (z : X → F2) (u : t.exits) : F2 := P.respond t.side t.active x z u

/-- The inputs `x` and `y` look the same to the waiting half. -/
structure Same (x y : X → F2) : Prop where
  exposed : ∀ v ∈ t.exposed, x v = y v
  gift : t.gift P x = t.gift P y

/-- The turn `t'` comes directly after `t`, and belongs to the other half. -/
structure Precedes (t' : Turn clock) : Prop where
  disjoint : ∀ v, t.half v → ¬t'.half v
  start : t'.start = t.stop
  stop : t'.stop = t.next

variable {t P} {x y : X → F2}

theorem mem_side {v : X} : v ∈ t.side ↔ t.half v ∧ clock.time v < t.stop := by simp [side]

theorem mem_active {v : X} :
    v ∈ t.active ↔ t.half v ∧ clock.time v < t.stop ∧ t.start ≤ clock.time v ∧ v ∉ N.inputs := by simp [active]

theorem mem_exits {u : X} : u ∈ t.exits ↔
    t.half u ∧ clock.time u < t.stop ∧ (u = N.output ∨ ∃ v, u ∈ N.args v ∧ ¬t.half v ∧ clock.time v < t.stop) := by
  simp [exits]

theorem mem_exposed {v : X} : v ∈ t.exposed ↔ v ∈ N.inputs ∧ ¬t.half v ∧ clock.time v < t.next := by simp [exposed]

/-- The waiting half reads only its own vertices and exits. -/
theorem exit_of_read {u v : X} (reads : u ∈ N.args v) (waits : ¬t.half v) (early : clock.time v < t.stop)
    (works : t.half u) : u ∈ t.exits :=
  mem_exits.2 ⟨works, (clock.mono v u reads).trans_lt early, .inr ⟨v, reads, waits, early⟩⟩

/-- The gift is determined by the inputs of the working half and its values before the interval. -/
theorem gift_congr (h : ∀ v, t.half v → clock.time v < t.stop → clock.time v < t.start ∨ v ∈ N.inputs →
    P.value x v = P.value y v) : t.gift P x = t.gift P y := by
  unfold gift
  rw [P.respond_congr fun v hv idle => h v (mem_side.1 hv).1 (mem_side.1 hv).2 (by grind [mem_active, mem_side])]

/-- **The waiting half can play out the interval alone.** -/
theorem Same.value_eq (same : t.Same P x y) (le : t.stop ≤ t.next) :
    ∀ v, clock.time v < t.stop → (t.half v → v ∈ t.exits) → P.value x v = P.value y v := by
  refine N.induction fun v ih early visible => ?_
  by_cases works : t.half v
  · have computed (w) (hw : w ∈ t.active) := (mem_active.1 hw).2.2.2
    have side := mem_side.2 ⟨works, early⟩
    calc P.value x v = t.gift P x (P.value x) ⟨v, visible works⟩ :=
          (P.respond_eq_value computed side fun _ _ _ _ _ _ => rfl).symm
      _ = t.gift P y (P.value x) ⟨v, visible works⟩ := by rw [same.gift]
      _ = P.value y v := P.respond_eq_value computed side fun w hw u reads outside lt =>
          have early := (clock.mono w u reads).trans_lt (mem_active.1 hw).2.1
          ih u lt early fun works => absurd (mem_side.2 ⟨works, early⟩) outside
  · exact P.value_congr (fun input => same.exposed v (mem_exposed.2 ⟨input, works, by omega⟩)) fun u reads =>
      ih u (N.time_lt v u reads) ((clock.mono v u reads).trans_lt early) (exit_of_read reads works early)

/-- **The rectangle property.** If each half makes a change that the other does not notice, they can make both at once.
Until the first interval ends, each half then behaves as if only its own change had been made. -/
theorem Precedes.rectangle {t' : Turn clock} (h : t.Precedes t') (le : t.stop ≤ t.next) (le' : t'.stop ≤ t'.next)
    {e d : X → F2} (he : t.Same P (x + e) x) (hd : t'.Same P (x + d) x) :
    t'.gift P (x + e + d) = t'.gift P (x + e) := by
  obtain ⟨disjoint, start, stop⟩ := h
  have e_zero (v) (hv : v ∈ t.exposed) : e v = 0 := by simpa using he.exposed v hv
  have d_zero (v) (hv : v ∈ t'.exposed) : d v = 0 := by simpa using hd.exposed v hv
  -- What crosses the cut is not affected by either change.
  have crossing (u) (early : clock.time u < t.stop) (exit : t.half u → u ∈ t.exits) (exit' : t'.half u → u ∈ t'.exits) :
      P.value (x + e) u = P.value (x + d) u :=
    (he.value_eq le u early exit).trans (hd.value_eq le' u (by omega) exit').symm
  have mixed : ∀ v, clock.time v < t.stop →
      (t.half v → P.value (x + e + d) v = P.value (x + e) v) ∧
        (¬t.half v → P.value (x + e + d) v = P.value (x + d) v) := by
    refine N.induction fun v ih early => ⟨fun hv => ?_, fun hv => ?_⟩
    · refine P.value_congr (fun input => ?_) fun u reads => ?_
      · simp [d_zero v (mem_exposed.2 ⟨input, disjoint v hv, by omega⟩)]
      · have hu := (clock.mono v u reads).trans_lt early
        obtain ⟨inside, outside⟩ := ih u (N.time_lt v u reads) hu
        by_cases works : t.half u
        · exact inside works
        · exact (outside works).trans
            (crossing u hu (absurd · works) (exit_of_read reads (disjoint v hv) (by omega))).symm
    · refine P.value_congr (fun input => ?_) fun u reads => ?_
      · simp [e_zero v (mem_exposed.2 ⟨input, hv, by omega⟩)]
      · have hu := (clock.mono v u reads).trans_lt early
        obtain ⟨inside, outside⟩ := ih u (N.time_lt v u reads) hu
        by_cases works : t.half u
        · exact (inside works).trans (crossing u hu (exit_of_read reads hv early) (absurd · (disjoint u works)))
        · exact outside works
  -- So the next gift does not depend on `e`.
  have blind {y y' : X → F2} (inputs : ∀ v, e v = 0 → y v = y' v)
      (values : ∀ v, clock.time v < t.stop → ¬t.half v → P.value y v = P.value y' v) : t'.gift P y = t'.gift P y' := by
    refine gift_congr fun v hv early known => ?_
    have waits : ¬t.half v := fun works => disjoint v works hv
    rcases known with past | input
    · exact values v (by omega) waits
    · rw [P.value_input input, P.value_input input]
      exact inputs v (e_zero v (mem_exposed.2 ⟨input, waits, by omega⟩))
  calc t'.gift P (x + e + d) = t'.gift P (x + d) := blind (fun v h => by simp [h]) fun v hv => (mixed v hv).2
    _ = t'.gift P x := hd.gift
    _ = t'.gift P (x + e) :=
        blind (fun v h => by simp [h]) fun v hv waits => (he.value_eq le v hv (absurd · waits)).symm

end Turn
end ConcreteGap
