import RandomWiring.Fault.Filling

/-!
# The codewords that the active nodes will carry

The comparison on the double path and the configurations of the trees fit together, because the word `u` stays on the
two paths: it cancels at the exit port. The result is a *trail*, a family of codewords on the active nodes, indexed by
the input `x` of the formula `Φ` and the word `u` at the entry port. It *spills* whatever can be read off the wires that
leave the active nodes within the window.
-/

noncomputable section
namespace RandomWiring
open Complexity Gadget

variable {F Ω : Type} [Words F] [Bits Ω] {a h H t : ℕ} {N : Network F a h} {route : Route a}

/-- Consistent codewords on the active nodes of a gadget that spill `Φ x` if `u ≠ 0`, and nothing else. -/
structure Trail (N : Network F a h) (G : Gadget N.W route H) (key : Position a h → F) (Φ : Ω → F2) where
  /-- The inputs of the node in column `y`. -/
  inputs : Fin h → Ω → F → Fin a → F
  entry : ∀ x u, inputs G.path.entry.1 x u G.path.entry.2 = u
  wire : ∀ n y j y' i, G.ActiveIn (n + 2) y → (y, j) ≠ G.path.entry → N.W (y, j) = (y', i) → ∀ x u,
    inputs y x u j = N.S (N.M.mulVec (inputs y' x u) i + key (y', i))
  /-- At the two ends of the window, a word does not depend on `u`, and it depends on `x` only through two bits. -/
  ends : ∀ y, G.ActiveIn 1 y ∨ G.ActiveIn H y → ∀ x u, inputs y x u = inputs y x 0
  first_round : ∀ y j, G.ActiveIn 1 y → OnTwoBits fun x => inputs y x 0 j
  last_round : ∀ y i, G.ActiveIn H y → OnTwoBits fun x => N.M.mulVec (inputs y x 0) i
  /-- The wires that leave the active nodes within the window reveal `Φ x` if `u ≠ 0`, and nothing else about `x`. -/
  spills : ∀ x x' u, (∀ v, G.Leaves v → N.M.mulVec (inputs v.1 x u) v.2 = N.M.mulVec (inputs v.1 x' u) v.2) ↔
    Φ x = Φ x' ∨ u = 0

/-- A port that leads out of the window leads away from the double path. -/
theorem Gadget.outward_of_outside {G : Gadget N.W route H} {y : Fin h} {q : Port a} (mem : y ∈ G.nodes)
    (pos : 0 < G.dist y) (outside : nextRound (G.round y) q = 0 ∨ H < nextRound (G.round y) q) : G.Outward y q := by
  refine ⟨fun uses => pos.ne' (dist_of_uses uses), ?_⟩
  rintro - rfl
  obtain ⟨mem', -, round, -⟩ := G.toward y mem pos (N.W.mate (y, G.parent y)).1 (N.W.mate (y, G.parent y)).2 rfl
  have := G.round_mem _ mem'
  omega

/-- The two parts of a trail: a comparison on the double path, and codewords on the trees that fit its codewords for
`u = 0` and have taken the formula apart at the distance `t`. -/
structure Trail.Parts (N : Network F a h) (G : Gadget N.W route H) (key : Position a h → F) (Φ : Ω → F2) (t : ℕ) where
  comparison : Comparison N.S N.M G.path key
  trees : Fin h → Ω → Fin a → F
  room : 4 * t + 4 ≤ H
  fills : G.Fills N.S N.M key (fun y x => comparison.inputs y (Φ x) 0) trees
  far : ∀ y ∈ G.nodes, t < G.dist y → ∀ q, G.Outward y q → OnTwoBits (fun x => codeword N.M (trees y x) q) ∧
    (q.isLeft = false → G.round y < G.dist y → ∀ x x', codeword N.M (trees y x) q = codeword N.M (trees y x') q)

namespace Trail.Parts
variable {G : Gadget N.W route H} {key : Position a h → F} {Φ : Ω → F2} (P : Parts N G key Φ t) {y : Fin h}

/-- The comparison on the double path, and the trees elsewhere. -/
def inputs (y : Fin h) (x : Ω) (u : F) : Fin a → F :=
  if G.dist y = 0 then P.comparison.inputs y (Φ x) u else P.trees y x

theorem on_path (zero : G.dist y = 0) (x : Ω) (u : F) : P.inputs y x u = P.comparison.inputs y (Φ x) u := ite_eq_left zero

theorem off_path (pos : 0 < G.dist y) (x : Ω) (u : F) : P.inputs y x u = P.trees y x := ite_eq_right pos.ne'

theorem confined (mem : y ∈ G.nodes) (zero : G.dist y = 0) :
    Confined N.M {j | G.path.Uses y (.inl j) ∨ (y, j) = G.path.entry}
      {i | G.path.Uses y (.inr i) ∨ (y, i) = G.path.exit} (P.comparison.inputs y) := by
  obtain ⟨p, k, le, column⟩ := G.of_dist_zero y mem zero
  exact P.comparison.confined p k le y column

/-- The parts fit together, because on a wire of a main tree neither end depends on `u`. -/
theorem wire {n : ℕ} {y' : Fin h} {i j : Fin a} (active : G.ActiveIn (n + 2) y) (other : (y, j) ≠ G.path.entry)
    (wire : N.W (y, j) = (y', i)) (x : Ω) (u : F) :
    P.inputs y x u j = N.S (N.M.mulVec (P.inputs y' x u) i + key (y', i)) := by
  obtain ⟨-, ⟨uses, zero⟩ | ⟨off, main, child⟩⟩ := active.input other wire
  · rw [P.on_path (dist_of_uses uses), P.on_path zero, P.comparison.wire y j uses, wire]
  have upper : P.inputs y x u j = P.trees y x j := by
    obtain zero | pos := (G.dist y).eq_zero_or_pos
    · rw [P.on_path zero, P.fills.on_path y zero, (P.confined active.1.mem zero).input j (not_or.2 ⟨off, other⟩)]
    · rw [P.off_path pos]
  have lower : N.M.mulVec (P.inputs y' x u) i = N.M.mulVec (P.trees y' x) i := by
    obtain zero | pos := (G.dist y').eq_zero_or_pos
    · rw [P.on_path zero, P.fills.on_path y' zero]
      simpa only [← (main_inr zero).1 main] using P.comparison.exit (Φ x) u
    · rw [P.off_path pos]
  rw [upper, lower]
  rcases child with child | child
  · have equation : N.M.mulVec (P.trees y' x) i = N.S.symm (P.trees y x j) + key (N.W (y, j)) := P.fills.wire child x
    rw [equation, wire, LinearBits.add_add_cancel_right, Equiv.apply_symm_apply]
  · exact P.fills.wire child x

/-- If `u ≠ 0`, then the value of the formula shows at an output of the sink. -/
theorem shows {x x' : Ω} {u : F}
    (same : ∀ v, G.Leaves v → N.M.mulVec (P.inputs v.1 x u) v.2 = N.M.mulVec (P.inputs v.1 x' u) v.2) :
    Φ x = Φ x' ∨ u = 0 := by
  have other : G.path.output 1 0 ≠ G.path.exit.2 := by
    simp [DoublePath.exit, DoublePath.first, Fin.ext_iff, G.path.output_source]
  have same := same _ (leaves_sink other)
  simp only [P.on_path (y := G.path.exit.1) (G.on_path 0 _ le_rfl).2.1] at same
  rcases F2.eq_zero_or_one (Φ x) with value | value <;> rcases F2.eq_zero_or_one (Φ x') with value' | value' <;>
    rw [value, value'] at same ⊢
  · exact .inl rfl
  · exact .inr (P.comparison.shows _ other u same.symm)
  · exact .inr (P.comparison.shows _ other u same)
  · exact .inl rfl

/-- Nothing else shows. The wires that leave the double path are silent for `u = 0`, and those that leave a tree are so
far out that they are constant. -/
theorem hides {x x' : Ω} {u : F} (hidden : Φ x = Φ x' ∨ u = 0) {i : Fin a} (leaves : G.Leaves (y, i)) :
    N.M.mulVec (P.inputs y x u) i = N.M.mulVec (P.inputs y x' u) i := by
  obtain ⟨outward, ⟨zero, other⟩ | distant⟩ := leaves.cases
  · simp only [P.on_path zero]
    obtain same | rfl := hidden
    · rw [same]
    · have silent := (P.confined leaves.1.mem zero).output i (not_or.2 ⟨outward.1, other⟩)
      exact (silent _).trans (silent _).symm
  · have := P.room
    simp only [P.off_path (show 0 < G.dist y by omega)]
    exact (P.far y leaves.1.mem (by omega) _ outward).2 rfl (leaves.2.1.trans_le distant) x x'

/-- The first and the last round of the window lie beyond the distance `t`. -/
theorem far_of_end (P : Parts N G key Φ t) (atEnd : G.ActiveIn 1 y ∨ G.ActiveIn H y) : t < G.dist y := by
  have := G.short
  have := P.room
  rcases atEnd with ⟨active, round⟩ | ⟨active, round⟩ <;> have := round_near_middle active.mem <;> omega

/-- So the word at a port that leads out of the window depends only on two bits. -/
theorem onTwoBits (atEnd : G.ActiveIn 1 y ∨ G.ActiveIn H y) (q : Port a)
    (outside : nextRound (G.round y) q = 0 ∨ H < nextRound (G.round y) q) :
    OnTwoBits fun x => codeword N.M (P.inputs y x 0) q := by
  have mem : y ∈ G.nodes := atEnd.elim (·.1.mem) (·.1.mem)
  have pos := Nat.zero_lt_of_lt (P.far_of_end atEnd)
  simp only [P.off_path pos]
  exact (P.far y mem (P.far_of_end atEnd) q (outward_of_outside mem pos outside)).1

end Trail.Parts

/-- If the double path compares, and trees that fit well into the window can evaluate `Φ`, then there is a trail. -/
theorem exists_trail (mds : IsMDS N.M) (G : Gadget N.W route H) {key : Position a h → F}
    (C : Comparison N.S N.M G.path key) {Φ : Ω → F2} (produces : Produces N.S N.M OnTwoBits t Φ)
    (room : 4 * t + 4 ≤ H) : Nonempty (Trail N G key Φ) := by
  obtain ⟨trees, fills, far⟩ := G.exists_fills_of_produces mds produces room key fun y B => C.inputs y B 0
  have P : Trail.Parts N G key Φ t := ⟨C, trees, room, fills, far⟩
  exact ⟨{
    inputs := P.inputs
    entry := fun x u => by rw [P.on_path (y := G.path.entry.1) (G.on_path 0 0 (Nat.zero_le _)).2.1, P.comparison.entry]
    wire := fun _ _ _ _ _ => P.wire
    ends := fun y atEnd x u => by simp only [P.off_path (Nat.zero_lt_of_lt (P.far_of_end atEnd))]
    first_round := fun y j active => P.onTwoBits (.inl active) (.inl j) (.inl (by simp [nextRound, active.2]))
    last_round := fun y i active => P.onTwoBits (.inr active) (.inr i) (.inr (by simp [nextRound, active.2]))
    spills := fun _ _ _ => ⟨P.shows, fun hidden v leaves => P.hides (y := v.1) (i := v.2) hidden leaves⟩ }⟩

end RandomWiring
