import RandomWiring.Comparison

/-!
# The parts of a gadget

Without its double path, a gadget splits into trees, one for each off-path port. The *main* trees are those at the exit
port and at the off-path inputs other than the entry port. They evaluate the formula. We follow the encryption through
the *active* nodes: the double path, and those nodes of the main trees that are close enough to have all their inputs
from the gadget. They take the place of the paper's `Λ`, apart from the tree below the entry port, which is treated in
`Entry`. This file finds the wires that enter and leave the active nodes.
-/

namespace RandomWiring.Gadget

variable {a h H n : ℕ} {W : Wiring a h} {route : Route a} (G : Gadget W route H) {y y' : Fin h} {q q' : Port a}
  {i j : Fin a}

/-- The port leads away from the double path. -/
def Outward (y : Fin h) (q : Port a) : Prop := ¬G.path.Uses y q ∧ (0 < G.dist y → q ≠ G.parent y)

/-- A wire leads away from the double path, from the port `q` of the node `y` to the port `q'` of the node `y'`. -/
structure Child (y : Fin h) (q : Port a) (y' : Fin h) (q' : Port a) : Prop where
  mate : W.mate (y, q) = (y', q')
  mem : y ∈ G.nodes
  mem' : y' ∈ G.nodes
  outward : G.Outward y q
  dist : G.dist y' = G.dist y + 1
  round : G.round y' = nextRound (G.round y) q
  parent : G.parent y' = q'

/-- The port of the double path behind which a given port lies. -/
def base (y : Fin h) (q : Port a) : Fin h × Port a := (fun e => W.mate (e.1, G.parent e.1))^[G.dist y] (y, q)

/-- The port belongs to a main tree, or is the port of the double path at which such a tree begins. -/
def Main (y : Fin h) (q : Port a) : Prop :=
  match G.base y q with
  | (y, .inl j) => (y, j) ≠ G.path.entry
  | (y, .inr i) => (y, i) = G.path.exit

/-- The node is on the double path or in a main tree, and one can go down from it to the bottom of the window without
passing the distance `2 H`. -/
structure Active (y : Fin h) : Prop where
  mem : y ∈ G.nodes
  grounded : G.dist y + G.round y ≤ 2 * H
  main : 0 < G.dist y → ∀ q, G.Main y q

/-- The node of column `y` in round `ρ` of the window is active. -/
def ActiveIn (ρ : ℕ) (y : Fin h) : Prop := G.Active y ∧ G.round y = ρ

/-- The wire leads from an active node to a node of the window that is not active. -/
def Leaves (v : Position a h) : Prop := G.Active v.1 ∧ G.round v.1 < H ∧ ¬G.ActiveIn (G.round v.1 + 1) (W.symm v).1

/-! ## The double path -/

theorem eight_le (G : Gadget W route H) : 8 ≤ H := by
  have := G.short
  have := G.path.long
  omega

theorem activeIn_column (p : Fin 2) {k : ℕ} (le : k ≤ G.path.length) :
    G.ActiveIn ((H + 1) / 2 + k) (G.path.column p k) := by
  obtain ⟨mem, zero, round⟩ := G.on_path p k le
  have := G.round_mem _ mem
  exact ⟨⟨mem, by omega, by omega⟩, round⟩

variable {G}

theorem dist_of_uses (uses : G.path.Uses y q) : G.dist y = 0 := by
  obtain ⟨p, k, lt, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := uses
  all_goals exact (G.on_path p _ (by omega)).2.1

theorem main_inl (zero : G.dist y = 0) : G.Main y (.inl j) ↔ (y, j) ≠ G.path.entry := by
  rw [Main, base, zero]
  rfl

theorem main_inr (zero : G.dist y = 0) : G.Main y (.inr i) ↔ (y, i) = G.path.exit := by
  rw [Main, base, zero]
  rfl

/-! ## The trees -/

theorem child (mem : y ∈ G.nodes) (near : G.dist y < 2 * H) (outward : G.Outward y q)
    (inside : 1 ≤ nextRound (G.round y) q ∧ nextRound (G.round y) q ≤ H) (mate : W.mate (y, q) = (y', q')) :
    G.Child y q y' q' := by
  obtain ⟨mem', dist, round, parent⟩ := G.away y mem near q outward.1 outward.2 inside.1 inside.2 y' q' mate
  exact ⟨mate, mem, mem', outward, dist, round, parent⟩

theorem child_of_parent (mem' : y' ∈ G.nodes) (pos : 0 < G.dist y') (parent : G.parent y' = q')
    (mate : W.mate (y', q') = (y, q)) : G.Child y q y' q' := by
  obtain ⟨mem, dist, round, outward⟩ := G.toward y' mem' pos y q (parent ▸ mate)
  refine ⟨Wiring.mate_symm mate, mem, mem', outward, dist.symm, ?_, parent⟩
  have := G.round_mem y' mem'
  rw [round, parent]
  cases q' <;> cases mate <;> simp only [nextRound, Sum.elim_inl, Sum.elim_inr] <;> omega

theorem exists_parent (mem : y' ∈ G.nodes) (pos : 0 < G.dist y') : ∃ y q, G.Child y q y' (G.parent y') :=
  ⟨_, _, child_of_parent (y := (W.mate (y', G.parent y')).1) (q := (W.mate (y', G.parent y')).2) mem pos rfl rfl⟩

theorem Child.mate_parent (child : G.Child y q y' q') : W.mate (y', G.parent y') = (y, q) :=
  child.parent ▸ Wiring.mate_symm child.mate

theorem Child.main_iff (child : G.Child y q y' q') (r : Port a) : G.Main y' r ↔ G.Main y q := by
  have same : G.base y' r = G.base y q := by
    rw [base, child.dist, Function.iterate_succ_apply]
    exact congrArg _ child.mate_parent
  rw [Main, Main, same]

theorem Child.outward' (child : G.Child y q y' q') {r : Port a} (other : r ≠ q') : G.Outward y' r :=
  ⟨fun uses => by have := dist_of_uses uses; have := child.dist; omega, fun _ => child.parent ▸ other⟩

/-- A step away from the double path changes the round by one. -/
theorem round_near_middle (mem : y ∈ G.nodes) :
    (H + 1) / 2 ≤ G.round y + G.dist y ∧ G.round y ≤ (H + 1) / 2 + G.path.length + G.dist y := by
  induction dist : G.dist y generalizing y with
  | zero =>
    obtain ⟨p, k, le, rfl⟩ := G.of_dist_zero y mem dist
    have := (G.on_path p k le).2.2
    omega
  | succ d ih =>
    obtain ⟨y₀, q, child⟩ := exists_parent mem (by omega)
    have := ih child.mem (by have := child.dist; omega)
    rw [child.round]
    cases q <;> simp only [nextRound, Sum.elim_inl, Sum.elim_inr] <;> omega

/-! ## The wires at the active nodes -/

theorem active_of_main (mem : y ∈ G.nodes) (grounded : G.dist y + G.round y ≤ 2 * H) (main : G.Main y q) :
    G.Active y := by
  refine ⟨mem, grounded, fun pos r => ?_⟩
  obtain ⟨_, _, child⟩ := exists_parent mem pos
  exact (child.main_iff r).2 ((child.main_iff q).1 main)

/-- Apart from the entry port, the active nodes read only from active nodes. The wire is on the double path or in a main
tree. -/
theorem ActiveIn.input (active : G.ActiveIn (n + 2) y) (other : (y, j) ≠ G.path.entry) (wire : W (y, j) = (y', i)) :
    G.ActiveIn (n + 1) y' ∧ (G.path.Uses y (.inl j) ∧ G.dist y' = 0 ∨ ¬G.path.Uses y (.inl j) ∧ G.Main y' (.inr i) ∧
      (G.Child y (.inl j) y' (.inr i) ∨ G.Child y' (.inr i) y (.inl j))) := by
  obtain ⟨⟨mem, grounded, main⟩, round⟩ := active
  have mate : W.mate (y, .inl j) = (y', .inr i) := by simp only [Wiring.mate, wire]
  have main : G.Main y (.inl j) := (G.dist y).eq_zero_or_pos.elim (fun zero => (main_inl zero).2 other) (main · _)
  by_cases uses : G.path.Uses y (.inl j)
  · obtain ⟨p, k, lt, ⟨-, ⟨⟩⟩ | ⟨rfl, ⟨⟩⟩⟩ := id uses
    cases (G.path.wire p k lt).symm.trans wire
    have upper := (G.activeIn_column p lt).2
    have lower := G.activeIn_column p lt.le
    exact ⟨⟨lower.1, by have := lower.2; rw [Nat.succ_eq_add_one] at upper; omega⟩,
      .inl ⟨uses, (G.on_path p k lt.le).2.1⟩⟩
  by_cases toward : 0 < G.dist y ∧ G.parent y = .inl j
  · have child := child_of_parent mem toward.1 toward.2 mate
    have : G.round y = G.round y' + 1 := child.round
    have := child.dist
    have main' := (child.main_iff _).1 main
    exact ⟨⟨active_of_main child.mem (by omega) main', by omega⟩, .inr ⟨uses, main', .inr child⟩⟩
  · have child := child mem (by omega) ⟨uses, fun pos same => toward ⟨pos, same.symm⟩⟩
      (by have := G.round_mem y mem; simp only [nextRound, Sum.elim_inl]; omega) mate
    have : G.round y' = G.round y - 1 := child.round
    have := child.dist
    have main' := (child.main_iff (.inr i)).2 main
    exact ⟨⟨active_of_main child.mem' (by omega) main', by omega⟩, .inr ⟨uses, main', .inl child⟩⟩

/-- A wire that leaves the active nodes is an off-path output other than the exit port, or it is far from the double
path. -/
theorem Leaves.cases (leaves : G.Leaves (y, i)) :
    G.Outward y (.inr i) ∧ (G.dist y = 0 ∧ (y, i) ≠ G.path.exit ∨ H ≤ G.dist y) := by
  obtain ⟨⟨mem, grounded, main⟩, inside, inactive⟩ := leaves
  dsimp only at mem grounded main inside inactive
  have outward : G.Outward y (.inr i) := by
    constructor
    · rintro ⟨p, k, lt, ⟨rfl, ⟨⟩⟩ | ⟨-, ⟨⟩⟩⟩
      rw [← G.path.wire p k lt, Equiv.symm_apply_apply, (G.activeIn_column p lt.le).2] at inactive
      exact inactive (G.activeIn_column p (k := k + 1) lt)
    · intro pos parent
      have child : G.Child (W.symm (y, i)).1 (.inl (W.symm (y, i)).2) y (.inr i) :=
        child_of_parent mem pos parent.symm rfl
      have : G.round y = G.round (W.symm (y, i)).1 - 1 := child.round
      have := child.dist
      have := G.round_mem y mem
      exact inactive ⟨active_of_main child.mem (by omega) ((child.main_iff (.inr i)).1 (main pos _)), by omega⟩
  refine ⟨outward, by_contra fun neither => ?_⟩
  have child : G.Child y (.inr i) (W.symm (y, i)).1 (.inl (W.symm (y, i)).2) :=
    child mem (by omega) outward ⟨Nat.le_add_left .., inside⟩ rfl
  have round : G.round (W.symm (y, i)).1 = G.round y + 1 := child.round
  have main : G.Main y (.inr i) := (G.dist y).eq_zero_or_pos.elim
    (fun zero => (main_inr zero).2 (by_contra fun ne => neither (.inl ⟨zero, ne⟩))) (main · _)
  exact inactive ⟨⟨child.mem', by have := child.dist; omega, fun _ r => (child.main_iff r).2 main⟩, round⟩

/-- The outputs of the sink other than the exit port leave the active nodes. -/
theorem leaves_sink (other : i ≠ G.path.exit.2) : G.Leaves (G.path.exit.1, i) := by
  obtain ⟨mem, zero, round⟩ : G.path.exit.1 ∈ G.nodes ∧ G.dist G.path.exit.1 = 0 ∧
    G.round G.path.exit.1 = (H + 1) / 2 + G.path.length := G.on_path 0 _ le_rfl
  have inside : G.round G.path.exit.1 < H := by have := G.short; have := G.eight_le; omega
  have off : ¬G.path.Uses G.path.exit.1 (.inr i) := by
    rintro ⟨p, k, lt, ⟨same, -⟩ | ⟨-, ⟨⟩⟩⟩
    exact lt.ne' ((G.path.column_eq_iff 0 p _ k le_rfl lt.le).1 same).1
  refine ⟨(G.activeIn_column 0 le_rfl).1, inside, fun active => ?_⟩
  have child : G.Child G.path.exit.1 (.inr i) (W.symm (G.path.exit.1, i)).1 (.inl (W.symm (G.path.exit.1, i)).2) :=
    child mem (by omega) ⟨off, by omega⟩ ⟨Nat.le_add_left .., inside⟩ rfl
  have main := (child.main_iff (.inr i)).1 (active.1.main (by have := child.dist; omega) _)
  exact other (congrArg Prod.snd ((main_inr zero).1 main))

end RandomWiring.Gadget
