import RandomWiring.Definitions.Admissible
import RandomWiring.Wiring.Controls

/-!
# Gadgets

A gadget is a double path together with the nodes near it, which form trees (Definitions 11.1 and 11.4). This is a
matter of the wiring alone. Our definition differs from the paper's in two ways. The nodes of a gadget have to lie in
distinct columns, as they do in almost every wiring, so a node can be named by its column. And the outermost nodes may
be joined to each other, since the fault does not reach those wires.
-/

namespace RandomWiring

variable {a h : ℕ}

/-- The other end of the wire at a port of a column. -/
def Wiring.mate (W : Wiring a h) : Fin h × Port a → Fin h × Port a
  | (y, .inl j) => ((W (y, j)).1, .inr (W (y, j)).2)
  | (y, .inr i) => ((W.symm (y, i)).1, .inl (W.symm (y, i)).2)

theorem Wiring.mate_symm {W : Wiring a h} {x x' : Fin h × Port a} (mates : W.mate x = x') : W.mate x' = x := by
  obtain ⟨y, q⟩ := x
  rw [← mates]
  cases q <;> simp [Wiring.mate]

/-- Both paths of a double path have to pass the last `nodes` nodes before the sink from this input to this output. -/
structure Route (a : ℕ) where
  (input output : Fin a)
  nodes : ℕ

/-- The columns and ports of two paths `p = 0, 1` from one node, the *source*, to another, the *sink*, that have no
other column in common. Node number `k` of path `p` lies in `column p k`. The path enters it at `input p k` and leaves
it at `output p k`. -/
structure Outline (h : ℕ) (route : Route a) where
  length : ℕ
  long : route.nodes < length
  column : Fin 2 → ℕ → Fin h
  (input output : Fin 2 → ℕ → Fin a)
  column_eq_iff : ∀ p p' k k', k ≤ length → k' ≤ length →
    (column p k = column p' k' ↔ k = k' ∧ (p = p' ∨ k = 0 ∨ k = length))
  output_source : ∀ p, (output p 0 : ℕ) = p
  input_sink : ∀ p, (input p length : ℕ) = p
  follows_route : ∀ p k, length ≤ k + route.nodes → k < length → input p k = route.input ∧ output p k = route.output

/-- One of the two paths uses the port `q` of the column `y`. The other ports of their nodes are the *off-path*
ports. -/
def Outline.Uses {route : Route a} (c : Outline h route) (y : Fin h) (q : Port a) : Prop :=
  ∃ p k, k < c.length ∧
    (y = c.column p k ∧ q = .inr (c.output p k) ∨ y = c.column p (k + 1) ∧ q = .inl (c.input p (k + 1)))

/-- The wiring has all wires of the outline. -/
def Outline.Present {route : Route a} (c : Outline h route) (W : Wiring a h) : Prop :=
  ∀ p k, k < c.length → W (c.column p (k + 1), c.input p (k + 1)) = (c.column p k, c.output p k)

/-- A double path is an outline that is present in the wiring. -/
structure DoublePath (W : Wiring a h) (route : Route a) extends Outline h route where
  wire : toOutline.Present W

namespace DoublePath
variable {W : Wiring a h} {route : Route a} (path : DoublePath W route)

/-- The port number 0. Input 0 of the source is the *entry port*, and output 0 of the sink is the *exit port*. -/
def first : Fin a := path.output 0 0

/-- If the source is in round `⌈H / 2⌉` of a window, then going down from it through input 0 of each node leads to this
wire at the bottom of the window. -/
def target (H : ℕ) : Position a h := W.down (path.column 0 0, path.first) (List.replicate ((H + 1) / 2) path.first)

end DoublePath

/-- The round of the neighbour at the port `q` of a node in round `ρ`. -/
def nextRound (ρ : ℕ) (q : Port a) : ℕ := q.elim (fun _ => ρ - 1) fun _ => ρ + 1

/-- A gadget in a window with the rounds `1, …, H`. It is a double path with trees attached, and these contain all nodes
that can be reached from it by at most `2 H` steps up or down within the window. -/
structure Gadget (W : Wiring a h) (route : Route a) (H : ℕ) where
  path : DoublePath W route
  short : 8 * path.length ≤ H
  nodes : Finset (Fin h)
  /-- The nodes have at most `a ^ (3 H)` inputs in all. -/
  small : nodes.card * a ≤ a ^ (3 * H)
  /-- The round of a node within the window. -/
  round : Fin h → ℕ
  /-- The distance of a node from the double path. -/
  dist : Fin h → ℕ
  /-- The port that leads towards the double path, for a node that is not on it. -/
  parent : Fin h → Port a
  round_mem : ∀ y ∈ nodes, 1 ≤ round y ∧ round y ≤ H
  on_path : ∀ p k, k ≤ path.length →
    path.column p k ∈ nodes ∧ dist (path.column p k) = 0 ∧ round (path.column p k) = (H + 1) / 2 + k
  of_dist_zero : ∀ y ∈ nodes, dist y = 0 → ∃ p k, k ≤ path.length ∧ y = path.column p k
  /-- The port `parent y` leads one step closer to the double path. -/
  toward : ∀ y ∈ nodes, 0 < dist y → ∀ y' q', W.mate (y, parent y) = (y', q') →
    y' ∈ nodes ∧ dist y' + 1 = dist y ∧ round y' = nextRound (round y) (parent y) ∧
      ¬path.Uses y' q' ∧ (0 < dist y' → q' ≠ parent y')
  /-- Every other port that is not on the double path leads one step further away, or out of the window. -/
  away : ∀ y ∈ nodes, dist y < 2 * H → ∀ q, ¬path.Uses y q → (0 < dist y → q ≠ parent y) →
    1 ≤ nextRound (round y) q → nextRound (round y) q ≤ H → ∀ y' q', W.mate (y, q) = (y', q') →
    y' ∈ nodes ∧ dist y' = dist y + 1 ∧ round y' = nextRound (round y) q ∧ parent y' = q'
  /-- The target is one of the wires that the gadget reads in its first round. -/
  reads_target : ∃ y ∈ nodes, round y = 1 ∧ W (y, path.first) = path.target H

/-- The wires that the nodes of a gadget read in the first round of its window. -/
def Gadget.bottom {W : Wiring a h} {route : Route a} {H : ℕ} (G : Gadget W route H) : Bottom a h where
  wires := ((G.nodes.filter fun y => G.round y = 1) ×ˢ Finset.univ).image W
  target := G.path.target H
  target_mem := by
    obtain ⟨y, mem, round, reads⟩ := G.reads_target
    exact Finset.mem_image.2 ⟨(y, G.path.first), by simp [mem, round], reads⟩

end RandomWiring
