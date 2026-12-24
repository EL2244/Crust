import NashFromLpn.Games.Payoffs
import NashFromLpn.Games.Sampling
import NashFromLpn.Games.Tube
import Shared.Complexity.PolyTime
import Shared.Complexity.PolyTime.Circuit.Netlist
import Shared.Cryptography.Efficient

/-!
# The three steps take polynomial time

The coefficients of a network are written in unary, so the game of a network that is computed in polynomial time needs only an
inverse-polynomial precision. Payoffs and probabilities are fractions in binary.
-/

noncomputable section
namespace NashFromLpn
open Complexity Cryptography

variable {α : Type} {e : α → Tree}

/-! ## The rule -/

namespace Tube

@[ptime] theorem ptime_vertex {n : α → ℕ} {r : ∀ a, Fin (n a) → ℕ} (hr : PTime e r) : PTime e fun a => vertex (r a) := by
  have := PTime.of_listed_fin hr.listed
  polytime

@[ptime] theorem ptime_corner {n : α → ℕ} {x : ∀ a, Str (n a)} (hx : PTime e x) : PTime e fun a => corner (x a) := by
  have := PTime.of_listed_fin hx.listed
  polytime

variable {I : α → Line} {p : ∀ a, Point (I a).n}

@[ptime] theorem ptime_targetA (hI : PTime e I) (hp : PTime e p) : PTime e fun a => targetA (I a) (p a) := by polytime

@[ptime] theorem ptime_targetB (hI : PTime e I) (hp : PTime e p) : PTime e fun a => targetB (I a) (p a) := by polytime

theorem listed_axes : Listed enc fun I : Line => Axis I.n := by polytime

theorem ptime_rule : PTime (ext enc fun I : Line => Point I.n) fun q => rule q.1 q.2 := by
  have : PTime enc fun I : Line => I := .self
  polytime

theorem ptime_firstEnd (I : α → Line) (K : α → ℕ) (points : ∀ a, Fin (K a) → Point (I a).n) (hpoints : PTime e points)
    (hI : PTime e I) : PTime e fun a => firstEnd (I a) (points a) := by
  have := PTime.of_listed_fin hpoints.listed
  polytime

end Tube

/-! ## The network -/

namespace Sampling
variable {ι : α → Type} [∀ a, Coded (ι a)] [∀ a, Finite (ι a)] {K s : α → ℕ}

@[ptime] theorem ptime_point {bits : ∀ a, Sensor (ι a) → F2} (hι : Listed e ι) (hbits : PTime e bits) :
    PTime e fun a => point (bits a) := by polytime

@[ptime] theorem ptime_gateForm {V : α → Type} [∀ a, Coded (V a)] {op : α → F2 → F2 → F2} {u v uv : ∀ a, V a} (hop : PTime e op)
    (hu : PTime e u) (hv : PTime e v) (huv : PTime e uv) : PTime e fun a => gateForm (op a) (u a) (v a) (uv a) := by polytime

omit [∀ a, Finite (ι a)] in
@[ptime] theorem ptime_source {g : ∀ a, Fin (s a)} {w : ∀ a, Wire (ι a) (s a)} (hg : PTime e g) (hw : PTime e w) :
    PTime e fun a => source (g a) (w a) := by polytime

/-- A circuit for the rule, which reads a point from the sensors. -/
theorem exists_circuit {rule : ∀ a, Grid.Rule (ι a)} (hι : Listed e ι)
    (hrule : PTime (ext e fun a => ι a → ℕ) fun p => rule p.1 p.2) :
    ∃ C : ∀ a, Netlist (Sensor (ι a)) (ι a), PTime e C ∧ ∀ a bits, (C a).2.run bits = rule a (point bits) := by
  obtain ⟨C, hC, computes⟩ := PTime.exists_netlist (e := e) (f := fun a bits => rule a (point bits)) (by ptime)
  exact ⟨C, hC, fun a => congrFun (computes a)⟩

theorem ptime_network {C : ∀ a, Gates (Sensor (ι a)) (ι a) (s a)} (hι : Listed e ι) (hK : PTime e K) (hs : PTime e s)
    (hC : PTime e C) : PTime e fun a => network (C a) (K a) := by
  refine .lam (by ptime) ?_
  polytime

theorem ptime_sample {x : ∀ a, Node (ι a) (K a) (s a) → ℚ}
    (hx : BTime (ext e fun a => Node (ι a) (K a) (s a)) fun p => x p.1 p.2) (hι : Listed e ι) (hK : PTime e K) :
    PTime e fun a k => sample (x a) k := by polytime

end Sampling

/-! ## The game -/

/-- The column player's probabilities can be read from a profile. -/
theorem Game.Profile.btime_y (G : α → Game) {S : α → Type} [∀ a, Coded (S a)] [∀ a, Finite (S a)]
    (φ : ∀ a, S a → Fin (G a).n) (hφ : PTime e φ) :
    BTime (ext (ext e fun a => (G a).Profile) fun p => S p.1) fun q => q.1.2.y (φ q.1.1 q.2) :=
  have table : PTime (ext e fun a => (G a).Profile) fun p j => Binary.mk (p.2.y j) := PTree.self.snd.snd
  have index : PTime (ext e fun a => (G a).Profile) fun p s => φ p.1 s := hφ.weaken
  PTime.app _ _ table.weaken index.unlam

namespace Network
variable {V : α → Type} [∀ a, Coded (V a)] [∀ a, Fintype (V a)] {net : ∀ a, Network (V a)} (hnet : PTime e net)
include hnet

@[ptime] theorem ptime_scale : PTime e fun a => (net a).scale := by
  have := hnet.listed
  polytime

@[ptime] theorem btime_matrix {r s : ∀ a, V a × Bool} (hr : PTime e r) (hs : PTime e s) :
    BTime e fun a => (net a).matrix (r a) (s a) := by
  have := hnet.listed
  polytime

theorem ptime_game [∀ a, Nonempty (V a)] {m : α → ℕ} {φ : ∀ a, V a × Bool ≃ Fin (m a)} (hφ : PTime e fun a j => (φ a).symm j) :
    PTime e fun a => (net a).game (φ a) := by
  have := PTime.of_listed_fin hφ.listed
  have := hφ.unlam
  polytime

theorem btime_state {y : ∀ a, V a × Bool → ℚ} (hy : BTime (ext e fun a => V a × Bool) fun p => y p.1 p.2) :
    BTime (ext e V) fun p => (net p.1).state (y p.1) p.2 := by
  have := hnet.listed
  polytime

end Network
end NashFromLpn
