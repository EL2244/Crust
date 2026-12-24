import TriangleKeys.Models.Counts
import Shared.Complexity.DataMovement.BigO
import Shared.Cryptography.Efficient

/-!
# Circuits without coins, up to logarithmic factors

The shared library's `UCirc e f s` says that a circuit of `s n` gates for `f n` is printed in polynomial time from the code
`e n`. For explicit circuits the code is `enc n`, which is `n` in unary. For other circuits it also carries advice, so that
one set of rules serves for both.
-/

namespace TriangleKeys.Models.Circuits
open Complexity Shared

variable {a b c : ℝ} {N : ℕ → ℕ}

/-- A dimension can be written out in unary. -/
theorem ptime_of_param (h : Param N a) : PTime enc N :=
  (h.time.pull Binary.mk (PTime.self (α := ℕ)).btime).ptime (Cryptography.pbound_of_polyBounded h.polyBounded)

variable {e e' : ℕ → Complexity.Tree} {U W Z : ℕ → Type} [∀ n, Bits (U n)] [∀ n, Coded (Idx (U n))] [∀ n, Bits (W n)]
  [∀ n, Coded (Idx (W n))] [∀ n, Bits (Z n)] [∀ n, Coded (Idx (Z n))]

/-- Circuits of `Õ(n ^ a)` gates for `f n` are printed from the code `e n`. -/
def HasCircuits (e : ℕ → Complexity.Tree) (a : ℝ) (f : ∀ n, U n → W n) : Prop := ∃ s, Grows a s ∧ UCirc e f s

namespace HasCircuits
variable {f : ∀ n, U n → W n}

theorem wiring (nonneg : 0 ≤ a) (h : UProj e f) : HasCircuits e a f := ⟨_, .const 0 nonneg, h.uCirc⟩

theorem mono (h : HasCircuits e a f) (le : a ≤ b) : HasCircuits e b f := h.imp fun _ => And.imp_left (·.mono le)

theorem congr {g : ∀ n, U n → W n} (h : HasCircuits e a f) (eq : ∀ n x, g n x = f n x) : HasCircuits e a g :=
  h.imp fun _ => And.imp_right (·.congr eq)

theorem more_advice (h : HasCircuits e a f) (more : PTree e' e) : HasCircuits e' a f :=
  h.imp fun _ => And.imp_right (·.pull (fun n => n) more)

theorem comp {g : ∀ n, W n → Z n} (hg : HasCircuits e a g) (hf : HasCircuits e a f) :
    HasCircuits e a fun n x => g n (f n x) :=
  let ⟨_, small, outer⟩ := hg
  let ⟨_, small', inner⟩ := hf
  ⟨_, small.add small', outer.comp inner⟩

theorem pair {g : ∀ n, U n → Z n} (hf : HasCircuits e a f) (hg : HasCircuits e a g) :
    HasCircuits e a fun n x => (f n x, g n x) :=
  let ⟨_, small, first⟩ := hf
  let ⟨_, small', second⟩ := hg
  ⟨_, small.add small', first.prodMk second⟩

/-- Rewiring the inputs is free. -/
theorem inputs (h : HasCircuits e a f) (g : ∀ n, Z n → U n) (wires : UProj e g) : HasCircuits e a fun n x => f n (g n x) :=
  h.imp fun _ => And.imp_right (·.comp_proj wires)

/-- So is rewiring the outputs. -/
theorem outputs (h : HasCircuits e a f) (g : ∀ n, W n → Z n) (wires : UProj e g) : HasCircuits e a fun n x => g n (f n x) :=
  h.imp fun _ => And.imp_right wires.comp_circ

/-- Copies side by side. -/
theorem each (h : HasCircuits e b f) (time : PTime e N) (count : Grows c N) :
    HasCircuits e (c + b) fun n (x : Fin (N n) → U n) i => f n (x i) := by
  obtain ⟨s, small, circuits⟩ := h
  have one := (circuits.pull (e' := ext e fun n => Fin (N n)) _ ptree_ext).comp_proj
    (f := fun (p : Σ n, Fin (N n)) (x : Fin (N p.1) → U p.1) => x p.2) (by ptime)
  exact ⟨_, count.mul small,
    (UCirc.pi_const (s := s) (f := fun n (x : Fin (N n) → U n) i => f n (x i)) (.fin time) one).mono (by simp)⟩

/-- Copies in a chain, each of which updates a state with one entry of an array. -/
theorem chain {step : ∀ n, W n × U n → W n} (h : HasCircuits e b step) (time : PTime e N) (count : Grows c N)
    (state : Listed e fun n => Idx (W n)) : HasCircuits e (c + b) fun n (p : W n × (Fin (N n) → U n)) =>
      (List.finRange (N n)).foldl (fun y i => step n (y, p.2 i)) p.1 := by
  obtain ⟨s, small, circuits⟩ := h
  have one := (circuits.pull (e' := ext e fun n => Fin (N n)) _ ptree_ext).comp_proj
    (f := fun (p : Σ n, Fin (N n)) (q : (W p.1 × (Fin (N p.1) → U p.1)) × W p.1) => (q.2, q.1.2 p.2)) (by ptime)
  exact ⟨_, count.mul small,
    (UCirc.foldl (s := s) (step := fun n i (q : (W n × (Fin (N n) → U n)) × W n) => step n (q.2, q.1.2 i))
      time.finRange state (UProj.id.fst.uCirc (s := fun _ => 0)) one).mono (by simp)⟩

end HasCircuits
end TriangleKeys.Models.Circuits
