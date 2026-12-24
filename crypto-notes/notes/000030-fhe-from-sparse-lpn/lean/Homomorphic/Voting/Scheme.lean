import Homomorphic.Voting.Unreliable

/-!
# The scheme (Construction 8.3)

A bit is held in `R` copies under independent keys. Each copy of a gate's output is computed by its own copy of a circuit `W` of
unreliable gates, which takes a vote on each input and then applies the gate.

Two details differ from the paper. The circuit `W` receives the truth table of the gate as four more inputs. And instead of
arranging the evaluated circuit in layers, evaluation recomputes all its wires at every level: after `j` levels, the gates of
depth at most `j` are right.
-/

noncomputable section
namespace Homomorphic
open Complexity Cryptography

variable {K Copy Public Secret Tables ι X : Type} {R w s d : ℕ}

/-- The inputs of `W`: the `R` copies of each of two bits, and a truth table. -/
abbrev Ballot (R : ℕ) : Type := (Fin R ⊕ Fin R) ⊕ F2 × F2

def ballot (x y : Fin R → X) (g : F2 → F2 → X) : Ballot R → X := fun i => i.elim (fun r => r.elim x y) fun p => g p.1 p.2

/-- `W` applies the given function to the two majorities. -/
def IsVoter (W : Gates (Ballot R) Unit w) : Prop := ∀ x y g, W.run (ballot x y g) () = g (majority x) (majority y)

/-- In a netlist, a wire from a gate that is not before `g` counts as the constant 0. -/
def source (g : Fin s) (v : Wire ι s) : Wire ι s :=
  v.elim (fun _ => v) fun u => u.elim (fun _ => v) fun g' => if g' < g then v else .inr (.inl 0)

/-- Recompute every wire of `C` from the previous level. Inputs and constants pass through identity gates. -/
def layer (C : Gates ι Unit s) (apply : (F2 → F2 → F2) → X → X → X) (old : Wire ι s → X) (v : Wire ι s) : X :=
  let kept := apply (fun a _ => a) (old v) (old v)
  v.elim (fun _ => kept) fun u => u.elim (fun _ => kept) fun g =>
    apply (C.op g) (old (source g (C.left g))) (old (source g (C.right g)))

namespace Unreliable
variable (U : Unreliable K Copy Public Secret Tables) (W : Gates (Ballot R) Unit w)

/-- The plaintext of a ciphertext is the majority of the values of its copies. -/
def plaintext (keys : Fin R → K) (c : Fin R → Copy) : F2 := majority fun r => U.value (keys r) (c r)

/-- Apply `g` to two ciphertexts, with the tables of one level. -/
def applyGate (T : Fin R → Fin w → Tables) (g : F2 → F2 → F2) (c' c'' : Fin R → Copy) : Fin R → Copy :=
  fun r => U.evalCircuit W (T r) (ballot c' c'' fun a b => U.const (g a b))

/-- Evaluate `C` with the tables of `d` levels. -/
def evaluate (T : Fin d → Fin R → Fin w → Tables) (C : Gates ι Unit s) (c : ι → Fin R → Copy) : Fin R → Copy :=
  scan (X := fun _ => Wire ι s → Fin R → Copy) (fun j => layer C (U.applyGate W (T j))) (initial c fun b _ => U.const b) d le_rfl
    (C.out ())

variable [Zero K]

/-- The keys of a level are the output keys of its `R` copies of `W`. -/
def nextKeys (σ : Fin R → Fin w → Secret) (keys : Fin R → K) : Fin R → K :=
  fun r => U.circuitKey W (ballot keys keys fun _ _ => 0) (σ r)

/-- The tables of a level, given the keys of the level before it. -/
def levelTables (keys : Fin R → K) (σ : Fin R → Fin w → Secret) : Law (Fin R → Fin w → Tables) :=
  Law.pi fun r => U.circuitTables W (ballot keys keys fun _ _ => 0) (σ r)

/-- The keys of level `j`, given those of level 0 and the secrets of all gates. -/
def levelKeys (first : Fin R → K) (σ : Fin d → Fin R → Fin w → Secret) (j : ℕ) (le : j ≤ d) : Fin R → K :=
  scan (X := fun _ => Fin R → K) (fun j => U.nextKeys W (σ j)) first j le

/-- **The scheme** for the depth `d`. The secret key consists of the keys of the levels 0 and `d`, and a ciphertext carries one bit
that says to which of the two it belongs. -/
def leveled [Finite K] [Finite Secret] [Nonempty Secret] (d : ℕ) :
    Scheme ((Fin R → Public) × (Fin d → Fin R → Fin w → Tables)) ((Fin R → K) × (Fin R → K)) (F2 × (Fin R → Copy)) where
  gen :=
    ((unif K).iid (Fin R)).bind fun first =>
    ((((unif Secret).iid (Fin w)).iid (Fin R)).iid (Fin d)).bind fun σ =>
    (Law.pi fun r => U.publish (first r)).bind fun E =>
    (Law.pi fun j : Fin d => U.levelTables W (U.levelKeys W first σ j j.2.le) (σ j)).map fun T =>
      ((E, T), (first, U.levelKeys W first σ d le_rfl))
  enc pk x := (Law.pi fun r => U.encrypt (pk.1 r) x).map fun c => (0, c)
  eval pk _ C c := (1, U.evaluate W pk.2 C.2 fun i => (c i).2)
  dec sk c := some (U.plaintext (if c.1 = 0 then sk.1 else sk.2) c.2)

end Unreliable
end Homomorphic
