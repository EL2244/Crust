import Homomorphic.Definitions
import Homomorphic.Background.Majority
import Homomorphic.Background.Scan
import Shared.Cryptography.Approximate

/-!
# Unreliable gates, and circuits of them

Von Neumann's construction does not need to know about sparse LPN. It starts from an encryption that occasionally errs, and a
gate that takes two ciphertexts under any two keys and gives one under a new key, and that also occasionally errs.
-/

noncomputable section
namespace Homomorphic
open Complexity Cryptography Function

/-- Encryption with an unreliable gate. Its keys have the type `K`, and its ciphertexts are called copies. -/
structure Unreliable (K Copy Public Secret Tables : Type) where
  /-- The bit that a copy holds. -/
  value : K → Copy → F2
  /-- A copy of a known bit, which is right under every key. -/
  const : F2 → Copy
  /-- What a sender needs in order to encrypt under a key. -/
  publish : K → Law Public
  encrypt : Public → F2 → Law Copy
  /-- A gate has a uniform secret, which determines its output key. -/
  outKey : Secret → K
  /-- What is published for a gate with two given input keys. -/
  tables : K → K → Secret → Law Tables
  /-- Applies any function of two bits. -/
  gate : Tables → (F2 → F2 → F2) → Copy → Copy → Copy

/-- A wire of a circuit with `s` gates comes from an input, a constant or a gate. -/
abbrev Wire (ι : Type) (s : ℕ) : Type := ι ⊕ F2 ⊕ Fin s

variable {K Copy Public Secret Tables ι X : Type} [DecidableEq ι] {s : ℕ}

/-- What is on the wires before any gate has been applied. -/
def initial (input : ι → X) (const : F2 → X) (v : Wire ι s) : X := v.elim input fun u => u.elim const fun _ => const 0

/-- Go through the first `j` gates of `C` in order, and put an element of `X` on every wire. The elements may be bits,
keys or copies. -/
def walk (C : Gates ι Unit s) (op : Fin s → X → X → X) (input : ι → X) (const : F2 → X) (j : ℕ) (le : j ≤ s) : Wire ι s → X :=
  scan (X := fun _ => Wire ι s → X) (fun g w => update w (.inr (.inr g)) (op g (w (C.left g)) (w (C.right g))))
    (initial input const) j le

theorem walk_succ (C : Gates ι Unit s) (op : Fin s → X → X → X) (input : ι → X) (const : F2 → X) (g : Fin s) :
    walk C op input const (g + 1) g.2 = update (walk C op input const g g.2.le) (.inr (.inr g))
      (op g (walk C op input const g g.2.le (C.left g)) (walk C op input const g g.2.le (C.right g))) := rfl

/-- On bits, this evaluates the circuit. -/
theorem walk_bits (C : Gates ι Unit s) (x : ι → F2) : walk C C.op x id s le_rfl (C.out ()) = C.run x () := by
  suffices all : ∀ j le, walk C C.op x id j le = Sum.elim x (Sum.elim id fun g => if g.val < j then C.value x g else 0) by
    simp [all, Gates.run]
  intro j le
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [walk_succ C C.op x id ⟨j, le⟩, ih]
    funext v
    rcases v with i | b | g
    · simp
    · simp
    rcases eq_or_ne g ⟨j, le⟩ with rfl | ne
    · rw [update_self, Sum.elim_inr, Sum.elim_inr, ite_eq_left j.lt_succ_self, Gates.value]
      rfl
    · simp [ne, Nat.le_iff_lt_or_eq (m := j), Fin.val_ne_of_ne ne]

namespace Unreliable
variable (U : Unreliable K Copy Public Secret Tables)

/-- A fresh copy is wrong with probability at most `1/10`, and on fixed inputs a gate errs with probability at most `δ`. -/
structure Errs (δ : ℝ) : Prop where
  const : ∀ s b, U.value s (U.const b) = b
  encrypt : ∀ s x, ((U.publish s).bind (U.encrypt · x)).pr (U.value s · ≠ x) ≤ 1 / 10
  gate : ∀ s' s'' σ g c' c'',
    ((U.tables s' s'' σ).pr fun T => U.value (U.outKey σ) (U.gate T g c' c'') ≠ g (U.value s' c') (U.value s'' c'')) ≤ δ

/-- What is published under a uniform key, and a copy of `x`. -/
def view [Finite K] [Zero K] (x : F2) : Law (Public × Copy) :=
  ((unif K).bind U.publish).bind fun E => (U.encrypt E x).map fun c => (E, c)

/-- A fresh copy hides its bit, and the tables of a gate hide its input keys. -/
structure Hides [Finite K] [Zero K] [Finite Secret] [Nonempty Secret] [Bits Public] [Bits Copy] [Bits Tables] (S : ℕ) (ε : ℝ) :
    Prop where
  encrypt : ∀ x x', U.view x ≈[S, ε] U.view x'
  tables : ∃ ν, ∀ s' s'', (unif Secret).bind (U.tables s' s'') ≈[S, ε] ν

/-! ## A circuit in which every gate has its own secret and its own tables -/

/-- Evaluation, gate by gate. -/
def evalCircuit (C : Gates ι Unit s) (T : Fin s → Tables) (c : ι → Copy) : Copy :=
  walk C (fun g => U.gate (T g) (C.op g)) c U.const s le_rfl (C.out ())

variable [Zero K] (C : Gates ι Unit s) (keys : ι → K) (σ : Fin s → Secret)

/-- The keys on the wires after `j` gates. -/
def wireKeys (j : ℕ) (le : j ≤ s) : Wire ι s → K := walk C (fun g _ _ => U.outKey (σ g)) keys (fun _ => 0) j le

/-- The key of the output. -/
def circuitKey : K := U.wireKeys C keys σ s le_rfl (C.out ())

/-- The input keys of a gate are the keys on its two incoming wires. -/
def circuitTables : Law (Fin s → Tables) :=
  Law.pi fun g => U.tables (U.wireKeys C keys σ g g.2.le (C.left g)) (U.wireKeys C keys σ g g.2.le (C.right g)) (σ g)

variable {U}

/-- The inputs of a gate depend only on the tables of earlier gates, so the errors of the gates add up. -/
theorem Errs.circuit {δ : ℝ} (errs : U.Errs δ) (c : ι → Copy) :
    ((U.circuitTables C keys σ).pr fun T =>
      U.value (U.circuitKey C keys σ) (U.evalCircuit C T c) ≠ C.run (fun i => U.value (keys i) (c i)) ()) ≤ s * δ := by
  refine le_trans (Law.pr_mono _ fun T wrong => ?_) (pr_scan_le (X := fun _ => Wire ι s → Copy) _
      (fun g T w => update w (.inr (.inr g)) (U.gate T (C.op g) (w (C.left g)) (w (C.right g))))
      (initial c U.const)
      (fun j le w => ∀ v, U.value (U.wireKeys C keys σ j le v) (w v) = walk C C.op (fun i => U.value (keys i) (c i)) id j le v)
      ?_ (fun g w right => ?_) s le_rfl)
  · exact fun right => wrong ((right _).trans (walk_bits C _))
  · rintro (i | b | g)
    exacts [rfl, errs.const _ b, errs.const _ 0]
  · refine le_trans (Law.pr_mono _ fun T wrong => ?_) (errs.gate _ _ _ (C.op g) (w (C.left g)) (w (C.right g)))
    refine fun new => wrong fun v => ?_
    rw [wireKeys, walk_succ, walk_succ]
    rcases eq_or_ne v (.inr (.inr g)) with rfl | ne
    · simp only [update_self, new, right]
    · simp only [update_of_ne ne]
      exact right v

/-- The tables of a circuit hide the keys of its inputs. -/
theorem circuitTables_hide [Finite Secret] [Nonempty Secret] [Bits Tables] {ν : Law Tables} {S : ℕ} {ε : ℝ}
    (hides : ∀ s' s'', (unif Secret).bind (U.tables s' s'') ≈[S, ε] ν) :
    ((unif Secret).iid (Fin s)).bind (U.circuitTables C keys) ≈[S, s * ε] ν.iid (Fin s) :=
  indist_scan (X := fun _ => Wire ι s → K) (fun _ => unif Secret) (fun g σ w => update w (.inr (.inr g)) (U.outKey σ))
    (initial keys fun _ => 0) (fun g w => U.tables (w (C.left g)) (w (C.right g))) _
    fun _ _ => hides _ _

end Unreliable
end Homomorphic
