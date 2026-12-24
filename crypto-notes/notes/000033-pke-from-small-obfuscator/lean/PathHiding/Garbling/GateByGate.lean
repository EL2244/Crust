import PathHiding.Garbling.Circuits

/-!
# The large garbling, gate by gate (Section 11.1)

A large circuit has a short hidden input `h` and many coins. One key determines its coins and those of its garbling. Each
garbled gate is a small function of `h`, the key, the gate's name and the gate's *wiring word*, which is public. This
function is the paper's `U`. It is the same for all circuits.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace PathHiding.Garbling
open Complexity Cryptography

/-- The wiring of a gate and its public table, then which bits of `h` are added to the table, and whether a coin is. -/
abbrev WiringWord (ι : Type) (w : ℕ) : Type := Wiring (Str w) × (Row → F2) × (ι → F2) × F2

section
variable {ι κ : Type} [Finite ι] [Finite κ] {N w r : ℕ} (G : Generator N) (C : Netlist (ι ⊕ Fin r) κ)

/-- There are enough names of `w` bits for the inputs, coins, gates, outputs and constants. -/
def Fits (w : ℕ) : Prop := Nat.card ι + r + C.1 + Nat.card κ + 2 ≤ 2 ^ w

variable {C} in
theorem Fits.room (h : Fits C w) : Nat.card (Node C) ≤ 2 ^ w := by rwa [card_node, Nat.card_sum, Nat.card_fin]

/-- Garbled gate number `j`. For each name, the key gives a coin of the circuit and the secret of a gate. -/
def garbledGate {ι : Type} [Fintype ι] (h : ι → F2) (key : Str N) (j : Str w) (wi : WiringWord ι w) : GarbledGate N :=
  garbleGate (prf G (Pads N)) (fun g => (prf G (F2 × GateSecret N) key g).2) j wi.1 fun a =>
    wi.2.1 a + ∑ i, wi.2.2.1 i * h i + wi.2.2.2 * (prf G (F2 × GateSecret N) key (wi.1.1 0)).1

variable [Coded ι] [Coded κ]

open Classical in
def wiringWord (j : Str w) : WiringWord ι w :=
  (wiring C j, table C 0 (node C j), fun i => if node C j = .inl (.inl (.inl i)) then 1 else 0,
    if ∃ t, node C j = .inl (.inl (.inr t)) then 1 else 0)

/-- The coins of the circuit are the bits that belong to their names. -/
def coinsAt (c : Str w → F2) : Str r := fun t => c (nameOf w (.inl (.inl (.inr t)) : Node C))

end

/-- **Equation (11.2).** The gates, computed one at a time, make up a garbling of the circuit. -/
theorem garbledGate_eq {ι κ : Type} [Fintype ι] [Finite κ] [Coded ι] [Coded κ] {N w r : ℕ} (G : Generator N)
    (C : Netlist (ι ⊕ Fin r) κ) (h : ι → F2) (key : Str N) :
    (fun j : Str w => garbledGate G h key j (wiringWord C j)) =
      garbleCircuit G C (Sum.elim h (coinsAt C fun g : Str w => (prf G (F2 × GateSecret N) key g).1))
        fun g => (prf G (F2 × GateSecret N) key g).2 := by
  classical
  refine funext fun j => congrArg (garbleGate _ _ j (wiring C j)) (funext fun a => ?_)
  simp only [wiringWord, wiring]
  generalize node C j = v
  rcases v with ((i | t) | u) | k <;> simp [table, predecessor, coinsAt]

/-- **Equation (11.3).** They evaluate to an output of the circuit. -/
theorem evaluate_garbledGate {ι κ : Type} [Fintype ι] [Finite κ] [Coded ι] [Coded κ] {N w r : ℕ} {G : Generator N}
    {C : Netlist (ι ⊕ Fin r) κ} (fits : Fits C w) (h : ι → F2) (key : Str N) :
    ∃ ρ, (evaluate G C fun j : Str w => garbledGate G h key j (wiringWord C j)) = C.run (Sum.elim h ρ) := by
  rw [garbledGate_eq]
  exact ⟨_, evaluate_garbleCircuit G fits.room _ _⟩

@[small_rule] theorem _root_.PathHiding.Small.sumElim {X ι κ : Type} [Bits X] [Finite ι] [Finite κ] {B k : ℕ}
    {f : X → ι → F2} {g : X → κ → F2} (h : Small B k fun x => (f x, g x)) : Small B k fun x => Sum.elim (f x) (g x) :=
  h.proj (IsProj.sumElim IsProj.id.fst IsProj.id.snd)

/-- **Equation (11.7).** They can be simulated from an output of the circuit with fresh coins. -/
theorem garbledGate_alike {j : ℕ} : ∃ e, ∀ {A : Budget} {ι κ : Type} [Fintype ι] [Finite κ] [Coded ι] [Coded κ] {N w r : ℕ}
    {G : Generator N} {C : Netlist (ι ⊕ Fin r) κ}, SecureGenerator A G → Fits C w → AtMost A.size j (2 ^ w) → ∀ h,
      (law fun key (j : Str w) => garbledGate G h key j (wiringWord C j)) ∼[A, e]
        (law fun ρ => C.run (Sum.elim h ρ)).bind fun y => law (simulate G C y) := by
  apply Exists.intro
  intro A ι κ _ _ _ _ N w r G C hG fits few h
  have short := few.of_le w.lt_two_pow_self.le
  have coins : AtMost A.size j r := few.of_le (by unfold Fits at fits; omega)
  have fresh : law (coinsAt (w := w) C) = unif _ := law_coordinates fun t t' eq => by
    simpa [node_nameOf fits.room] using congrArg (node C) eq
  have split : (law fun (R : Str w → F2 × GateSecret N) => (fun g => (R g).1, fun g => (R g).2)) = unif _ :=
    law_bijective (Equiv.arrowProdEquivProdArrow ..).bijective
  -- With a random function in place of the pseudorandom one, this is a garbling with uniform coins.
  have uniform : (law fun R : Str w → F2 × GateSecret N =>
      garbleCircuit G C (Sum.elim h (coinsAt C fun g => (R g).1)) fun g => (R g).2) =
        (unif (Str r)).bind fun ρ => law (garbleCircuit G C (Sum.elim h ρ)) :=
    fresh ▸ (law_comp split fun p => garbleCircuit G C (Sum.elim h (coinsAt C p.1)) p.2).trans (law_prod _)
  exact (((prf_alike.choose_spec hG (F2 × GateSecret N) (by small) few).map
      (fun R => garbleCircuit G C (Sum.elim h (coinsAt C fun g => (R g).1)) fun g => (R g).2) (by small)).congr
    (law_congr (garbledGate_eq G C h)) uniform.symm).trans
    (Alike.fix fun ρ => garbleCircuit_alike.choose_spec hG fits.room few (Sum.elim h ρ))

/-! ## Running time -/

variable {α : Type} {e : α → Tree} {ι κ : α → Type} [∀ a, Coded (ι a)] {N w r : α → ℕ} {j : ∀ a, Str (w a)}

@[ptime] theorem ptime_garbledGate [∀ a, Fintype (ι a)] {G : ∀ a, Generator (N a)} {h : ∀ a, ι a → F2}
    {key : ∀ a, Str (N a)} {wi : ∀ a, WiringWord (ι a) (w a)} (hG : PTime e G) (hh : PTime e h) (hkey : PTime e key)
    (hj : PTime e j) (hwi : PTime e wi) : PTime e fun a => garbledGate (G a) (h a) (key a) (j a) (wi a) := by
  have := hh.listed
  have := PTime.of_listed_fin hkey.listed
  have : PSpace e fun a => F2 × GateSecret (N a) := by ptime
  unfold garbledGate garbleGate garbleWith
  ptime

@[ptime] theorem ptime_wiringWord [∀ a, Finite (ι a)] [∀ a, Coded (κ a)] [∀ a, Finite (κ a)]
    {C : ∀ a, Netlist (ι a ⊕ Fin (r a)) (κ a)} (hC : PTime e C) (hι : Listed e ι) (hr : PTime e r)
    (names : Listed e fun a => Str (w a)) (hj : PTime e j) : PTime e fun a => wiringWord (C a) (j a) := by
  have := ptime_node hC (by ptime) names hj
  unfold wiringWord
  ptime

end PathHiding.Garbling
