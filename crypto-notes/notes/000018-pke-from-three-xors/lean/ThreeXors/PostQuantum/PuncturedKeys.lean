import ThreeXors.Definitions.Quantum

/-! # The chosen-ciphertext game as one indistinguishability

The session key of our scheme looks uniform even next to a *punctured key*, which opens every other capsule. With a
given capsule there are just two valid ciphertexts, the encryptions of 0 and of 1 with the same coins. So whoever holds
the punctured key and these two ciphertexts can play the challenger without help. If the session key is uniform, then
the two ciphertexts are interchangeable and neither can be guessed from the other, so no attacker with few queries wins,
whatever its power.

This is the idea of Section 30.5. Here it is defined for schemes on strings. No final statement mentions it. -/
namespace ThreeXors.AgainstGates
variable (G : ExtraGates.Gates)

/-- Circuits of size S with the extra gates G tell X from Y with advantage at most 1/e. -/
def Fools {Ω Ω' κ : Type} (l : List Ω) (X : Ω → Bits κ) (l' : List Ω') (Y : Ω' → Bits κ) (S e : Nat) : Prop :=
  ∀ A : Bits κ → Bits Unit, ExtraGates.HasCircuit G A S →
    Close (prob l fun ω => A (X ω) () = 1) (prob l' fun ω => A (Y ω) () = 1) e

/-- All that the challenger needs for one run of the game: a public key, an encryption of each bit, and decryption. -/
abbrev Challenger (p c : Nat) : Type := Bits (Fin p) × (Fin 2 → Bits (Fin c)) × (Bits (Fin c) → Bits (Fin (1 + 1)))

/-- The true challenger, for the secret key ρ. Both bits are encrypted with the same coins r. -/
def challenger (E : Scheme) (ρ : Bits (Fin E.coins)) (r : Bits (Fin E.encCoins)) : Challenger E.keyLen E.ctLen :=
  (E.key ρ, fun m => E.ct (fun _ => m) ρ r, fun q => E.dec (append ρ q))

/-- A view consists of a public key, a punctured key of k bits, and two ciphertexts. -/
abbrev View (p k c : Nat) : Type := (Bits (Fin p) × Bits (Fin k)) × (Fin 2 → Bits (Fin c))

/-- A view as one string of bits. -/
def View.flat {p k c : Nat} (v : View p k c) : Bits ((Fin p ⊕ Fin k) ⊕ Fin 2 × Fin c) :=
  Sum.elim (Sum.elim v.1.1 v.1.2) fun i => v.2 i.1 i.2

/-- Two ways to draw a view, and decryption with a punctured key. -/
structure Simulation (p c : Nat) : Type where
  /-- The number of coins for a view, and the length of a punctured key. -/
  (coins keyLen : Nat)
  /-- The view with an honest session key, and the one with a uniform session key. -/
  (real ideal : Bits (Fin coins) → View p keyLen c)
  /-- Decryption with a punctured key. -/
  dec : Bits (Fin keyLen ⊕ Fin c) → Bits (Fin (1 + 1))

variable {p c : Nat} (σ : Simulation p c)

/-- The challenger that is played from a view. -/
noncomputable def Simulation.challenger (v : View p σ.keyLen c) : Challenger p c :=
  open Classical in
  (v.1.1, v.2, fun q =>
    if q = v.2 0 then append (fun _ => 1) fun _ => 0
    else if q = v.2 1 then append (fun _ => 1) fun _ => 1
    else σ.dec (Sum.elim v.1.2 q))

/-- The simulation has some size w, and circuits that are S times larger cannot tell the real view from the ideal one.
In the ideal view the two ciphertexts are interchangeable, and the second cannot be guessed from the rest. -/
def Simulation.Good (S : Nat) : Prop :=
  (∃ w, p + c + σ.coins + σ.keyLen < w ∧
    HasCircuit (fun ω => (σ.real ω).flat) w ∧ HasCircuit (fun ω => (σ.ideal ω).flat) w ∧ HasCircuit σ.dec w ∧
    Fools G (bits _) (fun ω => (σ.real ω).flat) (bits _) (fun ω => (σ.ideal ω).flat) (S * w) S) ∧
  (∀ E : View p σ.keyLen c → Prop,
    prob (bits _) (fun ω => E ((σ.ideal ω).1, fun m => (σ.ideal ω).2 (m + 1))) =
      prob (bits _) fun ω => E (σ.ideal ω)) ∧
  ∀ guess : _ → _ → Bits (Fin c),
    prob (bits _) (fun ω => guess (σ.ideal ω).1 ((σ.ideal ω).2 0) = (σ.ideal ω).2 1) ≤ 1 / (S : Rat)

/-- The scheme has punctured keys. The simulation may depend on the public random string among the coins of the key.
Almost all strings give a good simulation, and the challengers of their real views are within distance 1/S of the true
one. -/
def Punctured (E : Scheme) (S : Nat) : Prop := ∃ σ : Bits (Fin E.coins) → Simulation E.keyLen E.ctLen,
  prob (bits _) (fun ρ => ¬(σ ρ).Good G S) ≤ 1 / (S : Rat) ∧ ∀ P : Challenger E.keyLen E.ctLen → Prop,
    Close (prob (pairs (bits _) (bits _)) fun x => P (challenger E x.1 x.2))
      (Quantum.avg (bits _) fun ρ => prob (bits _) fun ω => P ((σ ρ).challenger ((σ ρ).real ω))) S

/-- All keys but a fraction 1/S decrypt every honest ciphertext correctly. -/
def Correct (E : Scheme) (S : Nat) : Prop :=
  prob (bits E.coins) (fun ρ => ∃ m r, E.dec (append ρ (E.ct m ρ r)) ≠ append (fun _ => 1) m) ≤ 1 / (S : Rat)

end ThreeXors.AgainstGates
