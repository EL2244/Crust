import ThreeXors.PublicKeys.Encryption.SchemesAndEncapsulations
import Foundations.Circuit.Gates

/-! # Schemes with punctured keys

A *view* holds a public key, a punctured key and an encryption of each bit. Whoever has a view can play the challenger
of the chosen-ciphertext game. A scheme has punctured keys if its challenger can be played from a view that looks
*ideal*: the two ciphertexts are interchangeable, and neither can be guessed from the rest.

These are the definitions of `PostQuantum/PuncturedKeys`, for schemes on any types. -/

open scoped Classical

noncomputable section
namespace Pke.Cca

/-! ## Honest circuits -/

section Honest
variable {α β γ δ : Type} [Bits α] [Bits β] [Bits γ] [Bits δ] {f : α → β} {s t : ℕ}

/-- f is computed by a list of s ordinary gates. This is equivalent to `HasCirc f s`, but keeps its meaning when the
attackers are given extra gates. -/
def HasGates (f : α → β) (s : ℕ) : Prop := ∃ C : Gates (Idx α) (Idx β) s, ∀ x, C.run (bits x) = bits (f x)

theorem HasGates.hasCirc (h : HasGates f s) : HasCirc f s := hasCirc_iff_gates.2 h

theorem _root_.Pke.HasCirc.hasGates (h : HasCirc f s) : HasGates f s := hasCirc_iff_gates.1 h

theorem HasGates.mono (h : HasGates f s) (le : s ≤ t) : HasGates f t := (h.hasCirc.mono le).hasGates

/-- Rearranging the inputs and the outputs needs no gates. -/
theorem HasGates.rewire (h : HasGates f s) {input : γ → α} {output : β → δ} (hin : IsProj input)
    (hout : IsProj output) : HasGates (fun x => output (f (input x))) s :=
  (hout.comp_circ (h.hasCirc.comp_proj hin)).hasGates

end Honest

/-! ## Views -/

variable {Ω PK R C C' K K' P : Type}

/-- Keys, and an encryption of each bit. -/
abbrev View (K C : Type) : Type := K × (F2 → C)

/-- Exchanges the two ciphertexts. -/
def View.swap (v : View K C) : View K C := (v.1, fun m => v.2 (m + 1))

/-- Applies f to the keys and g to both ciphertexts. -/
def View.map (f : K → K') (g : C → C') (v : View K C) : View K' C' := (f v.1, fun m => g (v.2 m))

theorem isProj_viewMap [Bits K] [Bits K'] [Bits C] [Bits C'] {f : K → K'} {g : C → C'} (hf : IsProj f) (hg : IsProj g) :
    IsProj (View.map f g) :=
  (hf.comp IsProj.id.fst).prodMk (.pi fun m => hg.comp ((IsProj.apply m).comp IsProj.id.snd))

/-- The two ciphertexts are interchangeable, and the second is guessed from the rest with probability at most ε. -/
structure IsIdeal (μ : Law (View K C)) (ε : ℝ) : Prop where
  interchangeable : μ.map View.swap = μ
  unguessable : ∀ guess : K → C → C, (μ.pr fun v => guess v.1 (v.2 0) = v.2 1) ≤ ε

section Ideal
variable {μ : Law (View K C)} {ε ε' : ℝ}

theorem IsIdeal.mono (h : IsIdeal μ ε) (le : ε ≤ ε') : IsIdeal μ ε' :=
  ⟨h.interchangeable, fun guess => (h.unguessable guess).trans le⟩

/-- A view stays ideal under any map of its keys and an injective map of its ciphertexts. -/
theorem IsIdeal.map (h : IsIdeal μ ε) (f : K → K') {g : C → C'} {back : C' → C} (inverse : ∀ c, back (g c) = c) :
    IsIdeal (μ.map (View.map f g)) ε where
  interchangeable := congrArg (fun ν : Law (View K C) => ν.map (View.map f g)) h.interchangeable
  unguessable guess := (Law.pr_mono μ fun v (right : guess (f v.1) (g (v.2 0)) = g (v.2 1)) =>
    (congrArg back right).trans (inverse _)).trans (h.unguessable fun k c => back (guess (f k) (g c)))

/-- A mixture of ideal views is ideal. -/
theorem IsIdeal.bind {Ξ : Type} (ρ : Law Ξ) {ν : Ξ → Law (View K C)} (h : ∀ ξ, IsIdeal (ν ξ) ε) :
    IsIdeal (ρ.bind ν) ε where
  interchangeable := ρ.bind_congr fun ξ => (h ξ).interchangeable
  unguessable guess := ρ.ex_le_const fun ξ => (h ξ).unguessable guess

end Ideal

/-! ## Challengers -/

/-- All that the challenger needs for one run of the game: a public key, an encryption of each bit, and decryption. -/
abbrev Challenger (PK C : Type) : Type := PK × (F2 → C) × (C → F2 × F2)

/-- The true challenger, for given coins of key generation and encryption. Both bits are encrypted with the same
coins. -/
def System.challenger (E : System Ω PK R F2 C) (x : Ω × R) : Challenger PK C :=
  (E.key x.1, fun m => E.enc (E.key x.1) m x.2, E.dec x.1)

/-- The challenger that is played from a view, if `dec` decrypts with a punctured key. -/
def play [DecidableEq C] (dec : P × C → F2 × F2) (v : View (PK × P) C) : Challenger PK C :=
  (v.1.1, v.2, fun q => if q = v.2 0 then (1, 0) else if q = v.2 1 then (1, 1) else dec (v.1.2, q))

/-! ## Simulations -/

/-- Two ways to draw a view, and decryption with a punctured key. -/
structure Simulation (PK C : Type) : Type where
  /-- The number of coins for a view, and the length of a punctured key. -/
  (coins keyLen : ℕ)
  /-- The view with an honest session key, and the one with a uniform session key. -/
  (real ideal : V coins → View (PK × V keyLen) C)
  /-- Decryption with a punctured key. -/
  dec : V keyLen × C → F2 × F2

/-- The distribution of the challenger that is played from a real view. -/
def Simulation.challengers [DecidableEq C] (σ : Simulation PK C) : Law (Challenger PK C) :=
  law fun ω => play σ.dec (σ.real ω)

variable [Bits PK] [Bits C]

/-- w bounds the lengths of the coins and the punctured key, and the circuits for the two views and for decryption. -/
structure Simulation.HasSize (σ : Simulation PK C) (w : ℕ) : Prop where
  lengths : σ.coins + σ.keyLen < w
  real : HasGates σ.real w
  ideal : HasGates σ.ideal w
  dec : HasGates σ.dec w

/-- The real view looks ideal to circuits that are s times larger than the simulation. -/
def Simulation.Good (σ : Simulation PK C) (s : ℕ) (ε : ℝ) : Prop :=
  (∃ w, σ.HasSize w ∧ law σ.real ≈[s * w, ε] law σ.ideal) ∧ IsIdeal (law σ.ideal) ε

/-- The scheme has punctured keys. The simulation may depend on a public random string among the coins of the key.
Almost all strings give a good simulation, and the challengers that these play are close to the true one. -/
def System.Punctured [Finite Ω] [Nonempty Ω] [Finite R] [Nonempty R] [DecidableEq C] (E : System Ω PK R F2 C)
    (s : ℕ) (ε : ℝ) : Prop :=
  ∃ σ : Ω → Simulation PK C, ((unif Ω).pr fun ω => ¬(σ ω).Good s ε) ≤ ε ∧
    Close ε (law E.challenger) ((unif Ω).bind fun ω => (σ ω).challengers)

end Pke.Cca
