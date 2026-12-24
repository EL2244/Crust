import PlantedClique.Key.Sizes
import PlantedClique.Machines.Filter
import PlantedClique.Machines.Roots
import PlantedClique.Protocol.Run
import Shared.Cryptography.Approximate.Permutations

/-!
# A machine can do each step of a run

Every mean in Construction 9.3 is given by a formula with polynomially many terms, so a machine can compute it to any
precision and toss a sign with nearly that mean. We go through the definitions of a run from the bottom up. The tactic
`polytime` proves each claim by following the formula, and then uses it as a rule for the later ones.
-/

noncomputable section

namespace PlantedClique

open CliqueToHypergraph Complexity Cryptography Finset Matrix

variable {α : Type} {e : α → Tree} {I J J' M : α → Type} [∀ a, Coded (I a)] [∀ a, Fintype (I a)] [∀ a, Coded (J a)]
  [∀ a, Fintype (J a)] [∀ a, Coded (J' a)] [∀ a, Fintype (J' a)] [∀ a, Coded (M a)] {K t : α → ℕ}

/-! ## Signs and signals -/

@[ptime] theorem realTime_rowSum {y : ∀ a, I a × J a → Bool} {i : ∀ a, I a} (hJ : Listed e J) (hy : PTime e y)
    (hi : PTime e i) : RealTime e fun a => rowSum (y a) (i a) := by
  unfold rowSum
  polytime

@[ptime] theorem papprox_spread {u : ∀ a, I a → ℝ} (hI : Listed e I) (hK : PTime e K)
    (hu : RealTime (ext e I) fun p => u p.1 p.2) : PApprox e fun a => spread (K a) (u a) := by
  unfold spread
  polytime

@[ptime] theorem papprox_message {ν : α → ℕ} {u : ∀ a, I a → ℝ} (hI : Listed e I) (hK : PTime e K) (hν : PTime e ν)
    (hu : RealTime (ext e I) fun p => u p.1 p.2) : PApprox e fun a => message (K a) (ν a) (u a) := by
  simp only [message, noisyCopy, Law.map_bind]
  polytime

/-- The coins of a signal. -/
abbrev Pattern.Coins {v : ℕ} (H : Pattern v) (m : ℕ) : Type := Scrambler (Fin (v + 1)) H.edges Bool m

instance {v m : ℕ} {H : Pattern v} : Coded (H.Coins m) := inferInstance

/-- A party keeps the coins of its signal, and computes each entry from them when it is needed. -/
@[ptime] theorem realTime_signalOf {v m s : α → ℕ} {H : ∀ a, Pattern (v a)} {ω : ∀ a, (H a).Coins (m a)}
    {i : ∀ a, (H a).edges} {c : ∀ a, Fin (m a) × Fin (m a)} (hv : PTime e v) (hH : PTime e H) (hs : PTime e s)
    (hω : PTime e ω) (hi : PTime e i) (hc : PTime e c) :
    RealTime e fun a => (H a).signalOf (s a) (ω a) (i a) (c a) := by
  unfold Pattern.signalOf
  polytime

/-! ## Messages -/

namespace Params

variable {L : α → Params}

/-- Steps 1 to 3 all have one form. The speaker draws a fresh secret, and writes a message that depends on its noisy
copy. A machine keeps that copy as `K'` signs for each entry. -/
theorem papprox_fresh (write : ∀ a, ((L a).Dim (t a) → ℝ) → Law (M a)) (hL : PTime e L)
    (dim : PTime e fun a => (L a).n ^ t a)
    (h : PApprox (ext e fun a => (L a).Dim (t a) × Fin (L a).K' → Bool) fun p => write p.1 (rowSum p.2)) :
    PApprox e fun a => ((L a).fresh (t a)).bind fun (secret, copy) => (write a copy).map fun Z => (Z, secret) := by
  simp only [fresh, noisyCopy, Law.map_bind, Law.bind_bind]
  ptime

@[ptime] theorem papprox_first {c : ∀ a, (L a).Dim ((L a).R + 1) → ℝ} {φ : ∀ a, (L a).Cell → ℝ} (hL : PTime e L)
    (hc : RealTime (ext e fun a => (L a).Dim ((L a).R + 1)) fun p => c p.1 p.2)
    (hφ : RealTime (ext e fun a => (L a).Cell) fun p => φ p.1 p.2) : PApprox e fun a => (L a).first (c a) (φ a) := by
  have := ptime_dim hL (fun a => (L a).R + 1) (by simp)
  simp only [first, noise, Law.map_bind]
  polytime

/-- Alice's first message and her secret, if her signal is `φ`. -/
def aliceOpens (L : Params) (φ : L.Cell → ℝ) : Law (L.First × L.Secret (L.R + 1)) :=
  (L.fresh (L.R + 1)).bind fun (x, c) => (L.first c φ).map fun Y => (Y, x)

/-- A machine can do **Step 1.** -/
@[ptime] theorem papprox_aliceOpens {φ : ∀ a, (L a).Cell → ℝ} (hL : PTime e L)
    (hφ : RealTime (ext e fun a => (L a).Cell) fun p => φ p.1 p.2) : PApprox e fun a => (L a).aliceOpens (φ a) :=
  papprox_fresh (fun a c => (L a).first c (φ a)) hL (ptime_dim hL _ (by simp)) (by polytime)

@[ptime] theorem papprox_reply {θ : α → ℝ} {d : ∀ a, (L a).Dim (L a).R → ℝ} {ξ : ∀ a, (L a).Dim ((L a).R + 1) → ℝ}
    (hL : PTime e L) (hθ : RealTime e θ) (hd : RealTime (ext e fun a => (L a).Dim (L a).R) fun p => d p.1 p.2)
    (hξ : RealTime (ext e fun a => (L a).Dim ((L a).R + 1)) fun p => ξ p.1 p.2) :
    PApprox e fun a => (L a).reply (θ a) (d a) (ξ a) := by
  have := ptime_dim hL (fun a => (L a).R) (by simp)
  have := ptime_dim hL (fun a => (L a).R + 1) (by simp)
  unfold reply
  polytime

/-- Bob's reply to `Y` and his secret, if his signal is `ψ` and his signed strength is `θ`. -/
def bobReplies (L : Params) (ψ : L.Cell → ℝ) (θ : ℝ) (Y : L.First) : Law (L.Message L.R × L.Secret L.R) :=
  (L.fresh L.R).bind fun (y, d) => (L.reply θ d (mat (rowSum Y) *ᵥ ψ)).map fun X => (X, y)

/-- A machine can do **Step 2.** -/
@[ptime] theorem papprox_bobReplies {ψ : ∀ a, (L a).Cell → ℝ} {θ : α → ℝ} {Y : ∀ a, (L a).First} (hL : PTime e L)
    (hψ : RealTime (ext e fun a => (L a).Cell) fun p => ψ p.1 p.2) (hθ : RealTime e θ) (hY : PTime e Y) :
    PApprox e fun a => (L a).bobReplies (ψ a) (θ a) (Y a) :=
  papprox_fresh (fun a d => (L a).reply (θ a) d _) hL (ptime_dim hL _ (by simp)) (by polytime)

@[ptime] theorem papprox_tell [∀ a, DecidableEq (J a)] {A : ∀ a, Matrix (J a) (I a) ℝ} {x : ∀ a, I a → ℝ}
    {ω : ∀ a, J' a → ℝ} (hL : PTime e L) (hI : Listed e I) (hJ : Listed e J) (hJ' : Listed e J')
    (hA : RealTime (ext (ext e J) (I ·.1)) fun ⟨⟨a, u⟩, v⟩ => A a u v)
    (hA' : RealTime (ext (ext e J) (J ·.1)) fun ⟨⟨a, u⟩, v⟩ => complement (A a) u v)
    (hx : RealTime (ext e I) fun p => x p.1 p.2) (hω : RealTime (ext e J') fun p => ω p.1 p.2) :
    PApprox e fun a => (L a).tell (A a) (x a) (ω a) := by
  dsimp only at hA hA'
  simp only [tell, noise, Law.map_bind]
  polytime

@[ptime] theorem realTime_scaled {B : ∀ a, (L a).Message (t a)} {i : ∀ a, (L a).Dim (t a)}
    {j : ∀ a, (L a).Dim (t a + 1)} (hL : PTime e L) (ht : PTime e t) (hB : PTime e B) (hi : PTime e i)
    (hj : PTime e j) : RealTime e fun a => (L a).scaled (B a) (i a) (j a) := by
  unfold scaled
  polytime

/-- A machine can do one round of **Step 3.** -/
theorem papprox_speak {B : ∀ a, (L a).Message (t a + 1)} {x : ∀ a, (L a).Secret (t a + 2)} (hL : PTime e L)
    (ht : PTime e t) (early : ∀ a, t a < (L a).R) (hB : PTime e B) (hx : PTime e x) :
    PApprox e fun a => (L a).speak (t a) (B a) (x a) := by
  have := ptime_dim hL t fun a => by linarith [early a]
  have := ptime_dim hL (t · + 1) fun a => by linarith [early a]
  have := ptime_dim hL (t · + 2) fun a => by linarith [early a]
  refine papprox_fresh (fun a c => (L a).tell _ _ ((L a).direction c)) hL (by ptime) ?_
  polytime

end Params

end PlantedClique
