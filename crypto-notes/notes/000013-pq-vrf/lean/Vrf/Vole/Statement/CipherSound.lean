import Vrf.Vole.Statement.Quantum
import Vrf.Vole.Aes.Statement.Count
/-! # Theorem B: the proof with AES trees is sound for ideal ciphers

One AES-256 serves the salts, the coins, the weights and the proof of work, and one hash serves the eight lanes. -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Select Fintype
variable (P : Params)

/-- A bound on the verifier's calls. -/
def nv : ℕ := ∑ i, 2 ^ (P.G.n i + 1) * (2 * blocks P i + 4) + 4 * card P.G.E + 4 * (128 + P.tl + P.dm + 4 + P.nq) + P.nh + 16
/-- The largest share of lucky challenges, where a first message fixes at most n points. -/
def err (n : ℝ) : ℝ := (1 + 1 / 2 ^ 19) *
  max (n ^ 3 / 6 / 2 ^ 512) (max (1 / 2 ^ 128) ((max 2 (P.dm + 1) : ℝ) / card P.G.Chal * (P.thr / 2 ^ 64)))
/-- What soundness asks of a parameter set. The statements give at most 2^(2^50) lists of quadratic constraints, and a
counter passes with chance 2^-32 or more. -/
structure Params.Sound : Prop extends P.Ok where
  (lift : Function.Injective P.G.lift) (graded : P.R.Graded (P.dm + 1)) (thr : 2 ^ 32 ≤ P.thr)
  (finite : (Set.range P.quad).Finite) (lists : Real.logb 2 (Set.range P.quad).ncard ≤ 2 ^ 50)

/-- **Theorem B**, for h classical calls beside any side world. A first message fixes at most n points, except for a share
ρ of the ciphers under each salt. -/
def SoundClassical : Prop := ∀ (P : Params) (ε n ρ : ℝ) (D : P.R.Doom ε), P.Sound → Aes.Holds P.G (2 ^ P.c) n ρ →
  ∀ (G : Type) (RG : G → Type) (E : Env G RG) p (h : ℕ), Law.Calls Sum.isLeft p h → let N : ℝ := h + nv P + 13
  (ops P).cheats (ideal P) D E p ≤ N * (err P n + ρ) + 18 * N ^ 2 / 2 ^ 256 + 1 / 2 ^ 1000
/-- **Theorem B for quantum queries**, to the hashes and to both ciphers in both directions. -/
def SoundQuantum : Prop := ∀ (P : Params) (ε n ρ : ℝ) (D : P.R.Doom ε), P.Sound → Aes.Holds P.G (2 ^ P.c) n ρ →
  (ops P).QSound (ideal P) D fun q d h => let W := Core.work q d (h + nv P + 1)
    W * ρ + sharedBound W (err P n) (2 ^ 256) 12 + 1 / 2 ^ 1000
/-- Both bounds hold for the game of Vrf.Nizk. -/
def SoundSystem : Prop := ∀ (P : Params) (ε n ρ : ℝ) (D : P.R.Doom ε) (St W K : Type) (U : Outer P.R St W K) F once t
  (G : Type) (RG : G → Type) (E : Env G RG) B, P.Sound → Aes.Holds P.G (2 ^ P.c) n ρ → U.Dooms D →
  let x := ((ops P).system F U once t).sound (Core.beside E (ideal P)) B
  (∀ h : ℕ, Law.Calls Sum.isRight B h → let N : ℝ := h + nv P + 13
    x ≤ N * (err P n + ρ) + 18 * N ^ 2 / 2 ^ 256 + 1 / 2 ^ 1000) ∧
  ∀ a (q d h : ℕ), Quantum.Tabled E a → Qrom.Counted (Sum.elim a Qrom.all) Sum.isRight 1 q d h B →
    let W := Core.work q d (h + nv P + 1); x ≤ W * ρ + sharedBound W (err P n) (2 ^ 256) 12 + 1 / 2 ^ 1000
/-- The page's numbers: B ≤ 128.8, bad salts at 2^-140, and counters that pass with chance at most 2^(b - 128)/d. -/
def SoundAt : Prop := ∀ (P : Params) (ε B : ℝ) (D : P.R.Doom ε), P.Sound → B ≤ 128.8 →
  Aes.Holds P.G (2 ^ P.c) (2 ^ B) (2 ^ (-140 : ℝ)) → max 2 (P.dm + 1) * P.thr * 2 ^ 64 ≤ card P.G.Chal →
  (∀ (G : Type) (RG : G → Type) (E : Env G RG) p (h : ℕ), Law.Calls Sum.isLeft p h → let N : ℝ := h + nv P + 13
    (ops P).cheats (ideal P) D E p ≤ 1.03 * N / 2 ^ 128 + 19 * N ^ 2 / 2 ^ 256) ∧
  (ops P).QSound (ideal P) D fun q d h => let W := Core.work q d (h + nv P + 1)
    W / 2 ^ 139 + sharedBound W (1.00001 / 2 ^ 128) (2 ^ 256) 12
end Vrf.Vole.Cipher
