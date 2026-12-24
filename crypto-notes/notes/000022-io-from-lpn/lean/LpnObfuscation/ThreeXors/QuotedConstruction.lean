import LpnObfuscation.ThreeXors.Quoted
import ThreeXors.PostQuantum.PuncturedKeys

/-! # The general construction of Three XORs, against circuits with extra gates (Theorem 8.6)

The schemes have one more property than the paper lists. A quantum attacker keeps its state between decryption queries, so extra
gates cannot stand in for it in the chosen-ciphertext game. What carries over is the one indistinguishability behind that game,
`AgainstGates.Punctured`. Like `Quoted`, this file need not be trusted. -/
namespace LpnObfuscation.Quoted
open ThreeXors CircuitObfuscation Classical
open Generic (inv Setting U Runs Setup)

variable (G : ExtraGates.Gates)

/-- Obfuscations of two circuits with the same function are indistinguishable. -/
def Hides {l t : ℕ} (O : Obfuscator l t) (s : ℕ) (ε : ℚ) : Prop := ∀ c c' : Code l t, run c = run c' →
  Ind G (bits O.coins) (fun ρ => O.obf (append c ρ)) (bits O.coins) (fun ρ => O.obf (append c' ρ)) s ε

section
variable {ι : Type} (Ok : ι → Prop) (args : ι → List ℕ) (a₀ : ℕ) (n m : ι → ℕ) (H : ι → ℕ → Prop)

/-- Each admissible index `i` has a scheme for one bit, which runs in time `2 ^ O(n i)`. It is almost always correct, and it is
secure at each level `β` for which the hypothesis `H i β` holds. -/
def Encrypts : Prop := ∃ S : ι → Scheme,
  Runs Ok args n (fun i => (S i).key) ∧ Runs Ok args n (fun i => (S i).enc) ∧ Runs Ok args n (fun i => (S i).dec) ∧
  ∀ i, Ok i →
    (∀ b ∈ [(S i).coins, (S i).keyLen, (S i).encCoins, (S i).ctLen], b = 2 ^ (a₀ * n i)) ∧
    prob (bits (S i).coins) (fun ρ => ∃ μ r,
      (S i).dec (append ρ ((S i).ct μ ρ r)) ≠ append (fun _ => 1) μ) ≤ inv (2 ^ m i) ∧
    ∀ β, H i β → ExtraGates.CCA G (S i) (2 ^ β) ∧ AgainstGates.Punctured G (S i) (2 ^ β)

/-- The same for obfuscators with a common random string, for circuits with `l` inputs and `t` gates. -/
def Obfuscates : Prop := ∃ O : (q : ι × ℕ × ℕ) → Setup (2 ^ (a₀ * n q.1)) q.2.1 q.2.2,
  let Ok' := fun ((i, l, t) : ι × ℕ × ℕ) => Ok i ∧ l ≤ 2 ^ m i ∧ t ≤ 2 ^ m i
  let args' := fun ((i, l, t) : ι × ℕ × ℕ) => args i ++ [l, t]
  Runs Ok' args' (fun q => n q.1) (fun q => (O q).obf) ∧ Runs Ok' args' (fun q => n q.1) (fun q => (O q).eval) ∧
  ∀ q, Ok' q → prob (bits _) (fun w => ¬(((O q).fix w).Keeps ∧
    ∀ β, H q.1 β → Hides G ((O q).fix w) (2 ^ β) (((2 ^ q.2.1 : ℕ) : ℚ) * inv β))) ≤ inv (2 ^ m q.1)

end

/-- **Theorem 8.6.** An index is a setting `(W, j)` with a scale `m`, and the demands must be met at the scales `m` and `U m`.
For encryption, their level is at most `2 ^ m`. -/
def Construction (κ c₀ : ℕ) : Prop := ∃ a₀ a,
  Encrypts G (fun ((W, j, m) : ℕ × ℕ × ℕ) => Setting c₀ W j ∧ c₀ ≤ m)
    (fun (W, j, m) => [W, j, m]) a₀ (fun (_, j, m) => U κ j ^ 2 * m) (fun (_, _, m) => m)
    (fun (W, j, m) β => a * (β + U κ j ^ 2 * m) ≤ 2 ^ m ∧
      ∀ z ∈ [m, U κ j * m], Hypothesis G κ W j z (a * (β + U κ j ^ 2 * m))) ∧
  Obfuscates G (fun ((W, j, m) : ℕ × ℕ × ℕ) => Setting c₀ W j ∧ c₀ ≤ m)
    (fun (W, j, m) => [W, j, m]) a₀ (fun (_, j, m) => U κ j ^ 2 * m) (fun (_, _, m) => m)
    fun (W, j, m) β => ∀ z ∈ [m, U κ j * m], Hypothesis G κ W j z (a * (β + U κ j ^ 2 * m))

end LpnObfuscation.Quoted
