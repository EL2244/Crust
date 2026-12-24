import ApproximateObfuscation.Background.Attackers
import Shared.Cryptography.Ideal.Distinguishing

/-!
# Indistinguishable oracles

Our reductions use only two facts about a polynomial-time oracle algorithm: it makes few queries, and it runs in polynomial
time whenever its oracle does. We call anything with these two properties an *oracle test*. Unlike machines, such tests can be
composed with other algorithms without any programming.
-/

noncomputable section

namespace ApproximateObfuscation

open Complexity Cryptography Shared Function

variable {𝒜 : Attackers} {e : ℕ → Tree} {Q R X Y Z : ℕ → Type} [∀ n, Coded (Q n)] [∀ n, Coded (R n)] [∀ n, Coded (X n)]
  [∀ n, Coded (Y n)] [∀ n, Coded (Z n)]

/-- `D n O` is the output of a randomized test with the oracle `O`. -/
structure IsOracleTest (e : ℕ → Tree) (D : ∀ n, (Q n → R n) → Law F2) : Prop where
  /-- It notices no more than polynomially many queries can. -/
  few : ∃ q, PolyBounded q ∧ ∀ n ε μ ν, QueryIndist (q n) ε μ ν → |gap (D n) μ ν| ≤ ε
  /-- Given the key of an efficient oracle, it can be run in polynomial time. -/
  fast : ∀ (K : ℕ → Type) [∀ n, Coded (K n)] (F : ∀ n, K n → Q n → R n), (Efficient fun n => uncurry (F n)) →
    PSample (ext e K) fun p => D p.1 (F p.1 p.2)

/-- No attacker tells an oracle drawn from `μ` from one drawn from `ν`. -/
def Attackers.OracleIndist (𝒜 : Attackers) (μ ν : ∀ n, Law (Q n → R n)) : Prop :=
  ∀ e, 𝒜.Knows e → ∀ D : ∀ n, (Q n → R n) → Law F2, IsOracleTest e D → Negligible fun n => gap (D n) (μ n) (ν n)

/-- Given `z`, the new oracle `C n z O` is computed efficiently with the old oracle `O`. -/
structure IsConstruction (C : ∀ n, Z n → (Q n → R n) → X n → Y n) : Prop where
  few : ∃ c, PolyBounded c ∧ ∀ n z x, HasQueries (C n z · x) (c n)
  fast : ∀ (K : ℕ → Type) [∀ n, Coded (K n)] (F : ∀ n, K n → Q n → R n), (Efficient fun n => uncurry (F n)) →
    Efficient fun n => uncurry fun p : Z n × K n => C n p.1 (F n p.2)

/-- A test may choose a construction at random, and query that instead of its oracle. -/
theorem IsOracleTest.comp {D : ∀ n, (X n → Y n) → Law F2} (hD : IsOracleTest e D) (he : 𝒜.Knows e) {ζ : ∀ n, Law (Z n)}
    (hζ : Samplable ζ) {C : ∀ n, Z n → (Q n → R n) → X n → Y n} (hC : IsConstruction C) :
    IsOracleTest e fun n O => (ζ n).bind fun z => D n (C n z O) := by
  obtain ⟨q, hq, few⟩ := hD.few
  obtain ⟨c, hc, calls⟩ := hC.few
  refine ⟨⟨_, hq.mul hc, fun n ε μ ν h => ?_⟩, fun K _ F hF => ?_⟩
  · rw [gap_bind]
    exact Law.abs_ex_le_const _ fun z => few n ε _ _ (h.map (calls n z))
  · have hn := he.parameter
    have run := hD.fast (fun n => Z n × K n) (fun n p => C n p.1 (F n p.2)) (hC.fast K F hF)
    exact (hζ.call hn.weaken).bind (f := fun p z => D p.1 (C p.1 z (F p.1 p.2)))
      (run.pull (fun p : Σ p : Σ n, K n, Z p.1 => ⟨p.1.1, p.2, p.1.2⟩)
        (PTree.self.fst.fst.node (PTree.self.snd.node PTree.self.fst.snd)))

namespace Attackers.OracleIndist

variable {μ ν π μ' ν' : ∀ n, Law (Q n → R n)}

theorem congr (h : 𝒜.OracleIndist μ ν) (left : ∀ n, μ' n = μ n) (right : ∀ n, ν' n = ν n) : 𝒜.OracleIndist μ' ν' :=
  (funext left : μ' = μ) ▸ (funext right : ν' = ν) ▸ h

theorem symm (h : 𝒜.OracleIndist μ ν) : 𝒜.OracleIndist ν μ :=
  fun e he D hD => (h e he D hD).trans_abs_le fun _ => (abs_sub_comm _ _).le

theorem trans (h : 𝒜.OracleIndist μ ν) (h' : 𝒜.OracleIndist ν π) : 𝒜.OracleIndist μ π :=
  fun e he D hD => ((h e he D hD).add (h' e he D hD)).congr fun _ => sub_add_sub_cancel _ _ _

/-- Indistinguishable keys give indistinguishable oracles. -/
theorem of_indist {μ ν : ∀ n, Law (Z n)} (h : 𝒜.Indist μ ν) {F : ∀ n, Z n → Q n → R n}
    (hF : Efficient fun n => uncurry (F n)) : 𝒜.OracleIndist (fun n => (μ n).map (F n)) fun n => (ν n).map (F n) :=
  fun e he D hD => h e he (fun n z => D n (F n z)) (hD.fast Z F hF)

/-- An efficient construction, with coins, keeps oracles indistinguishable. -/
theorem bind (h : 𝒜.OracleIndist μ ν) {ζ : ∀ n, Law (Z n)} (hζ : Samplable ζ) {C : ∀ n, Z n → (Q n → R n) → X n → Y n}
    (hC : IsConstruction C) :
    𝒜.OracleIndist (fun n => (μ n).bind fun O => (ζ n).map (C n · O)) fun n => (ν n).bind fun O => (ζ n).map (C n · O) :=
  fun e he _ hD => h e he _ (hD.comp he hζ hC)

end Attackers.OracleIndist

end ApproximateObfuscation
