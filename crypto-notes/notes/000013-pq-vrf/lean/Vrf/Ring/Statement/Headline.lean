import Vrf.Ring.Statement.Instance
import Vrf.Ring.Statement.CountsHonest
/-! # Theorem 1 for the Ascon ring VRF, with the proof system's errors put in

What is left are the two assumptions on Ascon's mode, as advantages of named programs. -/
noncomputable section
namespace Vrf.Ring
open Common Classical Vrf.Ideal

/-- ε_ext and ε_zk at N calls of the proof system's hashes in all, of which the attacker makes `h`, and `n` proofs. -/
def extErr (N : ℝ) : ℝ := 3 * N / 2 ^ 128 + 7 * N ^ 2 / 2 ^ 256
def zkErr (h n N : ℝ) : ℝ := 5 * (h + n) / 2 ^ 128 + 4 * N ^ 2 / 2 ^ 256

/-- **Parts 1 and 2.** The owner makes `h` calls of the proof system's hashes and gives `n` proofs. -/
def AsconAnyKey : Prop := ∀ (S : Setup) (X M Y B : Type) [Fintype X] [Fintype Y] [Nonempty Y] (W₀ : Ideal.World), S.Small →
  ∀ (β : PMF B) (A : (S.scheme X M W₀).Owner Y B) (o) (a h q s n c : ℕ), A.Fits o a h q s n c →
  let R := S.scheme X M W₀; let ε := extErr (h + n * S.nv X M)
  R.surplus β A ≤ ε + coll R.F (R.collR β A) ∧ ∀ L : Labeller R.F,
    R.wrong β L A ≤ ε + com L (R.comR β A) ∧ ∀ Φ, R.reaches β Φ A ≤ trial β Φ (R.player L A) + ε + com L (R.comR β A)
/-- **Parts 3 and 4,** for `U` members, `h` calls of the proof system's hashes, `n ≤ 2^94` proofs and outputs of 256 bits. The
distinguishers evaluate at most four guesses for each call. -/
def AsconHonest : Prop := ∀ (S : Setup) (X M : Type) [Fintype X] (W₀ : Ideal.World), S.Small → ∀ (U : ℕ) (o) (a h v n : ℕ),
  n ≤ 2 ^ 94 → let R := S.scheme X M W₀; let nv := S.nv X M; let stuck := n * (S.whole X M).faker.stuck
  (∀ A : R.Attacker U Prop, A.Fits o a h v n → |R.real A - R.ideal A| ≤ zkErr h n (h + 2 * n * nv) + stuck
    + max (prf R.F (R.prfR A)) (prf R.F (R.prfR (R.flip A))) + U / 2 ^ 160) ∧
  ∀ (Y : Type) [Fintype Y] [Nonempty Y] (A : R.Forger U Y) (q : ℕ), Fintype.card Y = 2 ^ 256 → A.Fits o a h v n q →
    R.real (R.judged A) ≤ zkErr (h + nv) n (h + (2 * n + 1) * nv) + stuck + extErr (h + (n + 1) * nv) + coll R.F (R.forgeColl A)
      + prf R.F (R.forgePrf A) + (q + 2) ^ 2 / 2 ^ 257 + U / 2 ^ 160

end Vrf.Ring
