import Vrf.Ring.Statement.Presets
import Vrf.Ring.Statement.Called
/-! # Theorem 1 at the parameters of the code, in numbers

The attacker makes h calls of the proof system's hashes, and each proof counts as 2^19 more. What is left are the advantages of
named programs: the assumptions on Ascon's mode. -/
noncomputable section
namespace Vrf.Ring
open Common Classical Vrf.Ideal Vrf.Vole

/-- c N / 2^128 + c' N² / 2^256, for N = h + 2^19 n. -/
def figure (c c' h n : ℕ) : ℝ := let N : ℝ := h + 2 ^ 19 * n; c * N / 2 ^ 128 + c' * N ^ 2 / 2 ^ 256
/-- All these terms are below 2^-11 for 2^100 calls and 2^94 proofs, and below 2^-41 for 2^80 calls and 2^64 proofs. -/
def FiguresSmall : Prop := ∀ c ≤ 8, ∀ c' ≤ 16, ∀ h n : ℕ,
  (h ≤ 2 ^ 101 → n ≤ 2 ^ 94 + 1 → figure c c' h n ≤ 1 / 2 ^ 11) ∧ (h ≤ 2 ^ 81 → n ≤ 2 ^ 64 + 1 → figure c c' h n ≤ 1 / 2 ^ 41)

/-! ## The 4,428 B proof -/
namespace Code
variable (X M : Type) [Fintype X] (W₀ : Ideal.World)
/-- **Parts 1 to 4** in the model, where the first hashes read the ring and the commitments. -/
def ModelFigures : Prop := let R := setup.scheme X M W₀
  (∀ (Y B : Type) [Fintype Y] [Nonempty Y] (β : PMF B) (A : R.Owner Y B) (o) (a h q s n c : ℕ), A.Fits o a h q s n c →
    let ε := figure 3 7 h n
    R.surplus β A ≤ ε + coll R.F (R.collR β A) ∧ ∀ L : Labeller R.F,
      R.wrong β L A ≤ ε + com L (R.comR β A) ∧ ∀ Φ, R.reaches β Φ A ≤ trial β Φ (R.player L A) + ε + com L (R.comR β A)) ∧
  ∀ (U : ℕ) (o) (a h v n : ℕ), n ≤ 2 ^ 94 →
    (∀ A : R.Attacker U Prop, A.Fits o a h v n → |R.real A - R.ideal A| ≤ figure 5 4 h n
      + max (prf R.F (R.prfR A)) (prf R.F (R.prfR (R.flip A))) + U / 2 ^ 160) ∧
    ∀ (Y : Type) [Fintype Y] [Nonempty Y] (A : R.Forger U Y) (q : ℕ), Fintype.card Y = 2 ^ 256 → A.Fits o a h v n q →
      R.real (R.judged A) ≤ figure 8 11 h (n + 1) + coll R.F (R.forgeColl A) + prf R.F (R.forgePrf A)
        + (q + 2) ^ 2 / 2 ^ 257 + U / 2 ^ 160
/-- **Completeness and parts 1 to 4 on the code's calls,** each of which counts twice. -/
def CalledFigures : Prop := ∀ u : setup.Outputs lanes X M, let C := setup.called lanes X M W₀ u; let R := setup.coded lanes X M W₀
  (C.Γ.Complete C.ν fun _ => 1 / 2 ^ 744) ∧
  (∀ (Y B : Type) [Fintype Y] [Nonempty Y] (β : PMF B) (A : C.Owner Y B) (o) (a h q s n c : ℕ), A.Fits o a h q s n c →
    let A' := R.recutOwner _ _ A; let ε := figure 3 8 (2 * h) n
    C.surplus β A ≤ ε + coll R.F (R.collR β A') ∧ ∀ L : Labeller R.F, C.wrong β L A ≤ ε + com L (R.comR β A') ∧
      ∀ Φ, Φ.Grows → C.reaches β Φ A ≤ trial β Φ (R.player L A') + ε + com L (R.comR β A')) ∧
  ∀ (U : ℕ) (o) (a h v n : ℕ), n ≤ 2 ^ 94 →
    (∀ A : C.Attacker U Prop, A.Fits o a h v n → let A' := R.recutAttacker _ _ A
      |C.real A - R.ideal A'| ≤ figure 5 6 (2 * h) n + max (prf R.F (R.prfR A')) (prf R.F (R.prfR (R.flip A'))) + U / 2 ^ 160) ∧
    ∀ (Y : Type) [Fintype Y] [Nonempty Y] (A : C.Forger U Y) (q : ℕ), Fintype.card Y = 2 ^ 256 → A.Fits o a h v n q →
      let A' := R.recutForger _ _ A
      C.real (C.judged A) ≤ figure 8 14 (2 * h) (n + 1) + coll R.F (R.forgeColl A') + prf R.F (R.forgePrf A')
        + (q + 2) ^ 2 / 2 ^ 257 + U / 2 ^ 160
/-- **The six shared games** with the code's hashes, for lists of 1,024 keys. -/
def SharedFigures : Prop := ∀ (Y : Type) [Fintype Y] [Nonempty Y] (L : (setup.coded lanes X M W₀).Listed) (o) (a h q n : ℕ),
  Fintype.card Y = 2 ^ 256 → L.ring = (table _ Block 1024).spelled →
  let R := setup.coded lanes X M W₀; let P := L.vrf Y; let E := R.hashes Y
  (∀ A, L.Owns A o a h q n → let B := L.toOwner A
    (∀ plain, P.wrong E (R.truth Y plain) A ≤ figure 3 8 h n + com (anyLabeller R.F) (R.comR (.pure ()) B)) ∧
    P.exceeds E A ≤ figure 3 8 h n + coll R.F (R.collR (.pure ()) B)) ∧
  ∀ U : ℕ, (∀ A, L.Plays A o a h q n → (∀ pk, Leaves (·.2.1.length = 1024) (A pk)) →
      (P.system U false).chance E P.gaps A ≤ 1 / 2 ^ 744) ∧
    (n ≤ 2 ^ 94 →
      let forge (B : R.Forger U Y) := figure 8 14 h (n + 1) + coll R.F (R.forgeColl B) + prf R.F (R.forgePrf B)
        + (q + n + 2) ^ 2 / 2 ^ 257 + U / 2 ^ 160
      (∀ d A, L.Plays A o a h q n → (P.system U false).chance E P.forges A ≤ forge (L.toForger d A)) ∧
      (∀ d A, L.Plays A o a h q n → (P.system U false).chance E P.frames A ≤
        forge (L.toFramer d A) + coll R.F (L.pairR A) + (q + n + 2) ^ 2 / 2 ^ 257 + U ^ 2 / 2 ^ 160) ∧
      ∀ A, L.Plays A o a h q n → let B := L.toValues A
        Core.Ring.Blind.delta E (L.blind Y U) (unif Y) A ≤ figure 5 6 h n + max (prf R.F (R.prfR B)) (prf R.F (R.prfR (R.flip B)))
          + U / 2 ^ 160 + (q + n) * U / 2 ^ 320 + n * U / 2 ^ 256)
end Code
def CodeFigures : Prop := ∀ (X M : Type) [Fintype X] (W₀ : Ideal.World),
  Code.ModelFigures X M W₀ ∧ Code.CalledFigures X M W₀ ∧ Code.SharedFigures X M W₀

end Vrf.Ring
