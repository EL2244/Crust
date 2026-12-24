import Foundations.Notions.Statement
import Foundations.Bridge.Circuit
import Foundations.Math.Growth

/-! Proves that an algorithm is polynomial-size exactly when its two length parameters and its circuit size are
polynomially bounded, and that a polynomial bound is eventually at most a fixed power of the index. -/

noncomputable section

namespace Pke

open Crypto Filter
open Notions (Algorithm PolySize AtEveryPolynomial)

theorem polySize_of_polyBd {a b B : ℕ → ℕ} {f : Notions.Algorithm a b} (hB : PolyBd B)
    (h : ∀ t, a t ≤ B t ∧ b t ≤ B t ∧ HasCirc (f t) (B t)) : Notions.PolySize f := by
  obtain ⟨D, hD⟩ := hB.le_canon
  exact ⟨D, fun t => ⟨(h t).1.trans (hD t), (h t).2.1.trans (hD t), hasCircuit_iff.2 ((h t).2.2.mono (hD t))⟩⟩

theorem polySize_iff {a b : ℕ → ℕ} {f : Algorithm a b} :
    PolySize f ↔ PolyBd a ∧ PolyBd b ∧ ∃ B, PolyBd B ∧ ∀ t, HasCirc (f t) (B t) := by
  constructor
  · rintro ⟨c, h⟩
    exact ⟨(PolyBd.canon c).of_le fun t => (h t).1, (PolyBd.canon c).of_le fun t => (h t).2.1, _, .canon c,
      fun t => hasCircuit_iff.1 (h t).2.2⟩
  · rintro ⟨ha, hb, B, hB, h⟩
    exact polySize_of_polyBd ((ha.add hb).add hB) fun t => ⟨by omega, by omega, (h t).mono (by omega)⟩

/-- For all large indices, a polynomial bound is at most a fixed power of the index. -/
theorem exists_eventually_le_pow {B : ℕ → ℕ} (hB : PolyBd B) : ∃ D > 0, ∀ᶠ t in atTop, B t ≤ t ^ D :=
  let ⟨D, hD⟩ := hB.le_canon
  ⟨D + 1, D.succ_pos, (show ∀ᶠ t in atTop, t ^ D + D ≤ t ^ (D + 1) by growth).mono fun t => (hD t).trans⟩

end Pke
