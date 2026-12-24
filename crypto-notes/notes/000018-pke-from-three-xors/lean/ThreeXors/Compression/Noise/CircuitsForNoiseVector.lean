import ThreeXors.Compression.Noise.NoisePolynomial

/-! # Circuits for the noise vector

Suppose that the entry at a point x of each given and hidden table costs s gates. Then the entry at x of a noise factor
costs O(s), and that of the first component of the noise vector costs O(s) for each frame and noise product. This is the
count of gates in the proof of Proposition 13.16. -/

open scoped Classical

noncomputable section

namespace Pke.BiasedNoise.Chart

open Pke.Keys

variable {X G α : Type} {A B : Chart X G} [Bits α] {T : α → Tables A B} {x : X → F2} {s : ℕ}
  (h : ∀ j, HasCirc (fun b => T b j x) s)
include h

section
variable {p : α → A.Lane → Table X} (hp : ∀ l, HasCirc (fun b => p b l x) s)
include hp

/-- A noise factor is made of seven tables. -/
theorem hasCirc_lane (l : A.Lane) : HasCirc (fun b => (T b).lane (p b) l x) (7 * s + 7) := by
  have := ((h (.inr (.inl l))).add (HasCirc.sum Finset.univ fun e _ =>
    (h (.inl (A.helper l e))).mul (h (.inr (.inr (.inl (l, e))))))).add ((h (.inl (A.frame l))).mul (hp l))
  refine (this.congr fun b => ?_).mono ?_
  · simp only [Tables.lane, Tables.offset, Finset.sum_apply, Pi.add_apply, Pi.mul_apply]
  · simp only [Finset.card_univ, Fintype.card_bool, len_F2]
    omega

/-- The cost of one entry of the sum of the noise products. -/
theorem hasCirc_pairs : HasCirc (fun b => pairs ((T b).lane (p b)) x) (Fintype.card A.Plane * (14 * s + 16)) := by
  refine ((HasCirc.sum Finset.univ fun π _ =>
    (hasCirc_lane h hp (π, false)).mul (hasCirc_lane h hp (π, true))).congr fun b => ?_).mono
    (Nat.mul_le_mul_left _ ?_)
  · simp only [pairs, Finset.sum_apply, Pi.mul_apply]
  · rw [len_F2]
    omega

end

/-- The cost of one entry of any component of the noise vector. -/
theorem hasCirc_N [Fintype G] {T' : α → Tables B A} (h' : ∀ j, HasCirc (fun b => T' b j x) s) (o) :
    HasCirc (fun b => N (T b) (T' b) o x) ((Fintype.card G + Fintype.card A.Plane + 1) * (14 * s + 16)) := by
  cases o with
  | none =>
    have := (HasCirc.sum Finset.univ fun g _ => (h (.inl g)).mul (h' (.inl g))).add
      (hasCirc_pairs h fun l => h' (.inr (.inr (.inr l))))
    refine (this.congr fun b => ?_).mono ?_
    · simp only [N, Finset.sum_apply, Pi.add_apply, Pi.mul_apply]
    · have := Nat.mul_le_mul_left (Fintype.card G) (show s + s + 1 + 1 ≤ 14 * s + 16 by omega)
      rw [Finset.card_univ, len_F2, add_mul, add_mul]
      omega
  | some l =>
    refine (hasCirc_lane h' (fun l => h (.inr (.inr (.inr l)))) l).mono ?_
    rw [add_mul]
    omega

end Pke.BiasedNoise.Chart
