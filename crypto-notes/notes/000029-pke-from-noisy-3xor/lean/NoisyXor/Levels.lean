import NoisyXor.Notions
import Shared.LinearAlgebra.GrowthTactic

/-! # Polynomial and subexponential hardness at once

Every step of the proof is an arrow `Gives A B`. Such an arrow preserves both kinds of hardness (`Hardness.Allows.step`),
so the two cases are never separated again. -/

noncomputable section
namespace NoisyXor
open Complexity Cryptography Filter

theorem two_pow_le {a b : ℕ} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right two_pos h

theorem mul_le_two_pow {x y a b : ℕ} (hx : x ≤ 2 ^ a) (hy : y ≤ 2 ^ b) : x * y ≤ 2 ^ (a + b) :=
  pow_add 2 a b ▸ Nat.mul_le_mul hx hy

theorem add_le_two_pow {x y a b : ℕ} (hx : x ≤ 2 ^ a) (hy : y ≤ 2 ^ b) : x + y ≤ 2 ^ (a + b + 1) := by
  have := two_pow_le (a.le_add_right b)
  have := two_pow_le (b.le_add_left a)
  omega

theorem stretch_le (d u : ℕ) : stretch d u ≤ 2 ^ (2 * u) := two_pow_le (by have := u.div_le_self d; omega)

/-- A key may grow by a constant factor, at the price of half the stretch. -/
theorem stretch_add_le {d u κ : ℕ} (hd : 0 < d) (large : 2 * κ * (2 * d) ≤ u + κ) :
    stretch (2 * d) (u + κ) ≤ stretch d u := by
  have lo : 2 * κ ≤ (u + κ) / (2 * d) := (Nat.le_div_iff_mul_le (by omega)).2 large
  have : κ + (u + κ) / (2 * d) ≤ u / d := (Nat.le_div_iff_mul_le hd).2 (by nlinarith [Nat.div_mul_le_self (u + κ) (2 * d)])
  exact two_pow_le (by omega)

theorem len_positions (u : ℕ) : len (Fin (2 ^ u)) = u := (Nat.card_fin _).trans (Nat.clog_pow 2 u one_lt_two)

theorem linear_le_two_pow (c : ℕ) {r : ℕ} (hr : 0 < r) : ∀ᶠ z : ℕ in atTop, c * (z + 1) ≤ 2 ^ (z / r) := by growth

/-- For all large `u`, the claim `A u L` holds at every level `L` that the hardness allows. -/
def Hardness.Allows : Hardness → (ℕ → ℕ → Prop) → Prop
  | polynomial, A => ∀ i, ∀ᶠ u in atTop, ∀ L ≤ i * u, A u L
  | subexponential, A => ∃ r > 0, ∀ᶠ u in atTop, ∀ L ≤ 2 ^ (u / r), A u L

variable {hardness : Hardness} {A B : ℕ → ℕ → Prop}

/-- An arrow that keeps the length and costs `O(u)` levels, after multiplying the level by a constant. -/
theorem Gives.of_same_length (c : ℕ) (h : ∀ᶠ u in atTop, ∀ L, A u (c * (L + u)) → B u L) : Gives A B :=
  ⟨c + 1, c.succ_pos, h.mono fun u h L _ given =>
    h L (given u (u.div_le_self _) _ (Nat.mul_le_mul_right _ c.le_succ))⟩

theorem Gives.rescale {c : ℕ} (pos : 0 < c) : Gives A fun z => A (c * z) :=
  ⟨1, one_pos, .of_forall fun z L _ given => given _ ((z.div_le_self 1).trans (Nat.le_mul_of_pos_left z pos)) L (by omega)⟩

theorem Hardness.Holds.imp (h : hardness.Holds A) (implies : ∀ᶠ u in atTop, ∀ S, A u S → B u S) : hardness.Holds B := by
  cases hardness
  · exact fun i => (h i).mp (implies.mono fun _ h => h _)
  · obtain ⟨r, hr, h⟩ := h
    exact ⟨r, hr, h.mp (implies.mono fun _ h => h _)⟩

theorem Hardness.Holds.allows {Q : ℕ → ℕ → Prop} (h : hardness.Holds Q)
    (mono : ∀ u S S', 0 < S' → S' ≤ S → Q u S → Q u S') :
    hardness.Allows fun u L => Q u (2 ^ L) := by
  cases hardness
  · exact fun i => (h i).mono fun u h L le => mono u _ _ L.two_pow_pos (two_pow_le le) h
  · obtain ⟨r, hr, h⟩ := h
    exact ⟨r, hr, h.mono fun u h L le => mono u _ _ L.two_pow_pos (two_pow_le le) h⟩

namespace Hardness.Allows

theorem holds {Q : ℕ → ℕ → Prop} (h : hardness.Allows fun u L => Q u (2 ^ L)) : hardness.Holds Q := by
  cases hardness
  · exact fun i => (h i).mono fun u h => h _ le_rfl
  · obtain ⟨r, hr, h⟩ := h
    exact ⟨r, hr, h.mono fun u h => h _ le_rfl⟩

theorem eventually (h : hardness.Allows A) : ∀ᶠ u in atTop, A u 0 := by
  cases hardness
  · exact (h 0).mono fun u h => h 0 (Nat.zero_le _)
  · obtain ⟨r, -, h⟩ := h
    exact h.mono fun u h => h 0 (Nat.zero_le _)

theorem and (hA : hardness.Allows A) (hB : hardness.Allows B) : hardness.Allows fun u L => A u L ∧ B u L := by
  cases hardness
  · exact fun i => ((hA i).and (hB i)).mono fun u h L le => ⟨h.1 L le, h.2 L le⟩
  · obtain ⟨r, hr, hA⟩ := hA
    obtain ⟨r', hr', hB⟩ := hB
    exact ⟨r + r', by omega, (hA.and hB).mono fun u h L le =>
      ⟨h.1 L (le.trans (two_pow_le (Nat.div_le_div_left (by omega) hr))),
        h.2 L (le.trans (two_pow_le (Nat.div_le_div_left (by omega) hr')))⟩⟩

theorem step (h : hardness.Allows A) (arrow : Gives A B) : hardness.Allows B := by
  obtain ⟨F, hF, arrow⟩ := arrow
  cases hardness
  · intro i
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h (F * (i + 1) * (2 * F)))
    filter_upwards [arrow, linear_le_two_pow i hF, eventually_ge_atTop ((N + 1) * F)] with z arrow small large L hL
    refine arrow L (by nlinarith) fun v hv L' hL' => ?_
    have hv' : N + 1 ≤ v := ((Nat.le_div_iff_mul_le hF).2 large).trans hv
    have hz : z ≤ 2 * F * v := by nlinarith [Nat.lt_mul_div_succ z hF]
    refine hN v (by omega) L' (hL'.trans ?_)
    calc F * (L + z) ≤ F * (i + 1) * z := by nlinarith
      _ ≤ F * (i + 1) * (2 * F * v) := by gcongr
      _ = _ := by ring
  · obtain ⟨r, hr, h⟩ := h
    obtain ⟨N, hN⟩ := eventually_atTop.1 h
    have pos : 0 < F * r * 2 := by positivity
    refine ⟨F * r * 2, pos, ?_⟩
    filter_upwards [arrow, linear_le_two_pow F pos, eventually_ge_atTop (N * F)] with z arrow small large L hL
    rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at hL small
    refine arrow L (hL.trans (two_pow_le ((Nat.div_le_self _ _).trans (Nat.div_le_self _ _)))) fun v hv L' hL' =>
      hN v (((Nat.le_div_iff_mul_le hF).2 large).trans hv) L' (hL'.trans ?_)
    have shorter : z / F / r ≤ v / r := Nat.div_le_div_right hv
    generalize z / F / r = y at *
    calc F * (L + z) ≤ F * ((z + 1) * 2 ^ (y / 2)) := Nat.mul_le_mul_left F (by nlinarith [Nat.two_pow_pos (y / 2)])
      _ ≤ 2 ^ (y / 2 + y / 2) := (mul_assoc ..).ge.trans (mul_le_two_pow small le_rfl)
      _ ≤ _ := two_pow_le (by omega)

theorem imp (h : hardness.Allows A) (implies : ∀ u L, A u L → B u L) : hardness.Allows B :=
  h.step ⟨1, one_pos, .of_forall fun u L _ given => implies u L (given u (u.div_le_self 1) L (by omega))⟩

end Hardness.Allows

/-- An assumption about attackers of size `S`, used at the same length and at a polynomially larger size. -/
theorem Hardness.Holds.reduce {Q : ℕ → ℕ → Prop} (h : hardness.Holds Q) (mono : ∀ u S S', 0 < S' → S' ≤ S → Q u S → Q u S')
    (C c : ℕ) (reduction : ∀ᶠ u in atTop, ∀ L, Q u (2 ^ (C * (L + c * u + 1))) → B u L) : hardness.Allows B := by
  refine (h.allows mono).step (.of_same_length (C * (c + 1)) ?_)
  filter_upwards [reduction, eventually_ge_atTop 1] with u reduction pos L given
  refine reduction L (mono u _ _ (Nat.two_pow_pos _) (two_pow_le ?_) given)
  rw [mul_assoc]
  exact Nat.mul_le_mul_left C (by nlinarith [Nat.zero_le (c * L)])

end NoisyXor
