import EKEX.Stories
import EKEX.Geometry.Frames
import EKEX.Run.Interpolation

/-! # The parties' uniform choices exist, and Alice's number is where she looks for it -/

namespace EKEX
open Run Parameters
open scoped Finset

/-- In every round below rate one half, a code of the listed size has a frame of the length that Bob needs. -/
theorem frames_exist {r : ℕ} (le : r ≤ eKEX.last) {C : Code 37 (eKEX.schedule.Coord r)}
    (size : SelfOrthogonal (eKEX.schedule.hullDim r) C) : ∃ b : Fin (eKEX.schedule.added r) → _, IsFrame C b := by
  have large := (eKEX_valid.schedule.2.1 r le).2.1
  refine Geometry.exists_frame size ?_ (by omega)
  simp only [Fintype.card_sum, Fintype.card_fin, Schedule.hullDim, Schedule.added, Schedule.length] at large ⊢
  omega

/-- The hull of the last code has the frame of two vectors that Bob needs for his cosets. -/
theorem last_frame_exists {C : Code 37 (eKEX.schedule.Coord eKEX.last)}
    (size : SelfOrthogonal (eKEX.schedule.hullDim eKEX.last) C) : ∃ b : Fin 2 → _, IsFrame C b :=
  Geometry.exists_frame size (by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; decide +kernel) (by decide +kernel)

/-- Headers, noise vectors and almost balanced strings exist. -/
theorem draws_exist :
    (∀ r ≤ eKEX.last, ∃ Z : Code 37 (Fin (eKEX.schedule.headerLength r)), SelfOrthogonal 24 Z) ∧
    (∃ e : Fin (eKEX.n eKEX.last) → F, (∀ i, lee (e i) ≤ 2) ∧ #{i | lee (e i) = 1} = eKEX.ℓ₁ ∧ #{i | lee (e i) = 2} = eKEX.ℓ₂) ∧
    ∃ a, eKEX.AlmostBalanced a :=
  ⟨fun r le => exists_code (eKEX_valid.schedule.2.1 r le).header_long, Threshold.exists_noise (by decide +kernel), eKEX_valid.exists_balanced⟩

/-- Polynomials of degree below `D` pass through any `D` prescribed bodies. At most 160 runs prescribe one, and `D` is 182. -/
theorem bodies_exist {D L : ℕ} (prescribed : Fin eKEX.V → Option (Fin L → F × F)) (few : #{i | (prescribed i).isSome} ≤ D) :
    ∀ body ∈ (interpolate D prescribed).support,
      (∀ k, OnPolynomial D fun i => body i k) ∧ ∀ i β, prescribed i = some β → body i = β := by
  choose f on agree using fun k => exists_onPolynomial (p := 37) (by decide) few fun j => (prescribed j).getD 0 k
  exact fun body => (mem_support_uniformOn ⟨fun j k => f k j, on, fun i β h => funext fun k => by
    simpa [h] using agree k i (by simp [h])⟩).1

/-- With equal coins, the coset that Alice tests holds her own number. -/
theorem tested_coset_holds (a : Bool) (A B : Fin (eKEX.last + 3) → Value) :
    let held := inCosets (a, B) (committed (a, A) (a, B) eKEX.last)
    (if a then held.2 else held.1) =
      if a then -(2⁻¹ : F) • (Secrets.ξ (a, A) (-1)).second else (Secrets.ξ (a, A) 0).first := by
  have final := eKEX.finalNumbers_eq a A B eKEX_valid.rounds
  have same := (congrFun final.1 a).trans final.2
  rw [← committed_eq (a, A) (a, B) le_rfl fun h => eKEX_valid.rounds.ne' h.1] at same
  cases a <;> exact same

/-- With different coins it need not. -/
theorem tested_coset_differs : ∃ A B : Fin (eKEX.last + 3) → Value,
    (inCosets (true, B) (committed (false, A) (true, B) eKEX.last)).1 ≠ (Secrets.ξ (false, A) 0).first :=
  ⟨0, 1, fun h => absurd (congrFun h 0) (by decide +kernel)⟩

/-- In each round at most 160 runs of a half-batch relay. -/
theorem few_relay (alice : Fin eKEX.V → Secrets eKEX.last) (balanced : eKEX.AlmostBalanced fun i => (alice i).1) (r : ℕ) :
    #{i | (alice i).aliceScript.relays r} ≤ 160 := by
  have total := Finset.card_filter_add_card_filter_not (s := Finset.univ) fun i => (alice i).1 = true
  have size : Fintype.card (Fin eKEX.V) = 304 := Fintype.card_fin _
  have bound : |2 * (#{i | (alice i).1} : ℤ) - (304 : ℕ)| ≤ 2 * (8 : ℕ) := balanced
  rw [Finset.card_univ, size] at total
  rw [abs_le] at bound
  rcases Nat.mod_two_eq_zero_or_one (eKEX.last - r) with h | h
  · have : #{i | (alice i).aliceScript.relays r} = #{i | (alice i).1 = true} :=
      congrArg _ (Finset.filter_congr fun i _ => by rw [relays_iff, h]; cases (alice i).1 <;> simp)
    omega
  · have : #{i | (alice i).aliceScript.relays r} = #{i | ¬(alice i).1 = true} :=
      congrArg _ (Finset.filter_congr fun i _ => by rw [relays_iff, h]; cases (alice i).1 <;> simp)
    omega

end EKEX
