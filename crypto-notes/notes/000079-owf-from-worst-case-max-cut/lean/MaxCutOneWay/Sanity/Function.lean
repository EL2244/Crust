import MaxCutOneWay.Function.Strings

/-! # The function is a function on strings of bits, and its parts mean what the paper says -/

namespace MaxCutOneWay
open MerklePuzzles

variable (P : Parameters)

/-- A uniform input is a uniform string of bits, and any string of that length is an input. -/
theorem input_is_a_string : Function.Bijective (wires : (Fin P.copies → P.Seed) → BitString P.inputLength) :=
  AllBits.bijective

/-- The attacker sees the whole output. -/
theorem output_is_written_faithfully : Function.Injective (wires : (Fin P.copies → P.Puzzle) → _) :=
  P.faithful_output

/-! ## What Φ and `findMaxCut` mean -/

open Matrix in
/-- **Definition 8.1 is the reduction (3.1).** The value is `y` exactly when the masks can clear the first coordinates,
and `U(j)` differs from `(0, y)` by a combination of the masks. -/
theorem Φ_eq_some_iff {k b r h : ℕ} {F : Type} [Field F] (s : Description k b r h F) (j : Clique k b) (y : Fin h → F) :
    Φ s j = some y ↔ IsUnit (Matrix.of fun i c => weight (s.2 i) j (Fin.castAdd h c)) ∧
      ∃ θ : Fin r → F, weight s.1 j = Fin.append 0 y + ∑ i, θ i • weight (s.2 i) j := by
  classical
  unfold Φ
  dsimp only
  split_ifs with unit
  swap
  · simp [unit]
  simp only [unit, true_and, Option.some.injEq]
  set R' : Matrix (Fin r) (Fin r) F := Matrix.of fun i c => weight (s.2 i) j (Fin.castAdd h c) with hR'
  set R'' : Matrix (Fin r) (Fin h) F := Matrix.of fun i c => weight (s.2 i) j (Fin.natAdd r c) with hR''
  have det : IsUnit R'.det := (isUnit_iff_isUnit_det _).1 unit
  have split (θ : Fin r → F) : weight s.1 j = Fin.append 0 y + ∑ i, θ i • weight (s.2 i) j ↔
      (fun c => weight s.1 j (Fin.castAdd h c)) = θ ᵥ* R' ∧
        (fun c => weight s.1 j (Fin.natAdd r c)) = y + θ ᵥ* R'' := by
    simp only [funext_iff, Fin.forall_fin_add, Pi.add_apply, Fin.append_left, Fin.append_right, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_add, vecMul, dotProduct, hR', hR'', of_apply]
  simp only [split]
  constructor
  · rintro rfl
    exact ⟨_, by rw [vecMul_vecMul, nonsing_inv_mul _ det, vecMul_one], (sub_add_cancel ..).symm⟩
  · rintro ⟨θ, first, rest⟩
    rw [first, rest, vecMul_vecMul θ, mul_nonsing_inv _ det, vecMul_one, add_sub_cancel_right]

/-- A side for each vertex is correct exactly when the weight of this cut is the answer to `maxCut`. -/
theorem findMaxCut_correct_iff {c₀ N : ℕ} (w : Fin N → Fin N → Long c₀ N) (side : BitString N) :
    (findMaxCut c₀ N).correct w side ↔
      IsGreatest (Set.range (cutWeight c₀ N w)) (cutWeight c₀ N w fun u => if side u then 1 else 0) :=
  ⟨fun best => ⟨⟨_, rfl⟩, Set.forall_mem_range.2 best⟩, fun best x => best.2 ⟨x, rfl⟩⟩

end MaxCutOneWay
