import EkexMemory.Definitions.Decoding
import EKEX.Basic
import Shared.Probability.Computing.Sums
import Shared.Probability.RandomLinear

/-!
# When decoding succeeds

The distance of the true vector from the samples is the weight of the noise. Whatever the noise is, the distance of a wrong
vector is the weight of uniform numbers, because the vectors μ are uniform. So we fix the noise and take a union bound over
the wrong vectors.
-/

noncomputable section
namespace EkexMemory
open EKEX

variable {p : ℕ} [Modulus p] {ν d : ℕ}

/-- The paper's event 𝒦ⱼ, for the pairs (μ, ⟨e, wⱼ⟩): the vector zero fits the noise better than any other. -/
def Decodable (noisy : Fin ν → (Fin d → ZMod p) × ZMod p) : Prop := ∀ y ≠ 0, leeDistance noisy 0 < leeDistance noisy y

theorem mem_vectors (y : Fin d → ZMod p) : y ∈ vectors p d :=
  List.mem_map.2 ⟨fun i => ⟨(y i).val, (y i).val_lt⟩, FinEnum.mem_toList _, funext fun i => ZMod.natCast_zmod_val (y i)⟩

theorem decode_le (equations : Fin ν → (Fin d → ZMod p) × ZMod p) (y : Fin d → ZMod p) :
    leeDistance equations (decode equations) ≤ leeDistance equations y := by
  rw [decode]
  cases found : (vectors p d).argmin (leeDistance equations) with
  | none => exact absurd (List.argmin_eq_none.1 found) (List.ne_nil_of_mem (mem_vectors y))
  | some best => exact List.le_of_mem_argmin (mem_vectors y) found

/-- On this event every vector `y` is recovered from its noisy equations. -/
theorem Decodable.decode_eq {μ : Fin ν → Fin d → ZMod p} {error : Fin ν → ZMod p} (h : Decodable fun i => (μ i, error i))
    (y : Fin d → ZMod p) : decode (fun i => (μ i, μ i ⬝ᵥ y + error i)) = y := by
  have shift (z) : leeDistance (fun i => (μ i, μ i ⬝ᵥ y + error i)) z = leeDistance (fun i => (μ i, error i)) (z - y) :=
    Finset.sum_congr rfl fun i _ => by rw [dotProduct_sub]; congr 2; ring
  by_contra wrong
  have best := decode_le (fun i => (μ i, μ i ⬝ᵥ y + error i)) y
  rw [shift, shift, sub_self] at best
  exact (h _ (sub_ne_zero.mpr wrong)).not_ge best

/-- Given the noise, a wrong vector is at the distance of uniform numbers. -/
theorem law_leeDistance (error : Fin ν → ZMod p) {y : Fin d → ZMod p} (wrong : y ≠ 0) :
    (law fun μ : Fin ν → Fin d → ZMod p => leeDistance (fun i => (μ i, error i)) y) = (law (lee (p := p))).sumIid ν := by
  have term (i) : ((unif (Fin d → ZMod p)).map fun μ => lee ((error i - μ ⬝ᵥ y) / 2)) = law (lee (p := p)) :=
    (law_comp (law_dotProduct_left wrong) fun x => lee ((error i - x) / 2)).trans
      (law_comp (e := fun x => (error i - x) / 2) (law_bijective (Finite.injective_iff_bijective.mp fun a b e =>
        sub_right_injective ((div_left_inj' two_ne_zero).mp e))) lee)
  have all := Law.pi_map (fun _ : Fin ν => unif (Fin d → ZMod p)) fun i μ => lee ((error i - μ ⬝ᵥ y) / 2)
  simp only [term] at all
  rw [Law.sumIid, Law.iid, all, law, unif_fun (Fin ν), Law.map_map]
  rfl

/-- The probability of a wrong decoding is at most δ₀, for independent noise of any law `χ`. -/
theorem pr_not_decodable_le (χ : Law (ZMod p)) :
    (((unif (Fin d → ZMod p)).prod χ).iid (Fin ν)).pr (¬Decodable ·) ≤
      ((χ.map fun x => lee (x / 2)).sumIid ν).ex fun u =>
        min 1 (((p : ℝ) ^ d - 1) * ((law (lee (p := p))).sumIid ν).pr (· ≤ u)) := by
  rw [← Law.iid_map_sum, Law.iid, Law.pi_prod, Law.pr_map, Law.pr_prod', Law.ex_map, ← unif_pi]
  refine Law.ex_mono _ fun error => le_min (Law.pr_le_one _ _) ?_
  have count : (p : ℝ) ^ d - 1 = (Finset.univ.erase (0 : Fin d → ZMod p)).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Nat.cast_sub Fintype.card_pos]
    simp
  rw [count]
  refine (Law.pr_mono _ fun μ h => ?_).trans (Law.pr_exists_mem_le_card_mul _ _
    (E := fun y (μ : Fin ν → Fin d → ZMod p) => leeDistance (fun i => (μ i, error i)) y ≤ ∑ i, lee (error i / 2))
    fun y hy => ?_)
  · simpa [Decodable, leeDistance] using h
  · rw [← law_leeDistance error (Finset.ne_of_mem_erase hy), pr_law]

end EkexMemory
