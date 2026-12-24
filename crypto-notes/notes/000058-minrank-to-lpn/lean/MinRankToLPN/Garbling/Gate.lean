import MinRankToLPN.Garbling.Bits
import MinRankToLPN.Garbling.Parts
import Shared.Probability.Part

/-!
# The gate with many inputs

This is equation (12.1) with `g + 1` factors. Uniform terms are added to the factors of a product. The new product is fresh sparse
noise, and it differs from the old one only by terms of lower degree.
-/

noncomputable section
namespace MinRankToLPN.Gate
open Complexity Cryptography PlainMinRank Finset

/-- Multiplied out, every term except the old product lacks one of its factors. -/
theorem degLE_difference {X R ι : Type} [Bits X] [CommRing R] [Algebra F2 R] [Fintype ι] {a : ι → X → R} {d : ι → ℕ} {low : ℕ}
    (degree : ∀ u, DegLE (a u) (d u)) (lower : ∀ u, ∑ v, d v ≤ low + d u) (φ : ι → R) :
    DegLE (fun x => ∏ u, (a u x + φ u) + ∏ u, a u x) low := by
  classical
  have terms := DegLE.sum (d := low) (univ.powerset.erase univ) (f := fun T x => (∏ u ∈ T, a u x) * ∏ u ∈ univ \ T, φ u)
    fun T hT => by
      obtain ⟨u, hu⟩ := not_forall.1 (mt eq_univ_iff_forall.2 (ne_of_mem_erase hT))
      have := (sum_insert hu).ge.trans ((sum_le_sum_of_subset (f := d) (subset_univ (insert u T))).trans (lower u))
      exact ((DegLE.prod T fun u _ => degree u).mul (DegLE.const (d := 0) _)).mono (by omega)
  refine terms.congr fun x => ?_
  rw [prod_add, ← sum_erase_add _ _ (mem_powerset_self univ), Finset.sdiff_self, prod_empty, mul_one, add_add_cancel_right]

variable {K : Type} [Field K] [Algebra F2 K] {D m g H : ℕ}

/-- The factors of one product: a vector, and `g` bits at each position. -/
abbrev Factors (K : Type) (D m g : ℕ) : Type := Word K D m × (Fin D → Str g)

/-- The same factors, as `g + 1` vectors. -/
def factor : Factors K D m g →+ Fin (g + 1) → Word K D m :=
  .mk' (fun c => Fin.cons c.1 fun u ω => c.2 ω u • (1 : Fin m → K)) fun c c' => funext fun u => by
    refine Fin.cases rfl (fun u => funext fun ω => ?_) u
    simp [add_smul]

theorem exists_factor_eq {α : Fin (g + 1) → Word K D m} (bits : ∀ u ≠ 0, ∀ ω, IsBit (α u ω)) : ∃ c, factor c = α := by
  choose b hb using fun ω (u : Fin g) => isBit_iff.1 (bits u.succ u.succ_ne_zero ω)
  exact ⟨(α 0, b), funext (Fin.cases rfl fun u => funext fun ω => (hb ω u).symm)⟩

/-- The noise of a layer: a sum of `H` products. -/
def noise (c : Fin H → Factors K D m g) : Word K D m := ∑ h, ∏ u, factor (c h) u

/-- **Equation (2.1).** A sum of few long products is almost always zero. -/
theorem pr_noise_ne_zero [Finite K] (ω : Fin D) :
    ((unif (Fin H → Factors K D m g)).pr fun c => noise c ω ≠ 0) ≤ H / 2 ^ g := by
  have one (h : Fin H) : ((unif (Fin H → Factors K D m g)).pr fun c => (c h).2 ω = 1) ≤ 1 / 2 ^ g := by
    have : (law fun c : Fin H → Factors K D m g => (c h).2 ω) = unif _ :=
      (law_comp (law_apply (K := fun _ => Factors K D m g) h) fun c => c.2 ω).trans
        ((law_snd fun b : Fin D → Str g => b ω).trans (law_apply ω))
    simp [pr_eq_of_unif this]
  refine ((Law.pr_mono _ fun c ne => ?_).trans (Law.pr_exists_le_card_mul_const _ one)).trans (by simp [div_eq_mul_inv])
  contrapose! ne
  rw [noise, Finset.sum_apply]
  refine sum_eq_zero fun h _ => ?_
  obtain ⟨u, hu⟩ := Function.ne_iff.1 (ne h)
  rw [Finset.prod_apply]
  exact prod_eq_zero (mem_univ u.succ) (show (c h).2 ω u • (1 : Fin m → K) = 0 by rw [F2.ne_one_iff.1 hu, zero_smul])

end MinRankToLPN.Gate
