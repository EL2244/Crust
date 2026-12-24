import BlockCiphers.SumsOfProducts.BilinearMasks.DeterminedFunctions

/-! `Splits` says that every function of some given bits and the common answers is a sum of functions, each
determined by the answers and one player's view. In the transitive form `SplitsAdd`, the common bits enter only
through one separate summand. -/

open scoped Classical

noncomputable section

namespace Pke.NormalForm

variable {Ω K : Type}

/-- Each function of `u` and the answers is a sum over `v` of functions of `Y v` and the answers. -/
def Splits (𝒦 u : Set (Ω → F2)) (Y : K → Set (Ω → F2)) : Prop :=
  (Det (𝒦 ∪ u)).toSubmodule ≤ ⨆ v, (Det (𝒦 ∪ Y v)).toSubmodule

variable {𝒦 u : Set (Ω → F2)} {Y : K → Set (Ω → F2)}

theorem Splits.exists_sum [Fintype K] (h : Splits 𝒦 u Y) {f : Ω → F2} (hf : f ∈ Det (𝒦 ∪ u)) :
    ∃ p : K → Ω → F2, (∀ v, p v ∈ Det (𝒦 ∪ Y v)) ∧ f = ∑ v, p v := by
  obtain ⟨p, hp, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ f).1 (h hf)
  exact ⟨p, hp, Finsupp.sum_fintype _ _ fun _ => rfl⟩

theorem Splits.of_le (hu : u.Finite) (h : (Det u).toSubmodule ≤ ⨆ v, (Det (𝒦 ∪ Y v)).toSubmodule) :
    Splits 𝒦 u Y := by
  rw [Splits, det_union hu]
  refine (mul_le_mul_right h _).trans ?_
  rw [Submodule.mul_iSup]
  exact iSup_mono fun v => Submodule.mul_le.2 fun f hf g hg =>
    (Det (𝒦 ∪ Y v)).mul_mem (det_mono Set.subset_union_left hf) hg

/-- Each function of `S` is the sum of a function of `Ψ` and functions of the sets `Y v`. -/
def SplitsAdd (Ψ S : Set (Ω → F2)) (Y : K → Set (Ω → F2)) : Prop :=
  (Det S).toSubmodule ≤ (Det Ψ).toSubmodule ⊔ ⨆ v, (Det (Y v)).toSubmodule

section SplitsAdd

variable {Ψ Ψ' S S' : Set (Ω → F2)} {Y Y' : K → Set (Ω → F2)}

theorem SplitsAdd.of_subset (h : S ⊆ Ψ) : SplitsAdd Ψ S Y := le_sup_of_le_left (det_mono h)

theorem SplitsAdd.of_subset_player {v : K} (h : S ⊆ Y v) : SplitsAdd Ψ S Y :=
  le_sup_of_le_right (le_iSup_of_le v (det_mono h))

theorem SplitsAdd.mono (h : SplitsAdd Ψ S Y) (hΨ : Ψ ⊆ Ψ') (hS : S' ⊆ S) (hY : ∀ v, Y v ⊆ Y' v) :
    SplitsAdd Ψ' S' Y' :=
  le_trans (det_mono hS) (le_trans h (sup_le_sup (det_mono hΨ) (iSup_mono fun v => det_mono (hY v))))

/-- Transitivity: split the common set `Ψ` and each of the players' sets `T l` once more, over `Ψ'` and `Y`. -/
theorem SplitsAdd.trans {L : Type} {T : L → Set (Ω → F2)} (h : SplitsAdd Ψ S T) (hΨ : SplitsAdd Ψ' Ψ Y)
    (hT : ∀ l, SplitsAdd Ψ' (T l) Y) : SplitsAdd Ψ' S Y :=
  le_trans h (sup_le hΨ (iSup_le hT))

end SplitsAdd

/-- The summand that is a function of the common set `Ψ` is assigned to one of the players. -/
theorem SplitsAdd.splits [Nonempty K] {Ψ S : Set (Ω → F2)} (h : SplitsAdd Ψ S Y) (hS : S.Finite) :
    Splits Ψ S Y :=
  .of_le hS (le_trans h (sup_le (le_iSup_of_le (Classical.arbitrary K) (det_mono Set.subset_union_left))
    (iSup_mono fun _ => det_mono Set.subset_union_right)))

end Pke.NormalForm
