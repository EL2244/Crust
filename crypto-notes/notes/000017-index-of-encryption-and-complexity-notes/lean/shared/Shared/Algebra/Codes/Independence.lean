import Shared.Algebra.Codes.BCH
import Shared.Probability.Uniform

/-! # Limited independence from codes

Any `t` symbols of a uniform codeword are independent and uniform exactly when the dual distance exceeds `t`.
Reed–Solomon codes and the duals of BCH codes give the two standard small sample spaces. -/

open Finset Matrix

variable {F ι κ A : Type*} {t : ℕ}

/-- An additive function of a uniform seed is `t`-wise independent exactly when it takes all values on any `t` positions. -/
theorem Law.kWiseUniform_addMonoidHom_iff {G : Type*} [AddGroup G] [Finite G] [AddGroup A] [Finite A] (f : G →+ ι → A) :
    (law f).KWiseUniform t ↔ ∀ T : Finset ι, #T ≤ t → ∀ y : ι → A, ∃ g, ∀ i ∈ T, f g i = y i := by
  classical
  refine forall₂_congr fun T _ => ?_
  rw [law_map]
  constructor
  · intro h y
    obtain ⟨g, hg⟩ := mem_support_law.1 (h ▸ mem_support_unif fun i : T => y i)
    exact ⟨g, fun i hi => congrFun hg ⟨i, hi⟩⟩
  · refine fun h => law_of_surjective (AddMonoidHom.mk' (fun g (i : T) => f g i) fun a b => by rw [map_add]; rfl) fun y => ?_
    obtain ⟨g, hg⟩ := h fun i => if hi : i ∈ T then y ⟨i, hi⟩ else 0
    exact ⟨g, funext fun i => (hg i i.2).trans (dite_eq_left i.2)⟩

namespace LinearCode

variable [Field F] [Finite F]

/-- A uniform codeword is `t`-wise independent exactly when the dual distance exceeds `t`. -/
theorem kWiseUniform_iff [Fintype ι] [DecidableEq F] (C : LinearCode F ι) :
    (law fun c : C => c.1).KWiseUniform t ↔ C.dual.DistanceAtLeast (t + 1) := by
  refine (Law.kWiseUniform_addMonoidHom_iff (AddMonoidHom.mk' (fun c : C => c.1) fun _ _ => rfl)).trans ?_
  rw [dual_distanceAtLeast_iff]
  exact forall₃_congr fun T _ y => ⟨fun ⟨c, h⟩ => ⟨c, c.2, h⟩, fun ⟨c, hc, h⟩ => ⟨⟨c, hc⟩, h⟩⟩

/-- If any `t` columns of `H` are linearly independent, then `x H` is `t`-wise independent for a uniform seed `x`. -/
theorem kWiseUniform_vecMul [Fintype ι] [Fintype κ] [DecidableEq F] {H : Matrix κ ι F}
    (h : ∀ e, H *ᵥ e = 0 → hammingNorm e ≤ t → e = 0) : (law fun x : κ → F => x ᵥ* H).KWiseUniform t := by
  refine (Law.kWiseUniform_addMonoidHom_iff (AddMonoidHom.mk' (fun x : κ → F => x ᵥ* H) fun a b => add_vecMul H a b)).2
    fun T hT y => ?_
  obtain ⟨c, hc, hy⟩ := (dual_distanceAtLeast_iff (ofGenerator H) t).1
    (by rw [dual_ofGenerator]; exact distanceAtLeast_succ_iff.2 h) T hT y
  obtain ⟨x, rfl⟩ := mem_ofGenerator.1 hc
  exact ⟨x, hy⟩

/-- The values at distinct points of a uniform polynomial of degree less than `t` are `t`-wise independent, also after
each is cut down by an additive map `π` onto `A`. -/
theorem kWiseUniform_map_polynomial [AddGroup A] [Finite A] (π : F →+ A) (hπ : Function.Surjective π) {α : ι → F}
    (hα : Function.Injective α) (t : ℕ) : (law fun (c : Fin t → F) i => π (∑ j, c j * α i ^ (j : ℕ))).KWiseUniform t := by
  refine (Law.kWiseUniform_addMonoidHom_iff (AddMonoidHom.mk' (fun (c : Fin t → F) i => π (∑ j, c j * α i ^ (j : ℕ)))
    fun a b => funext fun i => by simp only [Pi.add_apply, add_mul, sum_add_distrib, map_add])).2 fun T hT y => ?_
  choose z hz using fun i => hπ (y i)
  obtain ⟨c, hc, hcz⟩ := exists_mem_reedSolomon_agree hα hT z
  obtain ⟨x, rfl⟩ := mem_ofGenerator.1 hc
  exact ⟨x, fun i hi => (congrArg π (hcz i hi)).trans (hz i)⟩

/-- The values at distinct points of a uniform polynomial of degree less than `t` are `t`-wise independent. -/
theorem kWiseUniform_polynomial {α : ι → F} (hα : Function.Injective α) (t : ℕ) :
    (law fun (c : Fin t → F) i => ∑ j, c j * α i ^ (j : ℕ)).KWiseUniform t :=
  kWiseUniform_map_polynomial (AddMonoidHom.id F) Function.surjective_id hα t

variable (ι) in
/-- Fewer than `2 ^ m` bits that are `2 t`-wise independent can be had as linear functions of a seed of `t m` bits. -/
theorem exists_kWiseUniform_bits [Fintype ι] (t : ℕ) {m : ℕ} (hn : Fintype.card ι < 2 ^ m) :
    ∃ H : Matrix (Fin (t * m)) ι (ZMod 2), (law fun x : Fin (t * m) → ZMod 2 => x ᵥ* H).KWiseUniform (2 * t) :=
  let ⟨H, hH⟩ := exists_bch_binary ι t hn
  ⟨H, kWiseUniform_vecMul hH⟩

end LinearCode
