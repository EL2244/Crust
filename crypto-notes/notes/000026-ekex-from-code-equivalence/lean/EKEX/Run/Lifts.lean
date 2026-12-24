import EKEX.Run.Hyperbolic
import EKEX.Run.RandomCodes

/-! # A uniform code is a random lift of a uniform code -/

noncomputable section
namespace EKEX.Run
open Matrix
variable {p : ℕ} [Modulus p] {R : Type} [Coordinates R] {g k : ℕ} {Z : Code p R} {t t' : Shear p R (Fin g)}

/-- The vectors `y` matter only modulo `Z`, so we let them vanish on its pivots. -/
def Reduced (Z : Code p R) (t : Shear p R (Fin g)) : Prop := Skew t ∧ ∀ i j, echelon Z j j ≠ 0 → t.1 i j = 0

theorem lift_injective (hZ : SelfOrthogonal k Z) (h : Reduced Z t) (h' : Reduced Z t') (e : lift Z t = lift Z t') : t = t' := by
  have mem := (rows_lift (Z := Z) (t := t)).sub_mem (t' := t') (e ▸ rows_lift)
  have first (i) : t.1 i = t'.1 i :=
    (representative_eq_iff.2 ⟨(vec_mem_lift.1 (mem i)).1, h.2 i⟩).symm.trans
      (representative_eq_iff.2 ⟨(sub_self (t'.1 i)).symm ▸ Z.zero_mem, h'.2 i⟩)
  refine Prod.ext (funext first) (funext fun i => sub_eq_zero.1 ?_)
  rw [rows_lift.along (selfOrthogonal_lift hZ h.1).1 (mem i), first]; simp

theorem exists_lift {Y : Code p ((Fin g × Bool) ⊕ R)} (hY : SelfOrthogonal (k + g) Y) (rows : Rows Y t) :
    ∃ Z t, SelfOrthogonal k Z ∧ Reduced Z t ∧ lift Z t = Y := by
  have so : reduce Y ≤ (reduce Y).dual := fun u ⟨a, hu⟩ v ⟨b, hv⟩ => by simpa [vec_dot_vec] using hY.1 hu _ hv
  have dim := (selfOrthogonal_lift ⟨so, rfl⟩ (rows.skew hY.1)).2
  rw [rows.lift_eq hY.1, hY.2, Fintype.card_fin] at dim
  have rep (i) := representative_eq_iff.1 (rfl : representative (reduce Y) (t.1 i) = _)
  choose a ha using fun i => mem_reduce.1 (rep i).1
  have rows' : Rows Y (of fun i => representative (reduce Y) (t.1 i), of fun i => a i + t.2 i) := fun i => by
    have := Y.add_mem (ha i) (rows i)
    rwa [vec_add, sub_add_cancel, zero_add] at this
  exact ⟨_, _, ⟨so, by omega⟩, ⟨rows'.skew hY.1, fun i => (rep i).2⟩, rows'.lift_eq hY.1⟩

/-- It does not matter how the two matrices are drawn, if all are equally likely. -/
theorem close_lift {Ω : Type} [Finite Ω] [Nonempty Ω] (d : Code p R → Ω → Shear p R (Fin g)) {c : ℝ}
    (large : 24 ≤ k) (le : 2 * k ≤ Fintype.card R) (long : 1000 ≤ 2 * g + Fintype.card R)
    (reduced : ∀ Z ω, Reduced Z (d Z ω)) (even : ∀ Z t, SelfOrthogonal k Z → Reduced Z t → (unif Ω).pr (d Z · = t) = c) :
    Close slip ((randomCode p R k).bind fun Z => law fun ω => lift Z (d Z ω)) (randomCode p _ (k + g)) := by
  classical
  have support {Z} := mem_support_uniformOn (a := Z) (exists_code (p := p) le)
  have card : Fintype.card ((Fin g × Bool) ⊕ R) = 2 * g + Fintype.card R := by simp [mul_comm]
  let General (Y : Code p ((Fin g × Bool) ⊕ R)) : Prop := ∃ t, Rows Y t
  set μ := (randomCode p R k).bind fun Z => law fun ω => lift Z (d Z ω)
  have lives : ∀ Y ∈ μ.support, SelfOrthogonal (k + g) Y ∧ General Y := fun Y hY => by
    obtain ⟨Z, hZ, hY⟩ := Law.mem_support_bind.1 hY
    obtain ⟨ω, rfl⟩ := mem_support_law.1 hY
    exact ⟨by simpa using selfOrthogonal_lift (support.1 hZ) (reduced Z ω).1, _, rows_lift⟩
  have mass (Y) (h : SelfOrthogonal (k + g) Y ∧ General Y) :
      ∃ Z, SelfOrthogonal k Z ∧ μ.mass Y = (randomCode p R k).mass Z * c := by
    obtain ⟨Z, t, hZ, ht, rfl⟩ := exists_lift h.1 h.2.choose_spec
    refine ⟨Z, hZ, ?_⟩
    rw [Law.mass_bind, Law.mass_def, Law.pr_eq, ← Law.ex_mul_const]
    refine Law.ex_congr _ fun Z' => ?_
    rw [Law.mass_def, pr_law]
    split_ifs with same
    · rw [one_mul, same, ← even Z t hZ ht]
      exact Law.pr_congr _ fun ω => ⟨lift_injective hZ (reduced Z ω) ht, congrArg _⟩
    · rw [zero_mul]
      exact Law.pr_eq_zero _ fun ω e => same (by simpa using congrArg reduce e)
  have uniform : μ = (randomCode p _ (k + g)).cond General := by
    obtain ⟨Y, hY⟩ := μ.support_nonempty
    refine (eq_uniformOn lives fun Y Y' h h' => ?_).trans (cond_uniformOn ⟨Y, lives Y hY⟩).symm
    obtain ⟨Z, hZ, e⟩ := mass Y h
    obtain ⟨Z', hZ', e'⟩ := mass Y' h'
    rw [e, e', randomCode, Geometry.mass_uniformOn hZ, Geometry.mass_uniformOn hZ']
  rw [uniform]
  let l : (Fin g → ZMod p) →ₗ[ZMod p] (Fin g × Bool) ⊕ R → ZMod p :=
    ⟨⟨fun a => vec 0 a 0, fun _ _ => by simp [vec_add]⟩, fun _ _ => by simp [vec_smul]⟩
  have small : LinearCode.dim (LinearMap.range l) ≤ g := by simpa using LinearMap.finrank_range_le l
  refine (close_cond _ General).symm.mono (le_trans ?_ (pr_meets_dual (h := k + g) (LinearMap.range l) (by omega) (by omega) (by omega)))
  refine Law.pr_mono _ fun Y => mt fun h => exists_rows fun a ha => funext fun i => ?_
  simpa [vec] using congrFun (h (vec 0 a 0) ⟨a, rfl⟩ ha) (.inl (i, false))

/-- Two matrices for a lift of `Z`, from two arbitrary ones. -/
def shearFor (Z : Code p R) (ω : (Fin g → R → ZMod p) × (Fin g → Fin g → ZMod p)) : Shear p R (Fin g) :=
  (of fun i => representative Z (ω.1 i),
    of fun i j => ω.2 i j - ω.2 j i - representative Z (ω.1 i) ⬝ᵥ representative Z (ω.1 j) / 2)

/-- **Isotropic reductions can be run backwards.** -/
theorem close_unreduce (large : 24 ≤ k) (le : 2 * k ≤ Fintype.card R) (long : 1000 ≤ 2 * g + Fintype.card R) :
    Close slip ((randomCode p R k).bind fun Z => law fun ω => lift Z (shearFor (g := g) Z ω)) (randomCode p _ (k + g)) := by
  have half := mul_inv_cancel₀ (two_ne_zero (α := ZMod p))
  refine close_lift shearFor (c := ((p ^ k : ℕ) / Nat.card (R → ZMod p) : ℝ) ^ g *
    (unif (Fin g → Fin g → ZMod p)).pr fun x => ∀ i j, x i j = x j i) large le long
    (fun Z ω => ⟨fun i j => ?_, fun i => (representative_eq_iff.1 rfl).2⟩) fun Z t hZ ht => ?_
  · show _ - _ - _ / 2 + (_ - _ - _ / 2) + representative Z (ω.1 i) ⬝ᵥ representative Z (ω.1 j) = 0
    rw [dotProduct_comm (representative Z (ω.1 j))]
    linear_combination -(representative Z (ω.1 i) ⬝ᵥ representative Z (ω.1 j)) * half
  have inside : ((unif (Fin g → R → ZMod p)).pr fun y => ∀ i, y i ∈ Z) = ((p ^ k : ℕ) / Nat.card (R → ZMod p) : ℝ) ^ g := by
    rw [pr_unif_forall (· ∈ Z), pr_unif', Fintype.card_fin, LinearCode.natCard_eq Z, hZ.2, ZMod.card]
  rw [← inside, ← Law.pr_prod_and, unif_prod_unif,
    ← pr_unif_comp (law_add_right ((fun i => t.1 i, fun i j => t.2 i j / 2) : (Fin g → R → ZMod p) × (Fin g → Fin g → ZMod p)))]
  refine Law.pr_congr _ fun ω => ?_
  have first (i) : representative Z (ω.1 i + t.1 i) = t.1 i ↔ ω.1 i ∈ Z := by
    rw [representative_eq_iff, sub_add_cancel_right, Submodule.neg_mem_iff, and_iff_left (ht.2 i)]
  rw [Prod.ext_iff, ← Matrix.ext_iff (N := t.2)]
  refine (and_congr_left' (funext_iff.trans (forall_congr' first))).trans (and_congr_right fun mem => forall₂_congr fun i j => ?_)
  show ω.2 i j + t.2 i j / 2 - (ω.2 j i + t.2 j i / 2) -
    representative Z (ω.1 i + t.1 i) ⬝ᵥ representative Z (ω.1 j + t.1 j) / 2 = _ ↔ _
  rw [(first i).2 (mem i), (first j).2 (mem j)]
  constructor <;> intro e
  · linear_combination e + ht.1 i j / 2 - t.2 i j * half
  · linear_combination e - ht.1 i j / 2 + t.2 i j * half

end EKEX.Run
