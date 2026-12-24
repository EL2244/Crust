import EquivalenceEncryption.Definitions.Reductions
import EquivalenceEncryption.Scheme.Fourier
import EquivalenceEncryption.Security.FindingTheEntries

/-! # Only the secret sum survives the noise

A Fourier coefficient of a noisy table is zero except at a small relation. For a rigid code, the small relations are the multiples
of the secret. Everything in this file follows from that. -/

noncomputable section
namespace EquivalenceEncryption
open Finset Matrix
variable {G : Symmetry} {p : OddPrime} {n B : ℕ} {I : Instance p n} {M X : Table p n}

/-- Overwriting keeps the coefficients whose weights vanish on `Z`, and makes all others zero. -/
theorem fourier_overwrite (μ : Law (Table p n)) (Z : Finset (Fin n × Fin n)) (X : Table p n) :
    fourier (μ.bind (overwrite Z)) X = if ∀ z ∈ Z, X z.1 z.2 = 0 then fourier μ X else 0 := by
  obtain ⟨Y, hY⟩ : ∃ Y : Table p n, ∀ i j, Y i j = if (i, j) ∈ Z then X i j else 0 := ⟨of _, fun _ _ => rfl⟩
  have split (U R : Table p n) :
      weightedSum X (of fun i j => if (i, j) ∈ Z then R i j else U i j) = weightedSum (X - Y) U + weightedSum Y R := by
    simp only [weightedSum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by by_cases h : (i, j) ∈ Z <;> simp [hY, h]
  have product : fourier (μ.bind (overwrite Z)) X = fourier μ (X - Y) * fourier (unif _) Y := by
    simp only [fourier, overwrite, Law.cex_bind, Law.cex_map, split, AddChar.map_add_eq_mul, Law.cex_const_mul, Law.cex_mul_const]
  have vanishes : (∀ z ∈ Z, X z.1 z.2 = 0) ↔ Y = 0 := by simp [← Matrix.ext_iff, hY]
  by_cases h : Y = 0
  · rw [product, ite_eq_left (vanishes.2 h), h, sub_zero, fourier_zero, mul_one]
  · rw [product, ite_eq_right (mt vanishes.1 h), fourier_unif, ite_eq_right h, mul_zero]

theorem unif_overwrite (Z : Finset (Fin n × Fin n)) : (unif (Table p n)).bind (overwrite Z) = unif (Table p n) :=
  ext_fourier fun X => by
    rw [fourier_overwrite, ite_eq_left_iff, fourier_unif]
    exact fun h => (ite_eq_right fun zero => h fun _ _ => by rw [zero]; rfl).symm

/-- The key `(I, M)` is one to which the security proof applies. -/
structure RigidKey (G : Symmetry) (B : ℕ) (I : Instance p n) (M : Table p n) : Prop where
  signs : G ≠ .monomial
  pos : 0 < B
  small : 2 * B < p.val
  selfDual : SelfDual I.1
  rigid : Rigid B I.1
  secret : Solves G I M

namespace RigidKey

/-- **The only weighted sums of a noisy table that have any bias are the multiples of the secret sum.** -/
theorem eq_smul_of_biased (key : RigidKey G B I M) (biased : fourier (noisyTable B I) X ≠ 0) : ∃ a : 𝔽 p, X = a • M := by
  rw [fourier_noisyTable key.pos key.small (key.secret.selfDual key.signs key.selfDual)] at biased
  split_ifs at biased with relation
  · refine key.rigid.eq_smul_of_small key.signs key.secret (fun i j => ?_) relation
    have factor := prod_ne_zero_iff.1 (prod_ne_zero_iff.1 biased i (mem_univ i)) j (mem_univ j)
    exact (small_of_noiseBias_ne_zero (Complex.ofReal_ne_zero.1 factor)).imp fun _ h => ⟨h.1.le, h.2⟩
  · exact absurd rfl biased

/-- Lemma 9.3. -/
theorem overwrite_noisyTable (key : RigidKey G B I M) (Z : Finset (Fin n × Fin n)) :
    (noisyTable B I).bind (overwrite Z) = if ∀ z ∈ Z, M z.1 z.2 = 0 then noisyTable B I else unif (Table p n) := by
  refine ext_fourier fun X => ?_
  obtain rfl | ne := eq_or_ne X 0
  · rw [fourier_zero, fourier_zero]
  rw [fourier_overwrite, apply_ite (fourier · X), fourier_unif, ite_eq_right ne]
  by_cases biased : fourier (noisyTable B I) X = 0
  · rw [biased, ite_self, ite_self]
  -- A non-zero multiple of the secret has the same support as the secret.
  obtain ⟨a, rfl⟩ := key.eq_smul_of_biased biased
  exact if_congr (by simp [left_ne_zero_of_smul ne]) rfl rfl

/-- The probability of a table is determined by its secret sum. -/
theorem mass_noisyTable_eq (key : RigidKey G B I M) {U V : Table p n} (same : weightedSum M U = weightedSum M V) :
    (noisyTable B I).mass U = (noisyTable B I).mass V := by
  refine Complex.ofReal_injective ?_
  rw [mass_eq_fourier, mass_eq_fourier]
  refine Law.cex_congr _ fun X => ?_
  by_cases biased : fourier (noisyTable B I) X = 0
  · rw [biased, zero_mul, zero_mul]
  obtain ⟨a, rfl⟩ := key.eq_smul_of_biased biased
  rw [smul_weightedSum, smul_weightedSum, same]

/-- The secret sum is distributed as a sum of `n` noise terms. -/
theorem secretSum_noisyTable (key : RigidKey G B I M) :
    (noisyTable B I).map (weightedSum M) = ((noise p B).iid (Fin n)).map fun e => ∑ i, e i := by
  refine Law.ext_charFun ((ZMod.isPrimitive_stdAddChar p.val).mulShift_bijective.2.forall.2 fun a => ?_)
  rw [Law.charFun_sum, prod_const, card_univ, Fintype.card_fin]
  refine Eq.trans ?_ ((fourier_noisyTable_smul key.signs key.pos key.small key.selfDual key.secret a).trans
    (congrArg (· ^ n) (cex_noise key.pos key.small a).symm))
  simp only [Law.charFun_map, fourier, smul_weightedSum, AddChar.mulShift_apply]

end RigidKey

/-- If the probability of `x` depends only on `f x`, then `x` is uniform given `f x`. -/
theorem eq_bind_unif_cond {Ω Y : Type} [Fintype Ω] [Nonempty Ω] {μ : Law Ω} {f : Ω → Y}
    (h : ∀ x y, f x = f y → μ.mass x = μ.mass y) : μ = (μ.map f).bind fun s => (unif Ω).cond (f · = s) := by
  classical
  refine (μ.map_bind_cond f).symm.trans (Law.bind_congr_support _ fun s hs => Law.ext_mass fun y => ?_)
  obtain ⟨x, hx, rfl⟩ := Law.mem_support_map.1 hs
  rw [Law.mass_cond (Law.pr_fiber_pos f hx), Law.mass_cond (Law.pr_fiber_pos f (mem_support_unif x))]
  refine ite_congr rfl (fun same => ?_) fun _ => rfl
  rw [Law.pr_eq_sum, sum_congr rfl fun z hz => h z x (mem_filter.1 hz).2, h y x same, sum_const, nsmul_eq_mul,
    div_mul_cancel_right₀ (Law.mem_support.1 hx), mass_unif, pr_unif,
    div_div_div_cancel_right₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_div]

/-- The recipe of Section 3.1. -/
theorem RigidKey.noisyTable_eq (key : RigidKey G B I M) :
    noisyTable B I = ((noise p B).iid (Fin n)).bind fun e => (unif (Table p n)).cond fun U => weightedSum M U = ∑ i, e i :=
  (eq_bind_unif_cond fun _ _ => key.mass_noisyTable_eq).trans (by rw [key.secretSum_noisyTable, Law.map_bind])

end EquivalenceEncryption
