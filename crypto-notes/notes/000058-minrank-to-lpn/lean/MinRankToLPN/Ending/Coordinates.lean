import MinRankToLPN.Conventions.Cosets
import Shared.LinearAlgebra.RankNormalForm

/-!
# From a hidden hyperplane to LPN

Equations that are uniform in a hidden hyperplane, except that each is uniform in the whole space with probability `π`, are LPN without
coordinates. Given one vector outside the hyperplane, we choose coordinates in which it is the right-hand side. Then we add unknowns,
make the secret uniform and drop equations, as in operation (4) of Section 12.5.
-/

noncomputable section
namespace MinRankToLPN.Ending
open PlainMinRank Conditioning Submodule Module

variable {K R : Type} [Field K] [AddCommGroup R] [Module K R] [Finite R] {k : ℕ}

/-- A uniform element of `H`, which is replaced by a uniform vector with probability `π`. -/
def noisyElement (H : Submodule K R) (π : ℝ) : Law R := (coin π).bind fun b => coset (if b then ⊤ else H) 0

/-- Every nonzero vector is the last unit vector in some coordinates. -/
theorem exists_coordinates {t : R} (ht : t ≠ 0) (dim : finrank K R = k + 1) :
    ∃ e : R ≃ₗ[K] (Fin k → K) × K, e t = (0, 1) := by
  let e : R ≃ₗ[K] (Fin k → K) × K := .ofFinrankEq _ _ (by simp [dim])
  obtain ⟨E, hE⟩ := LinearIndependent.exists_linearEquiv_apply_eq (K := K) (u := fun _ : Unit => e t) (v := fun _ => (0, 1))
    (by simpa using ht) (by simp)
  exact ⟨e.trans E, hE ()⟩

variable [Finite K]

/-- One equation of LPN with the secret `s`. -/
def equation (s : Fin k → K) (π : ℝ) : Law ((Fin k → K) × K) :=
  (coin π).bind fun b => if b then unif _ else law fun a : Fin k → K => (a, a ⬝ᵥ s)

/-- A list of equations, as a matrix and its right-hand sides. -/
abbrev unzip {D : ℕ} := Equiv.arrowProdEquivProdArrow (Fin D) (fun _ => Fin k → K) fun _ => K

/-- Given the secret, the equations of LPN are independent. -/
theorem fieldLPN_eq (D : ℕ) (π : ℝ) :
    fieldLPN K k D π = (unif (Fin k → K)).bind fun s => ((equation s π).iid (Fin D)).map unzip := by
  have (s : Fin k → K) : equation s π =
      (unif _).bind fun a => (coin π).bind fun b => (unif K).map fun u => (a, if b then u else a ⬝ᵥ s) := by
    rw [Law.bind_comm]
    refine Law.bind_congr _ fun b => ?_
    cases b
    · exact Law.bind_congr (unif (Fin k → K)) fun a => ((unif K).map_const _).symm
    · exact unif_prod
  simp only [this, Law.iid, Law.pi_bind, Law.pi_map, ← unif_pi]
  exact Law.bind_comm (unif (Fin D → Fin k → K)) (unif (Fin k → K)) _

/-- A hyperplane that misses `(0, 1)` consists of the correct equations for some secret. -/
theorem exists_secret (φ : Dual K ((Fin k → K) × K)) (one : φ (0, 1) = 1) :
    ∃ s, (law fun a : Fin k → K => (a, a ⬝ᵥ s)) = coset (LinearMap.ker φ) 0 := by
  obtain ⟨s, hs⟩ := (dotProductEquiv K (Fin k)).surjective (-φ ∘ₗ .inl K _ K)
  have left (a : Fin k → K) : a ⬝ᵥ s = -φ (a, 0) := (dotProduct_comm a s).trans (LinearMap.congr_fun hs a)
  have error (a : Fin k → K) (y : K) : φ (a, y) = y - a ⬝ᵥ s := by
    rw [show (a, y) = y • ((0 : Fin k → K), (1 : K)) + (a, 0) by simp, map_add, map_smul, one, left, smul_eq_mul, mul_one,
      sub_neg_eq_add]
  refine ⟨s, law_eq_coset _ (fun a b => by simp [add_dotProduct]) fun ⟨a, y⟩ => ?_⟩
  rw [LinearMap.mem_ker, error, sub_eq_zero]
  exact ⟨fun h => ⟨a, by rw [h]⟩, fun ⟨_, h⟩ => by cases h; rfl⟩

/-- A vector, extended by uniform entries, can be read as one equation in `k` unknowns. Each hyperplane that misses `t` becomes the
set of correct equations for some secret. -/
theorem exists_reading {t : R} (ht : t ≠ 0) (dim : finrank K R ≤ k + 1) :
    ∃ read : R → Law ((Fin k → K) × K), IsReduction read ∧
      ∀ θ : Dual K R, θ t = 1 → ∃ s, (coset (LinearMap.ker θ) 0).bind read = law fun a : Fin k → K => (a, a ⬝ᵥ s) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le dim
  obtain ⟨e, he⟩ := exists_coordinates (K := K) (k := k) (t := (t, (0 : Fin d → K))) (by simp [ht]) (by simp [hd])
  have affine : RandomAffine fun r : R => law fun z => e (r, z) :=
    .of_coins (unif (Fin d → K)) (fun (r : R) z => e (r, z)) fun z => ((AffineIn.refl _).pair (.const z)).additive e e.map_add
  refine ⟨_, ⟨affine, (law_prod e).symm.trans (law_bijective e.bijective)⟩, fun θ hθ => ?_⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : Dual K ((Fin k → K) × K), ∀ p, φ p = θ (e.symm p).1 :=
    ⟨θ ∘ₗ .fst K R (Fin d → K) ∘ₗ e.symm.toLinearMap, fun _ => rfl⟩
  obtain ⟨s, correct⟩ := exists_secret φ (by rw [hφ, ← he, e.symm_apply_apply, hθ])
  have hyperplane := law_eq_coset (U := LinearMap.ker φ) (fun p : LinearMap.ker θ × (Fin d → K) => e (p.1.1, p.2))
    (fun a b => e.map_add (a.1.1, a.2) (b.1.1, b.2)) fun p => by
      rw [LinearMap.mem_ker, hφ]
      refine ⟨fun h => ⟨(⟨(e.symm p).1, h⟩, (e.symm p).2), e.apply_symm_apply p⟩, ?_⟩
      rintro ⟨v, rfl⟩
      rw [e.symm_apply_apply]
      exact v.1.2
  refine ⟨s, ?_⟩
  rw [correct, ← hyperplane, law_prod, coset, law_bind]
  exact (unif (LinearMap.ker θ)).bind_congr fun u => by rw [zero_add]

/-- Add `s` to the secret of an equation. -/
def shift (s : Fin k → K) : (Fin k → K) × K →+ (Fin k → K) × K :=
  .mk' (fun p => (p.1, p.2 + p.1 ⬝ᵥ s)) fun a b => by simp [add_dotProduct, add_add_add_comm]

theorem unif_shift (s : Fin k → K) : (unif _).map (shift s) = unif _ :=
  (unif_map _).trans (law_of_surjective (shift s) fun p => ⟨(p.1, p.2 - p.1 ⬝ᵥ s), Prod.ext rfl (sub_add_cancel p.2 (p.1 ⬝ᵥ s))⟩)

theorem equation_shift (s₀ s : Fin k → K) (π : ℝ) : (equation s₀ π).map (shift s) = equation (s₀ + s) π := by
  rw [equation, equation, Law.bind_map]
  refine (coin π).bind_congr fun b => ?_
  split_ifs
  · exact unif_shift s
  · rw [law_map]
    exact law_congr fun a => Prod.ext rfl (dotProduct_add a s₀ s).symm

/-- Keep the first `D'` vectors, read each as an equation, and add one uniform vector to the secret of them all. -/
def readAll {D D' : ℕ} (le : D' ≤ D) (read : R → Law ((Fin k → K) × K)) (v : Fin D → R) :
    Law ((Fin D' → Fin k → K) × (Fin D' → K)) :=
  (unif (Fin k → K)).bind fun s => (Law.pi fun i => (read (v (Fin.castLE le i))).map (shift s)).map unzip

omit [AddCommGroup R] [Module K R] [Finite R] in
theorem iid_readAll {D D' : ℕ} (le : D' ≤ D) (read : R → Law ((Fin k → K) × K)) (μ : Law R) :
    (μ.iid (Fin D)).bind (readAll le read) =
      (unif (Fin k → K)).bind fun s => (((μ.bind read).map (shift s)).iid (Fin D')).map unzip := by
  unfold readAll Law.iid
  rw [Law.bind_comm _ (unif (Fin k → K))]
  refine (unif (Fin k → K)).bind_congr fun s => ?_
  rw [Law.bind_map μ, Law.pi_bind (fun _ : Fin D' => μ) fun _ r => (read r).map (shift s),
    ← Law.pi_map_comp (fun _ : Fin D => μ) (Fin.castLE_injective le), Law.map_bind, Law.bind_map]

omit [Module K R] in
theorem readAll_isReduction {D D' : ℕ} (le : D' ≤ D) {read : R → Law ((Fin k → K) × K)} (h : IsReduction read) :
    IsReduction (readAll le read) where
  affine := by
    have one (s : Fin k → K) (i : Fin D') :=
      (h.affine.after (fun v : Fin D → R => v (Fin.castLE le i)) fun _ _ => rfl).map (shift s) (map_add (shift s))
    have all := RandomAffine.bind (unif (Fin k → K)) fun s => (RandomAffine.pi (one s)).map unzip fun _ _ => rfl
    unfold readAll
    exact all
  uniform := by
    have (s : Fin k → K) : (((unif _).map (shift s)).iid (Fin D')).map unzip = unif _ := by
      rw [unif_shift, ← unif_fun, unif_map, law_bijective (Equiv.bijective _)]
    rw [unif_fun (Fin D) R, iid_readAll, h.uniform, (unif (Fin k → K)).bind_congr this, Law.bind_const]

/-- Uniform coins may be replaced by any uniform function of them. -/
theorem bind_unif_comp {Ω α : Type} [Finite Ω] [Nonempty Ω] {f : Ω → Ω} (h : law f = unif Ω) (κ : Ω → Law α) :
    ((unif Ω).bind fun ω => κ (f ω)) = (unif Ω).bind κ := by
  rw [← law_bind, h]

/-- **One reduction turns noisy elements of any hyperplane that misses `t` into LPN.** -/
theorem exists_toLPN {t : R} (ht : t ≠ 0) (dim : finrank K R ≤ k + 1) {D D' : ℕ} (le : D' ≤ D) (π : ℝ) :
    ∃ κ : (Fin D → R) → Law ((Fin D' → Fin k → K) × (Fin D' → K)), IsReduction κ ∧
      ∀ θ : Dual K R, θ t = 1 → ((noisyElement (LinearMap.ker θ) π).iid (Fin D)).bind κ = fieldLPN K k D' π := by
  obtain ⟨read, reduction, correct⟩ := exists_reading (K := K) ht dim
  refine ⟨readAll le read, readAll_isReduction le reduction, fun θ hθ => ?_⟩
  obtain ⟨s₀, correct⟩ := correct θ hθ
  have one : (noisyElement (LinearMap.ker θ) π).bind read = equation s₀ π := by
    rw [noisyElement, equation, Law.bind_bind]
    refine (coin π).bind_congr fun b => ?_
    split_ifs
    · rw [coset_top, reduction.uniform]
    · exact correct
  rw [iid_readAll, one, fieldLPN_eq, ← bind_unif_comp (law_add_left s₀) fun s => ((equation s π).iid (Fin D')).map unzip]
  exact (unif (Fin k → K)).bind_congr fun s => by rw [equation_shift]

end MinRankToLPN.Ending
