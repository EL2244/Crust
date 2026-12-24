import ThreeXors.AnyPredicate.NoisyParities.ClosurePropertiesOfHiding
import ThreeXors.AnyPredicate.NoisyParities.WordFromNoisyBits
import ThreeXors.GeneralTheorem.ExplicitTree.TreeAndStatements

/-! # A matrix of LPN samples

If LPN is hard, then noisy inner products of secret rows and secret columns form a pseudorandom matrix
(`LpnHardAt.matrix`). At a noise rate of at most 2^-ζ, it is a matrix of low rank plus noise in which any k entries of a
column are all ones with probability at most 2^(-ζ k) (`lowPairSt`).

The main theorem does not need this file. -/

noncomputable section
set_option synthInstance.maxSize 4096
namespace Pke.GeneralProof
open Finset Pke.Keys Pke.WeakPrfs.Lin NoisyParity Classical

/-- The factors of a matrix of rank at most D: a vector of D bits for each of its 2^n columns, and one for each of its
2^(2n) rows. -/
abbrev LowRankFactors (n D : ℕ) : Type := (V n → V D) × (V n × V n → V D)

/-- The entry of that matrix in row q.1 and column q.2. -/
def LowRankFactors.entry {n D : ℕ} (F : LowRankFactors n D) (q : (V n × V n) × V n) : F2 := ∑ l, F.1 q.2 l * F.2 q.1 l

/-- A random matrix of low rank plus noise is pseudorandom. Each row is an instance of LPN with its own secret, and a
hybrid argument over the rows multiplies the advantage by 2^(2n). -/
theorem LpnHardAt.matrix {n x D a b L L' : ℕ} (h : LpnHardAt D (2 ^ n) a b L') (hD : D ≤ 2 ^ x) (le : L + x + 3 ≤ L') :
    Pseudorandom (2 ^ L) (2 ^ (2 * n) * lv L')
      fun (ω : LowRankFactors n D × ((V n × V n) × V n → Fin (b + 1))) q => ω.1.entry q + nz a (ω.2 q) := by
  have cO : Fintype.card (V n × V n) = 2 ^ (2 * n) := by simp [two_mul, pow_add]
  obtain ⟨e⟩ : Nonempty (V n ≃ Fin (2 ^ n)) := ⟨Fintype.equivOfCardEq (by simp)⟩
  have one := Nat.two_pow_pos x
  -- All rows share the public vectors. Replace them by uniform rows one at a time.
  have sh := Pseudorandom.shared (ι := V n × V n) (t := D + 1) (s' := 2 ^ L)
    (P := fun (A : Fin (2 ^ n) → V D) (k : V D × (Fin (2 ^ n) → Fin (b + 1))) i => ∑ l, A i l * k.1 l + nz a (k.2 i)) h
    (fun k => .pi fun i => by
      have af : IsAffine fun w : V D => ∑ l, w l * k.1 l + nz a (k.2 i) :=
        (IsAffine.sum _ fun l => (IsAffine.apply l).mul_const _).add (.const _)
      exact (af.localCirc.mono (by simp)).comp_proj (IsProj.apply i))
    (NoisyTools.local_map_size_le (x := x + 1) (by rw [pow_succ]; omega) (by omega))
  -- Drop the public vectors, and arrange the outputs as a matrix.
  have inj : Function.Injective fun q : (V n × V n) × V n => (q.1, e q.2) := fun q q' w =>
    Prod.ext (Prod.mk.inj w).1 (e.injective (Prod.mk.inj w).2)
  have a1 := ((sh.map_proj (f := Prod.snd) (by fun_prop) (law_snd fun ω => ω)).uncurry.restrict inj).comp_key
    (law_bijective (Equiv.bijective
      (⟨fun ω => (fun i => ω.1.1 (e.symm i), fun r => (ω.1.2 r, fun i => ω.2 (r, e.symm i))),
        fun p => ((fun ξ => p.1 (e ξ), fun r => (p.2 r).1), fun q => (p.2 q.1).2 (e q.2)),
        fun ω => by simp only [Equiv.symm_apply_apply], fun p => by simp only [Equiv.apply_symm_apply]⟩ :
        LowRankFactors n D × ((V n × V n) × V n → Fin (b + 1)) ≃
          (Fin (2 ^ n) → V D) × (V n × V n → V D × (Fin (2 ^ n) → Fin (b + 1))))))
  rw [cO] at a1
  simp only [Equiv.coe_fn_mk, Equiv.symm_apply_apply] at a1
  exact a1.mono le_rfl (le_of_eq (by push_cast; rfl))

/-- Independent events of probability at most 2^-ζ all hold on a set Y with probability at most 2^(-ζ |Y|). -/
theorem pr_all_independent_le_two_pow {R K : Type} [Finite R] [Finite K] [Nonempty K] {E : R → K → Prop} {ζ : ℕ}
    (h : ∀ r, (unif K).pr (E r) ≤ 1 / 2 ^ ζ) (Y : Finset R) :
    ((unif (R → K)).pr fun k => ∀ r ∈ Y, E r (k r)) ≤ 1 / 2 ^ (ζ * #Y) := by
  rw [pr_unif_forall_mem (Ω := fun _ : R => K) E Y, pow_mul, ← one_div_pow, ← prod_const]
  exact prod_le_prod₀ (fun _ _ => Law.pr_nonneg ..) fun r _ => h r

/-- At a low rate the matrix of `LpnHardAt.matrix` serves as it is, since its errors are independent and rare. -/
theorem lowPairSt : LowRateGivesLowRankPlusSparse := by
  intro n x ζ D a b L L' hD ha le h
  refine ⟨LowRankFactors n D × ((V n × V n) × V n → Fin (b + 1)), inferInstance, inferInstance, Fin D, inferInstance,
    fun ω l ξ => ω.1.1 ξ l, fun ω l r => ω.1.2 r l, fun ω r ξ => nz a (ω.2 (r, ξ)), by simpa using hD,
    (h.matrix hD (by omega)).mono le_rfl (NoisyTools.mul_err_le le_rfl (by omega)), fun ξ Y => ?_⟩
  have one : ((unif (Fin (b + 1))).pr fun c => nz a c = 1) ≤ 1 / 2 ^ ζ := by
    have := wkNoise (le_trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos ζ)) ha) fun s => if s = 1 then 1 else 0
    rw [Law.pr_eq, this, ite_eq_left rfl, ite_eq_right (by decide), sub_zero, one_mul, add_zero,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast ha
  have := pr_all_independent_le_two_pow (E := fun (_ : V n × V n) c => nz a c = 1) (fun _ => one) Y
  rw [← law_restrict (Prod.mk_left_injective ξ), pr_law] at this
  exact (pr_unif_snd fun c : (V n × V n) × V n → Fin (b + 1) => ∀ r ∈ Y, nz a (c (r, ξ)) = 1).trans_le this

end Pke.GeneralProof
