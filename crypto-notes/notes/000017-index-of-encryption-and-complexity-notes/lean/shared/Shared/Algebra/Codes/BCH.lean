import Shared.Algebra.Codes.ReedSolomon
import Shared.Algebra.Fields.Defs
import Shared.Algebra.Fields.Basic
import Shared.Algebra.Fields.Existence

/-! # BCH codes, and the duals of Reed–Solomon codes

A BCH code consists of the words over a small field that pass the Vandermonde checks `∑ i, x i • α i ^ j = 0` over an extension.
Over `F₂` the checks with even `j` follow from the others by squaring. -/

open Finset Matrix

namespace LinearCode

variable {F K ι : Type*} [Field F] [Field K] [Fintype ι] {α : ι → K} {t : ℕ}

/-- **The BCH bound**: the checks with exponents `0, …, t - 1` detect any `t` errors. -/
theorem bch_bound [DecidableEq F] [Algebra F K] (hα : Function.Injective α) {x : ι → F} (hw : hammingNorm x ≤ t)
    (h : ∀ j < t, ∑ i, x i • α i ^ j = 0) : x = 0 := by
  classical
  have := eq_zero_of_power_sums hα (x := fun i => algebraMap F K (x i))
    ((hammingNorm_comp_le_hammingNorm (fun _ => algebraMap F K) fun _ => map_zero _).trans hw)
    fun j hj => Eq.trans (sum_congr rfl fun i _ => by rw [Algebra.smul_def, mul_comm]) (h j hj)
  exact funext fun i => (algebraMap F K).injective ((congrFun this i).trans (map_zero _).symm)

/-- **The BCH bound for binary codes**: the `t` checks with exponents `1, 3, …, 2 t - 1` detect any `2 t` errors. -/
theorem bch_bound_binary [Algebra (ZMod 2) K] (hα : Function.Injective α) (h0 : ∀ i, α i ≠ 0) {x : ι → ZMod 2}
    (hw : hammingNorm x ≤ 2 * t) (h : ∀ j < t, ∑ i, x i • α i ^ (2 * j + 1) = 0) : x = 0 := by
  classical
  have all (j : ℕ) : 0 < j → j ≤ 2 * t → ∑ i, x i • α i ^ j = 0 := by
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj hjt
      obtain ⟨l, rfl | rfl⟩ : ∃ l, j = 2 * l ∨ j = 2 * l + 1 := ⟨j / 2, by omega⟩
      · have sq := FiniteField.sum_pow_card_pow (K := ZMod 2) univ (fun i => x i • α i ^ l) 1
        rw [ih l (by omega) (by omega) (by omega), ZMod.card, pow_one, zero_pow two_ne_zero] at sq
        refine Eq.trans (sum_congr rfl fun i _ => ?_) sq.symm
        rw [Algebra.smul_def, Algebra.smul_def, mul_pow, ← map_pow, ZMod.pow_card, ← pow_mul, mul_comm l]
      · exact h l (by omega)
  have := eq_zero_of_power_sums hα (x := fun i => algebraMap (ZMod 2) K (x i) * α i)
    ((hammingNorm_comp_le_hammingNorm (fun i b => algebraMap (ZMod 2) K b * α i) fun _ => by simp).trans hw)
    fun j hj => Eq.trans (sum_congr rfl fun i _ => by rw [Algebra.smul_def]; ring) (all (j + 1) j.succ_pos hj)
  exact funext fun i => (algebraMap (ZMod 2) K).injective
    (((mul_eq_zero.1 (congrFun this i)).resolve_right (h0 i)).trans (map_zero _).symm)

/-- `t` checks over an extension of degree `m` amount to `t m` checks over the base field. -/
theorem exists_parityCheck_of_extension [Algebra F K] [Module.Finite F K] {m : ℕ} (hm : Module.finrank F K = m)
    (a : Fin t → ι → K) : ∃ H : Matrix (Fin (t * m)) ι F, ∀ x, H *ᵥ x = 0 ↔ ∀ j, ∑ i, x i • a j i = 0 := by
  have e : (Fin t → K) ≃ₗ[F] (Fin (t * m) → F) := LinearEquiv.ofFinrankEq _ _ (by simp [Module.finrank_pi_fintype, hm])
  refine ⟨of fun r i => e (fun j => a j i) r, fun x => ?_⟩
  have : of (fun r i => e (fun j => a j i) r) *ᵥ x = e (∑ i, x i • fun j => a j i) := by
    ext r; simp [mulVec, dotProduct, mul_comm]
  rw [this, e.map_eq_zero_iff, funext_iff]
  simp

variable (F ι) in
/-- If `n ≤ q ^ m`, then some `t m` checks over `F_q` detect any `t` errors among `n` symbols. -/
theorem exists_bch [Fintype F] [DecidableEq F] (t : ℕ) {m : ℕ} (hm : m ≠ 0) (hn : Fintype.card ι ≤ Fintype.card F ^ m) :
    ∃ H : Matrix (Fin (t * m)) ι F, ∀ x, H *ᵥ x = 0 → hammingNorm x ≤ t → x = 0 := by
  obtain ⟨α⟩ := Function.Embedding.nonempty_of_card_le (hn.trans_eq (FiniteField.card_extension (K := F) hm).symm)
  obtain ⟨H, hH⟩ := exists_parityCheck_of_extension (FiniteField.finrank_extensionOfDegree (K := F) hm)
    fun (j : Fin t) i => α i ^ (j : ℕ)
  exact ⟨H, fun x hx hw => bch_bound α.injective hw fun j hj => (hH x).1 hx ⟨j, hj⟩⟩

variable (ι) in
/-- If `n < 2 ^ m`, then some `t m` parity checks detect any `2 t` errors among `n` bits. -/
theorem exists_bch_binary (t : ℕ) {m : ℕ} (hn : Fintype.card ι < 2 ^ m) :
    ∃ H : Matrix (Fin (t * m)) ι (ZMod 2), ∀ x, H *ᵥ x = 0 → hammingNorm x ≤ 2 * t → x = 0 := by
  classical
  rcases eq_or_ne m 0 with rfl | hm
  · exact ⟨0, fun x _ _ => hammingNorm_eq_zero.1 (by have := hammingNorm_le_card_fintype (x := x); omega)⟩
  obtain ⟨K, _, _, _, hK⟩ := FiniteField.exists_extension (K := ZMod 2) hm
  have hcard : Fintype.card K = 2 ^ m := by rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, hK]
  obtain ⟨α⟩ : Nonempty (ι ↪ (univ.erase (0 : K) : Finset K)) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_coe, card_erase_of_mem (mem_univ _), card_univ]; omega)
  obtain ⟨H, hH⟩ := exists_parityCheck_of_extension hK fun (j : Fin t) i => (α i).1 ^ (2 * (j : ℕ) + 1)
  exact ⟨H, fun x hx hw => bch_bound_binary (α := fun i => (α i).1) (Subtype.val_injective.comp α.injective)
    (fun i => ne_of_mem_erase (α i).2) hw fun j hj => (hH x).1 hx ⟨j, hj⟩⟩

/-- The dual of a Reed–Solomon code on all the points of a finite field is again such a code. -/
theorem dual_reedSolomon_id [Fintype F] {k l : ℕ} (h : k + l = Fintype.card F) :
    (reedSolomon (id : F → F) k).dual = reedSolomon id l := by
  have h1 := dim_add_dim_dual (reedSolomon (id : F → F) k)
  have h2 := dim_reedSolomon (α := (id : F → F)) (k := k) Function.injective_id (by omega)
  have h3 := dim_reedSolomon (α := (id : F → F)) (k := l) Function.injective_id (by omega)
  have h4 : (reedSolomon (id : F → F) l).dim = (reedSolomon (id : F → F) k).dual.dim := by omega
  refine (Submodule.eq_of_le_of_finrank_eq (reedSolomon_le.2 fun j hj => mem_dual_reedSolomon.2 fun i hi => ?_) h4).symm
  simp only [id, ← pow_add]
  exact FiniteField.sum_pow_lt_card_sub_one (K := F) (i + j) (by omega)

end LinearCode
