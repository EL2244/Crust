import SumsOfProducts.Statements
import SumsOfProducts.Digest
import Shared.Algebra.MvPolynomial.Functions

/-!
# The game of Section 2

This is Lemma 8.1 in its first and plainest case. The variables are the input bits, each of which is on at most one
forehead, and the arguments of the gates have degree one.
-/

noncomputable section

namespace SumsOfProducts

open Filter Submodule

theorem parity_mem_polys {n K : ℕ} (φ : (Fin n → 𝔽₂) →ₗ[𝔽₂] (Fin K → 𝔽₂)) (k : Fin K) :
    (fun x => φ x k) ∈ polys 1 (inputBits (Fin n)) := by
  have expand : (fun x => φ x k) = ∑ i, φ (fun j => if i = j then 1 else 0) k • fun x : Fin n → 𝔽₂ => x i := by
    funext x
    rw [φ.pi_apply_eq_sum_univ x]
    simp [mul_comm]
  rw [expand]
  exact sum_mem fun i _ => smul_mem _ _ (subset_polys Nat.one_pos ⟨i, rfl⟩)

theorem polys_inputBits_le {n D : ℕ} : polys D (inputBits (Fin n)) ≤ lowDegree (Fin n) 𝔽₂ D :=
  polys_range_le fun T degree => ((HasDegreeLEIn.prod_coord T).mono degree).congr fun x => by simp

theorem one_digest_for_many_gates : OneDigestForManyGates := by
  intro A
  obtain ⟨D, merge⟩ := exists_digest A 1 1
  refine ⟨D, ?_⟩
  filter_upwards [merge] with t merge n K B disjoint short args
  have oneForehead : ∀ z ∈ inputBits (Fin n), {v | z ∉ {h | Ignores h (B v)}}.ncard ≤ 1 := by
    rintro _ ⟨i, rfl⟩
    have hidden (v) (h : ¬ Ignores (fun x => x i) (B v)) : i ∈ B v :=
      by_contra fun out => h fun _ _ agree => agree i out
    exact Set.ncard_le_one_iff_subsingleton.2 fun v hv v' hv' =>
      disjoint.eq (Set.not_disjoint_iff.2 ⟨i, hidden v hv, hidden v' hv'⟩)
  obtain ⟨Ψ, list, serves⟩ := merge (Fin n → 𝔽₂) (Fin t) (Fin (t ^ A)) (inputBits (Fin n))
    (fun v => {h | Ignores h (B v)}) K (fun j => Set.range fun k x => args j x k) (by simp) (by simp) short oneForehead
    fun j => .range (by simp) (parity_mem_polys (args j))
  obtain ⟨digest, degree, entries⟩ := list.exists_tuple (zero_mem (polys D _))
  refine ⟨fun x i => digest i x, fun i => polys_inputBits_le (degree i), fun j gate => ?_⟩
  obtain ⟨Υ, lists, splits⟩ := serves j
  obtain ⟨first, known, rest, shared, sum⟩ :=
    mem_sup.1 (splits (comp_mem_determined gate (x := fun k x => args j x k) fun k => subset_determined ⟨k, rfl⟩))
  obtain ⟨ofDigest, value⟩ := exists_comp_of_mem_determined (determined_mono entries known)
  obtain ⟨share, own, rfl⟩ := mem_iSup_iff_shares.1 shared
  refine ⟨ofDigest, share, fun v x y agree => ?_, fun x => by simpa [value] using (congrFun sum x).symm⟩
  exact determined_le ((lists v).subset.trans polys_le_determined) (own v) x y fun z seen => seen.2 agree

end SumsOfProducts
