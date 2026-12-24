import SumsOfProducts.Digest
import SumsOfProducts.Splitting.Basic

/-!
# The splittings that one digest gives (Steps 1, 2 and 5 of Proposition 9.7)

Lemma 8.1 applies when the lists are polynomials in variables that nearly all the helpers know. At the bottom these
variables are the parities that span the view. Higher up they are bits that nearly all the helpers can compute.
-/

noncomputable section

namespace SumsOfProducts.Splitting

open Filter Submodule

/-- Step 1. Lists of polynomials in the view split. -/
theorem listsSplit_zero : ListsSplit 0 := by
  intro c Δ
  obtain ⟨D, merge⟩ := exists_digest c Δ c
  refine ⟨D, ?_⟩
  filter_upwards [merge, eventually_gt_atTop 0]
    with t merge t_pos Ω P I _ _ _ V U 𝒦 m Γ shared helpers few m_pos short lists
  have : Nonempty P := Fintype.card_pos_iff.1 (by omega)
  let Z := {g | g ∈ V ∧ {v | g ∉ U v}.ncard ≤ Δ}
  have spans : (V : Set (Ω → 𝔽₂)) ⊆ affine Z := fun _ h => span_mono (Set.subset_insert 1 Z) (shared h)
  obtain ⟨Ψ, digest, serves⟩ := merge Ω P I Z (fun v => U v) m Γ helpers few short (fun _ h => h.2)
    fun i => (lists i).mono le_rfl (polys_le_polys le_rfl spans)
  exact canSplit_of_digest (by omega) t_pos (by positivity) (digest.mono le_rfl (polys_mono le_rfl fun _ h => h.1))
    fun i => (serves i).imp fun Υ ⟨own, splits⟩ =>
      ⟨fun v => (own v).mono le_rfl (polys_mono le_rfl fun _ h => ⟨h.1.1, h.2⟩), splits⟩

/-- Step 2. To split a sum of gates, split the arguments of each gate. -/
theorem ListsSplit.bits {j : ℕ} (h : ListsSplit j) : BitsSplit (j + 1) := by
  intro c Δ
  obtain ⟨c', split⟩ := h (c + c) Δ
  refine ⟨c + c', ?_⟩
  filter_upwards [split, eventually_gt_atTop 0]
    with t split t_pos Ω P I _ _ _ V U 𝒦 m σ shared helpers few m_pos short bits
  have grow (e : ℕ) : t ^ c ≤ t ^ (c + e) := Nat.pow_le_pow_right t_pos (by omega)
  choose gate isGate total using fun i =>
    exists_terms_of_zero_mem (S := gates m 𝒦 (sumsAt j c t m 𝒦 V)) (mem_gates_of_mem_determined (zero_mem _)) (bits i)
  choose Γ lists known using isGate
  obtain ⟨𝒦', said, isSplit⟩ := split Ω P (I × Fin (t ^ c)) V U 𝒦 m (fun x => Γ x.1 x.2) shared helpers
    (by simpa [pow_add] using Nat.mul_le_mul_right (t ^ c) few) m_pos (short.trans (grow c))
    fun x => (lists x.1 x.2).mono le_rfl (sumsAt_mono (by omega) le_rfl le_rfl le_rfl le_rfl t_pos)
  refine ⟨𝒦', said.mono (by omega) le_rfl le_rfl t_pos (by positivity), fun i => ?_⟩
  choose share own sum using fun k =>
    (isSplit (i, k)).exists_shares (determined_mono (Set.union_subset_union_left _ said.subset) (known i k))
  refine ⟨fun v => ∑ k, share k v, fun v => ?_, by simp only [Finset.sum_comm (γ := P), sum, total]⟩
  exact sum_mem_sumsOf (by simpa using grow c') fun k _ =>
    gates_mono le_rfl le_rfl (sumsAt_mono (Nat.le_add_left c' c) le_rfl le_rfl le_rfl le_rfl t_pos) (own k v)

/-- Lemma 9.3(c). A polynomial of constant degree in sums of gates is a sum of gates of the same layer. -/
theorem polys_subset_sumsAt {Ω : Type} {j c c' t m D : ℕ} {𝒦 Z : Set (Ω → 𝔽₂)} {V : Space Ω} (ht : 2 ≤ t) (hD : D ≤ t)
    (hc : c + (2 * c + 1) * D ≤ c') (list : IsList (t ^ c) (sumsAt (j + 1) c t m 𝒦 V) Z) :
    (polys D Z : Set (Ω → 𝔽₂)) ⊆ sumsAt (j + 1) c' t (m * t) 𝒦 V := by
  have t_pos : 0 < t := by omega
  obtain ⟨z, isSum, entries⟩ := list.exists_tuple zero_mem_sums
  choose gate isGate total using fun i =>
    exists_terms_of_zero_mem (S := gates m 𝒦 (sumsAt j c t m 𝒦 V)) (mem_gates_of_mem_determined (zero_mem _)) (isSum i)
  have allGates : IsList (t ^ c * t ^ c) (gates m 𝒦 (sumsAt j c t m 𝒦 V)) (Set.range (Function.uncurry gate)) :=
    .range (by simp) fun x => isGate x.1 x.2
  have spans : Z ⊆ affine (Set.range (Function.uncurry gate)) := entries.trans <| Set.range_subset_iff.2 fun i =>
    total i ▸ Submodule.sum_mem _ fun k _ => subset_affine ⟨(i, k), rfl⟩
  have count : t ^ c * t ^ c + 1 ≤ t ^ (2 * c + 1) := by
    rw [pow_succ, two_mul, pow_add]
    exact (Nat.lt_mul_iff_one_lt_right (by positivity)).2 ht
  exact fun f hf => sumsOf_mono ((pow_le_of_le_pow count D).trans (Nat.pow_le_pow_right t_pos (by omega)))
    (gates_mono ((Nat.mul_le_mul_right m hD).trans_eq (mul_comm t m)) le_rfl
      (sumsAt_mono (c' := c') (by omega) le_rfl (Nat.le_mul_of_pos_right m t_pos) le_rfl le_rfl t_pos))
    (polys_subset_sumsOf_gates allGates (polys_le_polys le_rfl spans hf))

/-- Step 5. Lists split if they are made of bits `Z`, each of which all but `d` of the helpers can compute. -/
theorem split_common (j c d : ℕ) : ∃ c', ∀ᶠ t : ℕ in atTop,
    ∀ (Ω P I : Type) [Finite Ω] [Fintype P] [Fintype I] (V : Space Ω) (U : P → Space Ω) (𝒦 Z : Set (Ω → 𝔽₂)) (m : ℕ)
      (Ξ : I → Set (Ω → 𝔽₂)), t ≤ Fintype.card P → Fintype.card I ≤ t ^ c → 0 < m → m ≤ t ^ c →
      IsList (t ^ c) (sumsAt (j + 1) c t m 𝒦 V) Z → (∀ z ∈ Z, {v | z ∉ sumsAt (j + 1) c t m 𝒦 (V ⊓ U v)}.ncard ≤ d) →
      (∀ i, IsList m (polys 1 Z) (Ξ i)) → CanSplit (j + 1) c' t (m * t) V U 𝒦 Ξ := by
  obtain ⟨D, merge⟩ := exists_digest c d 1
  refine ⟨c + (2 * c + 1) * D + j, ?_⟩
  filter_upwards [merge, eventually_ge_atTop 2, eventually_ge_atTop D]
    with t merge ht hD Ω P I _ _ _ V U 𝒦 Z m Ξ helpers few m_pos short bits common lists
  have : Nonempty P := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨Ψ, digest, serves⟩ :=
    merge Ω P I Z (fun v => sumsAt (j + 1) c t m 𝒦 (V ⊓ U v)) m Ξ helpers few short common lists
  refine canSplit_of_digest (by omega) (by omega) (Nat.mul_pos m_pos (by omega))
    (digest.mono le_rfl (polys_subset_sumsAt ht hD (by omega) bits)) fun i => (serves i).imp fun Υ ⟨own, splits⟩ =>
      ⟨fun v => (own v).mono le_rfl (polys_subset_sumsAt (c := c) ht hD (by omega) ?_), splits⟩
  exact ⟨Set.toFinite _, bits.length_le.trans' (Set.ncard_le_ncard Set.inter_subset_left), Set.inter_subset_right⟩

end SumsOfProducts.Splitting
