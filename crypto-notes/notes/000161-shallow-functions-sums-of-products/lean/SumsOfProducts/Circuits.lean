import SumsOfProducts.Knowledge
import SumsOfProducts.Tools.Counting
import SumsOfProducts.Tools.ShortSums

/-!
# What the players compute (Section 9.1)

A share is computed by a few layers of gates from a player's view `U` and the messages `𝒦`. The layers have to be kept
track of, because a share is split among helpers one layer at a time, and because they give the branching programs.

Only the proof of the splitting step needs the exact number of layers. Everywhere else one constant `c` bounds the
number of layers, the degree and the exponent of the size together: this is `computed c u m 𝒦 U`.
-/

noncomputable section

namespace SumsOfProducts

open Submodule

variable {Ω : Type} {ι : Type*} {𝒦 𝒦' S S' Γ : Set (Ω → 𝔽₂)} {U U' : Space Ω} {f g : Ω → 𝔽₂}
  {j j' D D' m m' s s' N : ℕ}

/-! ## Gates and sums -/

/-- The arbitrary functions of the messages `𝒦` and of at most `m` members of `S`. -/
def gates (m : ℕ) (𝒦 S : Set (Ω → 𝔽₂)) : Set (Ω → 𝔽₂) := {g | ∃ Γ, IsList m S Γ ∧ g ∈ 𝒟 (𝒦 ∪ Γ)}

/-- Definition 9.2. A `0`-sum is a polynomial of degree `D` in the view `U`. A `(j + 1)`-sum is a sum of `s` gates,
whose `m` arguments are `j`-sums. -/
def sums : (j D m s : ℕ) → (𝒦 : Set (Ω → 𝔽₂)) → (U : Space Ω) → Set (Ω → 𝔽₂)
  | 0, D, _, _, _, U => polys D (U : Set (Ω → 𝔽₂))
  | j + 1, D, m, s, 𝒦, U => sumsOf s (gates m 𝒦 (sums j D m s 𝒦 U))

@[gcongr] theorem gates_mono (hm : m ≤ m') (h𝒦 : 𝒦 ⊆ 𝒦') (hS : S ⊆ S') : gates m 𝒦 S ⊆ gates m' 𝒦' S' :=
  fun _ ⟨Γ, list, known⟩ => ⟨Γ, list.mono hm hS, determined_mono (Set.union_subset_union_left _ h𝒦) known⟩

theorem mem_gates_of_mem_determined (h : f ∈ 𝒟 𝒦) : f ∈ gates m 𝒦 S := ⟨∅, .empty, by rwa [Set.union_empty]⟩

theorem subset_gates (hm : 0 < m) : S ⊆ gates m 𝒦 S := fun f hf => ⟨{f}, .singleton hm hf, subset_determined (.inr rfl)⟩

theorem mul_mem_gates (hf : f ∈ gates m 𝒦 S) (hg : g ∈ gates m' 𝒦 S) : f * g ∈ gates (m + m') 𝒦 S := by
  obtain ⟨Γ, list, hf⟩ := hf
  obtain ⟨Γ', list', hg⟩ := hg
  exact ⟨Γ ∪ Γ', list.union list',
    mul_mem_determined (determined_mono (Set.union_subset_union_right _ Set.subset_union_left) hf)
      (determined_mono (Set.union_subset_union_right _ Set.subset_union_right) hg)⟩

theorem prod_mem_gates {T : Finset ι} {x : ι → Ω → 𝔽₂} (h : ∀ i ∈ T, x i ∈ gates m 𝒦 S) :
    ∏ i ∈ T, x i ∈ gates (T.card * m) 𝒦 S := by
  classical
  induction T using Finset.induction_on with
  | empty => exact mem_gates_of_mem_determined one_mem_determined
  | insert i T hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.succ_mul, mul_comm (x i)]
    exact mul_mem_gates (ih fun j hj => h j (by simp [hj])) (h i (by simp))

theorem span_range_subset_sumsOf [Fintype ι] (x : ι → Ω → 𝔽₂) :
    (span 𝔽₂ (Set.range x) : Set (Ω → 𝔽₂)) ⊆ sumsOf (Fintype.card ι) (Set.range x) := fun f hf => by
  obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun 𝔽₂).1 hf
  rw [← mul_one (Fintype.card ι)]
  refine sum_mem_sumsOf_mul fun i _ => ?_
  obtain h | h := bit_cases (c i)
  · rw [h, zero_smul]; exact zero_mem_sumsOf
  · rw [h, one_smul]; exact subset_sumsOf Nat.one_pos ⟨i, rfl⟩

/-- A polynomial of degree `D` in `N` functions is a sum of `(N + 1) ^ D` products of `D` factors. -/
theorem polys_subset_sumsOf (hΓ : IsList N S Γ) :
    (polys D Γ : Set (Ω → 𝔽₂)) ⊆
      sumsOf ((N + 1) ^ D) (Set.range fun x : Fin D → (insert 1 Γ : Set _) => ∏ i, (x i).1) := fun f hf => by
  classical
  have := (hΓ.finite.insert 1).fintype
  have spanned (D) : polys D Γ ≤ span 𝔽₂ (Set.range fun x : Fin D → (insert 1 Γ : Set _) => ∏ i, (x i).1) := by
    induction D with
    | zero => exact (pow_zero _).trans_le (one_le.2 (subset_span ⟨Fin.elim0, by simp⟩))
    | succ D ih =>
      rw [polys_add, polys_one]
      refine (mul_le_mul' ih le_rfl).trans (span_mul_span_le.2 ?_)
      rintro _ ⟨x, rfl⟩ g hg
      exact subset_span ⟨Fin.cons ⟨g, hg⟩ x, by simp [Fin.prod_univ_succ, mul_comm]⟩
  refine sumsOf_mono ?_ le_rfl (span_range_subset_sumsOf _ (spanned D hf))
  rw [Fintype.card_fun, Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  exact Nat.pow_le_pow_left ((Set.ncard_insert_le _ _).trans (Nat.succ_le_succ hΓ.length_le)) _

/-- Lemma 9.3(c). A polynomial in gates is a sum of gates with more arguments. -/
theorem polys_subset_sumsOf_gates (hΓ : IsList N (gates m 𝒦 S) Γ) :
    (polys D Γ : Set (Ω → 𝔽₂)) ⊆ sumsOf ((N + 1) ^ D) (gates (D * m) 𝒦 S) := by
  refine (polys_subset_sumsOf hΓ).trans (sumsOf_mono le_rfl (Set.range_subset_iff.2 fun x => ?_))
  have factors : insert 1 Γ ⊆ gates m 𝒦 S :=
    Set.insert_subset (mem_gates_of_mem_determined one_mem_determined) hΓ.subset
  simpa using prod_mem_gates (T := Finset.univ) fun i _ => factors (x i).2

theorem zero_mem_sums : 0 ∈ sums j D m s 𝒦 U := by
  cases j
  exacts [zero_mem (polys D _), zero_mem_sumsOf]

/-- Lemma 9.3(a). -/
@[gcongr] theorem sums_mono (hD : D ≤ D') (hm : m ≤ m') (hs : s ≤ s') (h𝒦 : 𝒦 ⊆ 𝒦') (hU : U ≤ U') :
    sums j D m s 𝒦 U ⊆ sums j D' m' s' 𝒦' U' := by
  induction j with
  | zero => exact polys_mono hD hU
  | succ j ih => exact sumsOf_mono hs (gates_mono hm h𝒦 ih)

theorem sums_mono_layers (hj : j ≤ j') (hm : 0 < m) (hs : 0 < s) : sums j D m s 𝒦 U ⊆ sums j' D m s 𝒦 U := by
  induction hj with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans ((subset_gates hm).trans (subset_sumsOf hs))

/-- Lemma 9.3(b). -/
theorem sum_mem_sums {T : Finset ι} {x : ι → Ω → 𝔽₂} (hN : 0 < N) (hT : T.card ≤ N)
    (h : ∀ i ∈ T, x i ∈ sums j D m s 𝒦 U) : ∑ i ∈ T, x i ∈ sums j D m (N * s) 𝒦 U := by
  cases j with
  | zero => exact Submodule.sum_mem (polys D _) h
  | succ j =>
    exact sumsOf_mono (Nat.mul_le_mul_right s hT)
      (gates_mono le_rfl le_rfl (sums_mono le_rfl le_rfl (Nat.le_mul_of_pos_left s hN) le_rfl le_rfl))
      (sum_mem_sumsOf_mul h)

/-! ## One constant for everything but the fan-in -/

/-- The functions that a player with the view `U` computes from the messages `𝒦` with `c + 1` layers of gates of fan-in
`m`, where a sum has `u ^ c` gates and the polynomials at the bottom have degree `c`. -/
def computed (c u m : ℕ) (𝒦 : Set (Ω → 𝔽₂)) (U : Space Ω) : Set (Ω → 𝔽₂) := sums (c + 1) c m (u ^ c) 𝒦 U

variable {a c c' u : ℕ}

theorem zero_mem_computed : 0 ∈ computed c u m 𝒦 U := zero_mem_sums

theorem sums_subset_computed (hj : j ≤ c + 1) (hD : D ≤ c) (hm : m ≤ m') (hs : s ≤ u ^ c) (h𝒦 : 𝒦 ⊆ 𝒦') (hU : U ≤ U')
    (u_pos : 0 < u := by positivity) (m_pos : 0 < m' := by positivity) : sums j D m s 𝒦 U ⊆ computed c u m' 𝒦' U' :=
  (sums_mono hD hm hs h𝒦 hU).trans (sums_mono_layers hj m_pos (by positivity))

theorem computed_mono (hc : c ≤ c') (hm : m ≤ m') (h𝒦 : 𝒦 ⊆ 𝒦') (hU : U ≤ U')
    (u_pos : 0 < u := by positivity) (m_pos : 0 < m' := by positivity) : computed c u m 𝒦 U ⊆ computed c' u m' 𝒦' U' :=
  sums_subset_computed (by omega) hc hm (Nat.pow_le_pow_right u_pos hc) h𝒦 hU

/-- A player who sees and hears more can compute more. -/
theorem computed_mono_view (h𝒦 : 𝒦 ⊆ 𝒦') (hU : U ≤ U') : computed c u m 𝒦 U ⊆ computed c u m 𝒦' U' :=
  sums_mono le_rfl le_rfl le_rfl h𝒦 hU

theorem mem_computed_of_mem (h : f ∈ U) (u_pos : 0 < u := by positivity) (m_pos : 0 < m := by positivity) :
    f ∈ computed 1 u m 𝒦 U :=
  sums_subset_computed (j := 0) (by omega) le_rfl le_rfl le_rfl le_rfl le_rfl u_pos m_pos (subset_polys Nat.one_pos h)

theorem smul_mem_computed (b : 𝔽₂) (h : f ∈ computed c u m 𝒦 U) : b • f ∈ computed c u m 𝒦 U := by
  obtain rfl | rfl := bit_cases b
  · rw [zero_smul]; exact zero_mem_computed
  · rwa [one_smul]

theorem sum_mem_computed {T : Finset ι} {x : ι → Ω → 𝔽₂} (hT : T.card ≤ u ^ a) (h : ∀ i ∈ T, x i ∈ computed c u m 𝒦 U)
    (u_pos : 0 < u := by positivity) (m_pos : 0 < m := by positivity) : ∑ i ∈ T, x i ∈ computed (a + c) u m 𝒦 U :=
  sums_subset_computed (by omega) (by omega) le_rfl (pow_add u a c).ge le_rfl le_rfl u_pos m_pos
    (sum_mem_sums (by positivity) hT h)

/-- One more gate on top. -/
theorem gates_subset_computed (u_pos : 0 < u := by positivity) (m_pos : 0 < m := by positivity) :
    gates m 𝒦 (computed c u m 𝒦 U) ⊆ computed (c + 1) u m 𝒦 U :=
  (subset_sumsOf (N := u ^ c) (by positivity)).trans <|
    sums_subset_computed (j := c + 2) (D := c) le_rfl (by omega) le_rfl (Nat.pow_le_pow_right u_pos c.le_succ) le_rfl
      le_rfl

/-- Any function of at most `m` computed bits is computed. -/
theorem comp_mem_computed [Fintype ι] (φ : (ι → 𝔽₂) → 𝔽₂) {x : ι → Ω → 𝔽₂} (hι : Fintype.card ι ≤ m)
    (h : ∀ i, x i ∈ computed c u m 𝒦 U) (u_pos : 0 < u := by positivity) (m_pos : 0 < m := by positivity) :
    (fun ω => φ fun i => x i ω) ∈ computed (c + 1) u m 𝒦 U :=
  gates_subset_computed u_pos m_pos
    ⟨Set.range x, .range hι h, comp_mem_determined φ fun i => subset_determined (.inr ⟨i, rfl⟩)⟩

end SumsOfProducts
