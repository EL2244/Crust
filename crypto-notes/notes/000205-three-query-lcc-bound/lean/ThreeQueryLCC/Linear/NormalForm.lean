import ThreeQueryLCC.Linear.RecoverySets

/-!
# From a corrector to disjoint triples (Definition 6.2 and Corollary 6.3)

With three queries, Lemma 6.1 writes each nonzero column of the generator matrix as a combination of at most three
columns, in many disjoint ways. After we append some zero columns, each of these combinations can be padded so that it
has exactly three terms, all with nonzero coefficients.
-/

namespace ThreeQueryLCC

open Finset Function

variable {F V V' ι κ : Type} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup V'] [Module F V']

/-- **Definition 6.2.** Every nonzero vector of the list `v` is a combination of three of them, with coefficients in
`Λ`, in `m` disjoint ways. With `m ≥ δ n`, this is the paper's `(δ, Λ)`-normal form. -/
def HasTriples (Λ : Subgroup Fˣ) (v : ι → V) (m : ℕ) : Prop :=
  ∀ i, v i ≠ 0 → ∃ (triple : Fin m × Fin 3 ↪ ι) (c : Fin m × Fin 3 → Fˣ),
    (∀ p, c p ∈ Λ) ∧ ∀ t, v i = ∑ k, (c (t, k) : F) • v (triple (t, k))

variable {Λ : Subgroup Fˣ} {v : ι → V} {m : ℕ}

/-- The relations among the columns remain valid in a quotient. -/
theorem HasTriples.map (h : HasTriples Λ v m) (f : V →ₗ[F] V') : HasTriples Λ (fun j => f (v j)) m := fun i hi =>
  let ⟨triple, c, mem, sum⟩ := h i fun zero => hi (by simp [zero])
  ⟨triple, c, mem, fun t => by simpa using congrArg f (sum t)⟩

theorem HasTriples.reindex (h : HasTriples Λ v m) (e : κ ≃ ι) : HasTriples Λ (fun j => v (e j)) m := fun i hi =>
  let ⟨triple, c, mem, sum⟩ := h (e i) hi
  ⟨triple.trans e.symm.toEmbedding, c, mem, by simpa using sum⟩

namespace Linear

/-- The triples may be given as sets. -/
theorem hasTriples_of_finsets (h : ∀ i, v i ≠ 0 → ∃ T : Fin m → Finset ι, Pairwise (Disjoint on T) ∧
    ∀ t, #(T t) = 3 ∧ ∃ c : ι → F, (∀ j ∈ T t, c j ≠ 0) ∧ v i = ∑ j ∈ T t, c j • v j) :
    HasTriples (⊤ : Subgroup Fˣ) v m := fun i hi => by
  obtain ⟨T, disjoint, triples⟩ := h i hi
  choose size c nonzero sum using triples
  let e (t) : Fin 3 ≃ T t := (equivFinOfCardEq (size t)).symm
  refine ⟨⟨fun p => e p.1 p.2, ?_⟩, fun p => Units.mk0 _ (nonzero p.1 _ (e p.1 p.2).2), fun _ => trivial, fun t => ?_⟩
  · rintro ⟨s, k⟩ ⟨t, l⟩ (eq : (e s k).1 = (e t l).1)
    obtain rfl : s = t := by_contra fun ne => disjoint_left.1 (disjoint ne) (e s k).2 (eq ▸ (e t l).2)
    rw [(e s).injective (Subtype.ext eq)]
  · rw [sum t, ← sum_coe_sort, ← (e t).sum_comp]
    rfl

/-- Two zero columns for each of the `m` sets are enough to pad them to triples. -/
theorem hasTriples_pad (h : ∀ i, v i ≠ 0 → ∃ Q : Fin m → Finset ι, Pairwise (Disjoint on Q) ∧
    ∀ t, #(Q t) ≤ 3 ∧ ∃ c : ι → F, v i = ∑ j ∈ Q t, c j • v j) :
    HasTriples (⊤ : Subgroup Fˣ) (Sum.elim v fun _ : Fin m × Fin 2 => 0) m := by
  classical
  refine hasTriples_of_finsets ?_
  rintro (i | _) hi
  swap
  · exact absurd rfl hi
  obtain ⟨Q, disjoint, sets⟩ := h i hi
  choose size c sum using sets
  let used (t) := {j ∈ Q t | c t j ≠ 0}
  replace sum (t) : v i = ∑ j ∈ used t, c t j • v j :=
    (sum t).trans (sum_filter_of_ne fun _ _ => left_ne_zero_of_smul).symm
  have nonempty (t) : 0 < #(used t) := card_pos.2 (nonempty_of_sum_ne_zero ((sum t).symm.trans_ne hi))
  have padding (t) : ∃ Z ⊆ (univ : Finset (Fin 2)), #Z = 3 - #(used t) :=
    exists_subset_card_eq (by have := nonempty t; simp only [card_univ, Fintype.card_fin]; omega)
  choose Z _ hZ using padding
  refine ⟨fun t => (used t).disjSum ({t} ×ˢ Z t), fun s t ne => disjoint_left.2 ?_,
    fun t => ⟨?_, Sum.elim (c t) 1, by simp [used], by simpa [sum_disjSum] using sum t⟩⟩
  · have := disjoint_left.1 (disjoint ne)
    rintro (j | p) <;> simp only [inl_mem_disjSum, inr_mem_disjSum, mem_product, used] <;> grind
  · have : #(used t) ≤ 3 := (card_filter_le _ _).trans (size t)
    simp only [card_disjSum, card_product, card_singleton, hZ]
    omega

end Linear

/-- **Corollary 6.3.** The columns of a generator matrix, padded with zeros, are in normal form. -/
theorem IsCorrectableOnAverage.exists_normal_form [DecidableEq F] {n : ℕ} {ρ ε : ℝ} {C : LinearCode F (Fin n)}
    (h : IsCorrectableOnAverage 3 ρ ε (C : Set (Fin n → F))) (hε : BeatsGuessing F ε) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ (N m : ℕ) (v : Fin N → Fin C.dim → F), n ≤ N ∧ N ≤ 3 * n ∧ ρ / 5 * N ≤ m ∧
      Submodule.span F (Set.range v) = ⊤ ∧ HasTriples (⊤ : Subgroup Fˣ) v m := by
  obtain ⟨v, spans, mem⟩ := Linear.exists_columns C
  let m := ⌈ρ * n / 3⌉₊
  have large : ρ * n / 3 ≤ m := Nat.le_ceil _
  have small : m ≤ n := Nat.ceil_le.2 (by nlinarith [n.cast_nonneg (α := ℝ)])
  let e : Fin (n + m * 2) ≃ Fin n ⊕ Fin m × Fin 2 := (Fintype.equivFinOfCardEq (by simp)).symm
  refine ⟨n + m * 2, m, _, by omega, by omega, by push_cast; nlinarith [m.cast_nonneg (α := ℝ)], ?_,
    (Linear.hasTriples_pad (v := v) fun i hi => ?_).reindex e⟩
  · exact eq_top_mono (Submodule.span_mono (Set.range_subset_iff.2 fun j => ⟨e.symm (.inl j), by simp⟩)) spans
  · have row (k) : (fun j => v j k) ∈ C := (mem _).2 ⟨Pi.single k 1, by simp⟩
    obtain ⟨k, hk⟩ := ne_iff.1 hi
    obtain ⟨M, many, disjoint, recovers⟩ := h.exists_recovery_sets hε ⟨_, row k, hk⟩
    have enough : m ≤ #M := Nat.ceil_le.2 (by simp at many; linarith)
    obtain ⟨Q⟩ : Nonempty (Fin m ↪ M) := Embedding.nonempty_of_card_le (by simpa using enough)
    refine ⟨fun t => Q t, fun s t ne => disjoint _ (Q s).2 _ (Q t).2 fun eq => ne (Q.injective (Subtype.ext eq)),
      fun t => ?_⟩
    obtain ⟨size, c, hc⟩ := recovers _ (Q t).2
    exact ⟨size, c, funext fun k => by simpa using hc _ (row k)⟩

theorem IsLCC.exists_normal_form [DecidableEq F] {n : ℕ} {ρ ε : ℝ} {C : LinearCode F (Fin n)}
    (h : IsLCC 3 ρ ε (C : Set (Fin n → F))) (hε : BeatsGuessing F ε) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ (N m : ℕ) (v : Fin N → Fin C.dim → F), n ≤ N ∧ N ≤ 3 * n ∧ ρ / 5 * N ≤ m ∧
      Submodule.span F (Set.range v) = ⊤ ∧ HasTriples (⊤ : Subgroup Fˣ) v m :=
  h.onAverage.exists_normal_form hε hρ hρ1

end ThreeQueryLCC
