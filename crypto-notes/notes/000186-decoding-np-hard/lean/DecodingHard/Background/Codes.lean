import DecodingHard.Definitions
import Shared.Algebra.Codes.Basic
import Shared.Algebra.Codes.Dual
import Shared.Complexity.Math.F2
import Shared.Complexity.PolyTime.Search.Elimination
import Shared.Complexity.PolyTime.Search.Numbering
import Shared.Probability.Basic

/-! Relative weights, images of a code under linear maps, parity checks, and turning any spanning set into a generator matrix. -/

noncomputable section

namespace DecodingHard

open Complexity Finset Matrix LinearCode

section
variable {ι κ μ : Type} [Fintype ι] [Fintype κ]

theorem rwt_eq_pr [Nonempty ι] (u : ι → F2) : rwt u = (unif ι).pr fun i => u i = 1 := by
  rw [Law.pr_congr _ fun i => (by decide : ∀ x : F2, x = 1 ↔ x ≠ 0) (u i), pr_unif]
  rfl

theorem rwt_nonneg (u : ι → F2) : 0 ≤ rwt u := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem rwt_le_one (u : ι → F2) : rwt u ≤ 1 :=
  div_le_one_of_le₀ (Nat.cast_le.2 hammingNorm_le_card_fintype) (Nat.cast_nonneg _)

theorem hammingNorm_eq_rwt_mul {N : ℕ} (u : Word N) : hammingNorm u = rwt u * N := by
  rcases N.eq_zero_or_pos with rfl | pos
  · simp [Subsingleton.elim u 0]
  · rw [rwt, Fintype.card_fin, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 pos.ne')]

theorem hammingDist_eq_rwt_mul {N : ℕ} (y c : Word N) : hammingDist y c = rwt (y + c) * N := by
  rw [hammingDist_eq_hammingNorm_sub, ← hammingNorm_eq_rwt_mul, ZModModule.sub_eq_add]

theorem Instance.dim_code (I : Instance) : I.code.dim = I.k :=
  (linearIndependent_iff_card_eq_finrank_span.1 I.independent).symm.trans (Fintype.card_fin _)

omit [Fintype ι] [Fintype κ] in
theorem map_ofGenerator (σ : (ι → F2) →ₗ[F2] κ → F2) (G : Matrix μ ι F2) :
    (ofGenerator G).map σ = ofGenerator (.of fun j => σ (G j)) := by
  rw [ofGenerator, Submodule.map_span, ← Set.range_comp]
  rfl

omit [Fintype ι] [Fintype κ] in
theorem ofGenerator_fromRows (G : Matrix κ ι F2) (H : Matrix μ ι F2) :
    ofGenerator (fromRows G H) = ofGenerator G ⊔ ofGenerator H :=
  (congrArg (Submodule.span F2) (Set.Sum.elim_range (fun j => G j) fun j => H j)).trans (Submodule.span_union ..)

variable {Q : QuadraticSystem} {C : LinearCode F2 ι} {y : ι → F2} {light light' : ℝ} {heavy heavy' : Set ℝ}

/-- Any linear map that keeps light words light and heavy words heavy may be applied to the code and the word. -/
theorem Reflects.map (h : Reflects Q C y light heavy) (σ : (ι → F2) →ₗ[F2] κ → F2)
    (keepsLight : ∀ u, rwt u ≤ light → rwt (σ u) ≤ light') (keepsHeavy : ∀ u, rwt u ∈ heavy → rwt (σ u) ∈ heavy') :
    Reflects Q (C.map σ) (σ y) light' heavy' where
  close some := let ⟨c, hc, near⟩ := h.close some; ⟨σ c, ⟨c, hc, rfl⟩, σ.map_add y c ▸ keepsLight _ near⟩
  distance unique := by
    rintro _ ⟨c, hc, rfl⟩ ne
    exact keepsHeavy c (h.distance unique c hc fun zero => ne (zero ▸ σ.map_zero))
  alone unique := by
    rintro _ ⟨⟨c, hc, rfl⟩, out⟩ _ ⟨⟨c', hc', rfl⟩, out'⟩
    rw [← σ.map_add] at out out'
    exact congrArg σ (h.alone unique ⟨hc, mt (keepsHeavy _) out⟩ ⟨hc', mt (keepsHeavy _) out'⟩)
  far none := by
    rintro _ ⟨c, hc, rfl⟩
    exact σ.map_add y c ▸ keepsHeavy _ (h.far none c hc)

theorem Reflects.mono (h : Reflects Q C y light heavy) (le : light ≤ light') (sub : heavy ⊆ heavy') :
    Reflects Q C y light' heavy' := by
  simpa using h.map LinearMap.id (fun _ hu => hu.trans le) fun _ hu => sub hu

end

/-- Gaussian elimination gives a parity-check matrix. -/
theorem ofParityCheck_kernelProjection {k N : ℕ} (G : Matrix (Fin k) (Fin N) F2) :
    ofParityCheck (kernelProjection G)ᵀ = ofGenerator G := by
  rw [← dual_ofGenerator, ← dual_ofParityCheck G]
  congr 1
  refine le_antisymm (ofGenerator_le.2 fun s => ?_) fun t ht => ?_
  · exact funext fun row => congrFun₂ (mul_kernelProjection G) row s
  · exact mem_ofGenerator.2 ⟨t, (vecMul_transpose ..).trans (kernelProjection_mulVec _ ht)⟩

/-- If the minimum distance is at least `d`, then fewer than `d` columns of a parity-check matrix are independent. -/
theorem independent_columns {r n d : ℕ} {H : Matrix (Fin r) (Fin n) F2} (far : (ofParityCheck H).DistanceAtLeast d)
    (S : Finset (Fin n)) (few : S.card < d) : LinearIndependent F2 fun j : S => Hᵀ j := by
  classical
  refine Fintype.linearIndependent_iff.2 fun g zero j => ?_
  let x : Word n := fun i => if h : i ∈ S then g ⟨i, h⟩ else 0
  have check : H *ᵥ x = 0 := by
    rw [← zero, mulVec_eq_sum, ← Finset.sum_subset S.subset_univ (fun i _ hi => by simp [x, hi]), ← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun i _ => by simp [x]
  have light : hammingNorm x ≤ S.card := Finset.card_le_card fun i hi => by
    by_contra out
    simp [x, out] at hi
  have : x = 0 := not_not.1 fun nonzero => (light.trans_lt few).not_ge (by exact_mod_cast far x check nonzero)
  simpa [x] using congrFun this j

variable {α : Type} {e : α → Complexity.Tree} {ι κ : α → Type} [∀ a, Coded (ι a)] [∀ a, Fintype (ι a)] [∀ a, Coded (κ a)]
  [∀ a, Fintype (κ a)]

@[ptime] theorem ptime_generator {I : α → Instance} (h : PTime e I) : PTime e fun a => (I a).G := (PTree.snd h).snd.fst

/-- Gaussian elimination selects a basis from the rows of a matrix. -/
theorem exists_basis {N : α → ℕ} {A : ∀ a, Matrix (κ a) (Fin (N a)) F2} (hA : PTime e A) :
    ∃ (k : α → ℕ) (G : ∀ a, Matrix (Fin (k a)) (Fin (N a)) F2), PTime e k ∧ PTime e G ∧
      (∀ a, LinearIndependent F2 fun i => G a i) ∧ ∀ a, ofGenerator (G a) = ofGenerator (A a) := by
  classical
  obtain ⟨s, hs, basis⟩ := PTime.exists_independent_spanning (K := fun _ => F2) (.const F2) hA.rows
  obtain ⟨φ, -, hφ⟩ := (Listed.coeFinset hs).exists_equivFin
  obtain ⟨row, hrow, eq⟩ : ∃ row : ∀ a, Fin (Fintype.card {j // j ∈ s a}) → {j // j ∈ s a},
    PTime e row ∧ ∀ a, row a = (φ a).symm := ⟨_, hφ, fun _ => rfl⟩
  clear hφ
  have := hA.rows.listed
  refine ⟨_, fun a => .of fun i => A a (row a i), .fintypeCard (.coeFinset hs), by polytime, fun a => ?_, fun a => ?_⟩
  · exact (basis a).1.comp (row a) (eq a ▸ (φ a).symm.injective)
  · rw [ofGenerator, ofGenerator, ← (basis a).2]
    refine congrArg (Submodule.span F2) (Set.ext fun v => ⟨?_, ?_⟩)
    · exact fun ⟨i, hi⟩ => ⟨_, (row a i).2, hi⟩
    · exact fun ⟨j, hj, hv⟩ => ⟨φ a ⟨j, hj⟩, show A a (row a _) = v by rwa [eq, Equiv.symm_apply_apply]⟩

/-- To output a code, it is enough to compute words that span it, with any set of positions. -/
theorem exists_instance {A : ∀ a, Matrix (κ a) (ι a) F2} {y : ∀ a, ι a → F2} (hA : PTime e A) (hy : PTime e y) :
    ∃ I : α → Instance, PTime e I ∧ ∀ a, (I a).N = Fintype.card (ι a) ∧ (I a).k ≤ Fintype.card (κ a) ∧
      ∀ {Q light heavy}, Reflects Q (ofGenerator (A a)) (y a) light heavy → Reflects Q (I a).code (I a).y light heavy := by
  have hι := hy.listed
  have hκ := hA.rows.listed
  obtain ⟨place, hplace⟩ : ∃ place : ∀ a, Fin (Fintype.card (ι a)) ≃ ι a, PTime e place :=
    let ⟨φ, _, hφ⟩ := hι.exists_equivFin; ⟨fun a => (φ a).symm, .equiv hφ⟩
  obtain ⟨k, G, hk, hG, independent, spans⟩ :=
    exists_basis (e := e) (A := fun a => .of fun j i => A a j (place a i)) (by polytime)
  let I (a : α) : Instance := ⟨_, k a, G a, independent a, fun i => y a (place a i)⟩
  refine ⟨I, by polytime, fun a => ⟨rfl, ?_, fun h => ?_⟩⟩
  · rw [← (I a).dim_code, show (I a).code = _ from spans a]
    exact dim_ofGenerator_le _
  · have same (u : ι a → F2) : rwt (LinearMap.funLeft F2 F2 (place a) u) = rwt u := by
      rw [rwt, rwt, Fintype.card_fin, ← hammingNorm_comp_equiv (place a) u]
      rfl
    have := h.map (LinearMap.funLeft F2 F2 (place a)) (fun u hu => (same u).trans_le hu) fun u hu => (same u).symm ▸ hu
    rw [map_ofGenerator] at this
    rw [show (I a).code = _ from spans a]
    exact this

end DecodingHard
