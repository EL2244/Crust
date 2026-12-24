import WorstCaseEquivalence.Background.Actions
import WorstCaseEquivalence.Background.PolyTime
import Shared.LinearAlgebra.Subspaces

/-!
# Computing with subspaces

A subspace is written as its reduced echelon form. So subspaces are data like any other, and "the intersection can be computed in
polynomial time" is a statement about the intersection itself.
-/

noncomputable section
namespace WorstCaseEquivalence
open Complexity Equiv Matrix

section Code
variable {F ι : Type} [Field F] [Fintype ι] [Coded ι]

/-- The canonical generator matrix of a subspace. Its rows span the subspace. -/
def generatorMatrix (D : Submodule F (ι → F)) : Matrix ι ι F := letI := codeOrder ι; echelon D

theorem span_generatorMatrix (D : Submodule F (ι → F)) : Submodule.span F (Set.range fun i => generatorMatrix D i) = D :=
  letI := codeOrder ι; span_echelon D

instance [Coded F] : Coded (Submodule F (ι → F)) :=
  ⟨fun D => enc (generatorMatrix D), enc_injective.comp (letI := codeOrder ι; echelon_injective)⟩

theorem generatorMatrix_mem (D : Submodule F (ι → F)) (i : ι) : generatorMatrix D i ∈ D := letI := codeOrder ι; echelon_mem D i

/-- A linear property holds on a subspace if it holds on the generators. -/
theorem le_iff_generatorMatrix {D V : Submodule F (ι → F)} : D ≤ V ↔ ∀ i, generatorMatrix D i ∈ V :=
  ⟨fun h i => h (generatorMatrix_mem D i),
    fun h => (span_generatorMatrix D).ge.trans (Submodule.span_le.2 (Set.range_subset_iff.2 h))⟩

/-- The generators of the dual are parity checks. -/
theorem mem_iff_parityChecks {D : Submodule F (ι → F)} {x : ι → F} : x ∈ D ↔ ∀ i, generatorMatrix D.perp i ⬝ᵥ x = 0 := by
  conv_lhs => rw [← D.perp_perp, ← span_generatorMatrix D.perp, Submodule.mem_perp_span, Set.forall_mem_range]

end Code

variable {α : Type} {e : α → Tree} {F ι κ : α → Type} [∀ a, Field (F a)] [∀ a, Coded (F a)] [∀ a, Fintype (ι a)]
  [∀ a, Coded (ι a)] [∀ a, Fintype (κ a)] [∀ a, Coded (κ a)] {D D' : ∀ a, Submodule (F a) (ι a → F a)}

/-! ## Subspaces given by generators -/

@[ptime] theorem ptime_generatorMatrix (hD : PTime e D) : PTime e fun a => generatorMatrix (D a) := hD

@[ptime] theorem ptime_generator {i : ∀ a, ι a} (hD : PTime e D) (hi : PTime e i) :
    PTime e fun a => generatorMatrix (D a) (i a) := .app _ _ (ptime_generatorMatrix hD).rows hi

@[ptime] theorem ptime_generator_entry {i j : ∀ a, ι a} (hD : PTime e D) (hi : PTime e i) (hj : PTime e j) :
    PTime e fun a => generatorMatrix (D a) (i a) (j a) := .app _ _ (ptime_generator hD hi) hj

theorem listed_of_subspace (hD : PTime e D) : Listed e ι := (ptime_generatorMatrix hD).rows.listed

@[ptime] theorem bounded_subspaces (hF : PField e F) (hι : Listed e ι) : Bounded e fun a => Submodule (F a) (ι a → F a) :=
  (Bounded.matrix hι hι hF.add.bounded).of_codes (fun _ => generatorMatrix) fun _ _ => rfl

@[ptime] theorem ptime_span {v : ∀ a, κ a → ι a → F a} (hF : PField e F) (hι : Listed e ι) (hv : PTime e v) :
    PTime e fun a => Submodule.span (F a) (Set.range (v a)) :=
  let _ (a) := codeOrder (ι a)
  PTime.echelon hF hι (PDec.enc_le .var PTime.var.weaken) hv

@[ptime] theorem ptime_bot (hF : PField e F) (hι : Listed e ι) : PTime e fun a => (⊥ : Submodule (F a) (ι a → F a)) :=
  have := hF.add
  (ptime_span (v := fun a (_ : ι a) => 0) hF hι (by polytime)).congr fun _ => (Submodule.span_eq_bot.2 (by simp)).symm

@[ptime] theorem pdec_mem_subspace {x : ∀ a, ι a → F a} (hF : PField e F) (hx : PTime e x) (hD : PTime e D) :
    PDec e fun a => x a ∈ D a :=
  (PDec.memSpan hF (ptime_generatorMatrix hD).rows hx).congr fun a => SetLike.ext_iff.1 (span_generatorMatrix (D a)).symm _

@[ptime] theorem ptime_finrank (hF : PField e F) (hD : PTime e D) : PTime e fun a => Module.finrank (F a) (D a) :=
  (PTime.finrankSpan hF (ptime_generatorMatrix hD).rows).congr fun a =>
    congrArg (fun V : Submodule (F a) _ => Module.finrank (F a) V) (span_generatorMatrix (D a)).symm

theorem ptime_map {f : ∀ a, (ι a → F a) →ₗ[F a] κ a → F a} (hF : PField e F) (hκ : Listed e κ)
    (hf : PTime (ext e fun a => ι a → F a) fun p => f p.1 p.2) (hD : PTime e D) : PTime e fun a => (D a).map (f a) := by
  have images : PTime e fun a i => f a (generatorMatrix (D a) i) :=
    .lam (listed_of_subspace hD) (hf.substAlong (f := fun a x => f a x) _ ptree_ext (ptime_generatorMatrix hD).rows.unlam)
  refine (ptime_span hF hκ images).congr fun a => ?_
  conv_lhs => rw [← span_generatorMatrix (D a), Submodule.map_span, ← Set.range_comp]
  rfl

@[ptime] theorem ptime_map_mulVecLin {M : ∀ a, Matrix (κ a) (ι a) (F a)} (hF : PField e F) (hM : PTime e M) (hD : PTime e D) :
    PTime e fun a => (D a).map (M a).mulVecLin :=
  ptime_map hF hM.rows.listed (PTime.mulVec (hF.add.pull _ ptree_ext) (hF.mul.pull _ ptree_ext) hM.weaken .var) hD

/-! ## Subspaces given by equations -/

@[ptime] theorem ptime_perp (hF : PField e F) (hD : PTime e D) : PTime e fun a => (D a).perp := by
  classical
  have hι := listed_of_subspace hD
  refine (ptime_span hF hι ((PTime.kernelProjection hF hι (ptime_generatorMatrix hD)).transpose hι).rows).congr fun a => ?_
  have ker : (D a).perp = LinearMap.ker (generatorMatrix (D a)).mulVecLin :=
    (congrArg _ (span_generatorMatrix (D a)).symm).trans (Submodule.perp_span_rows _)
  refine Eq.trans ?_ (range_mulVecLin (kernelProjection (generatorMatrix (D a))))
  rw [ker]
  refine le_antisymm (fun x hx => ⟨x, kernelProjection_mulVec _ hx⟩) ?_
  rintro _ ⟨x, rfl⟩
  simp [mulVec_mulVec, mul_kernelProjection]

/-- The solutions of a system of homogeneous linear equations. -/
theorem ptime_solutions (equation : ∀ a, κ a → (ι a → F a) →ₗ[F a] F a) (hF : PField e F) (hι : Listed e ι) (hκ : Listed e κ)
    (h : PTime (ext e fun a => κ a × (ι a → F a)) fun p => equation p.1 p.2.1 p.2.2)
    (mem : ∀ a x, x ∈ D a ↔ ∀ j, equation a j x = 0) : PTime e D := by
  classical
  have ⟨_, _, _, _⟩ := hF
  have rows : PTime e fun a j i => equation a j (Pi.single i 1) :=
    .lam hκ (.lam (hι.pull _ ptree_ext)
      (h.substAlong (f := fun a (p : κ a × _) => equation a p.1 p.2) (fun p : Σ p : Σ a, κ a, ι p.1 => p.1.1) PTree.self.fst.fst
        (i := fun p => (p.1.2, Pi.single p.2 1)) (by polytime)))
  refine (ptime_perp hF (ptime_span hF hι rows)).congr fun a => Submodule.ext fun x => ?_
  rw [mem, Submodule.mem_perp_span, Set.forall_mem_range]
  refine forall_congr' fun j => Eq.congr_left ?_
  conv_lhs => rw [pi_eq_sum_univ' x]
  simp only [map_sum, map_smul, dotProduct, smul_eq_mul, mul_comm]

/-- The vectors that each of some linear maps sends into a given subspace. -/
theorem ptime_constrained {μ : α → Type} [∀ a, Fintype (μ a)] [∀ a, Coded (μ a)] (f : ∀ a, κ a → (ι a → F a) →ₗ[F a] μ a → F a)
    (V : ∀ a, κ a → Submodule (F a) (μ a → F a)) (hF : PField e F) (hι : Listed e ι) (hκ : Listed e κ) (hμ : Listed e μ)
    (hf : PTime (ext e fun a => κ a × (ι a → F a)) fun p => f p.1 p.2.1 p.2.2) (hV : PTime e V)
    (mem : ∀ a x, x ∈ D a ↔ ∀ j, f a j x ∈ V a j) : PTime e D := by
  have ⟨_, _, _, _⟩ := hF
  refine ptime_solutions (κ := fun a => κ a × μ a)
    (fun a j => dotProductBilin (F a) (F a) (generatorMatrix (V a j.1).perp j.2) ∘ₗ f a j.1) hF hι (hκ.prod hμ) ?_ fun a x => ?_
  · exact PTime.dotProduct (x := fun p : Σ a, (κ a × μ a) × (ι a → F a) => generatorMatrix (V p.1 p.2.1.1).perp p.2.1.2)
      (by polytime) (by polytime) (by polytime)
      (hf.substAlong (f := fun a (p : κ a × _) => f a p.1 p.2) _ ptree_ext (PTime.var.fst.fst.pair PTime.var.snd))
  · rw [mem, Prod.forall]
    exact forall_congr' fun _ => mem_iff_parityChecks

theorem ptime_comap {f : ∀ a, (κ a → F a) →ₗ[F a] ι a → F a} (hF : PField e F) (hκ : Listed e κ)
    (hf : PTime (ext e fun a => κ a → F a) fun p => f p.1 p.2) (hD : PTime e D) : PTime e fun a => (D a).comap (f a) :=
  ptime_constrained (fun a (_ : Unit) => f a) (fun a _ => D a) hF hκ (.const _) (listed_of_subspace hD)
    (hf.substAlong (f := fun a x => f a x) _ ptree_ext PTime.var.snd) (by polytime) (by simp)

theorem ptime_iInf {V : ∀ a, κ a → Submodule (F a) (ι a → F a)} (hF : PField e F) (hι : Listed e ι) (hκ : Listed e κ)
    (hV : PTime (ext e κ) fun p => V p.1 p.2) : PTime e fun a => ⨅ j, V a j :=
  ptime_constrained (fun _ _ => LinearMap.id) V hF hι hκ hι PTime.var.snd (.lam hκ hV) (by simp)

@[ptime] theorem ptime_inf (hF : PField e F) (hD : PTime e D) (hD' : PTime e D') : PTime e fun a => D a ⊓ D' a :=
  have hι := listed_of_subspace hD
  ptime_constrained (fun _ _ => LinearMap.id) (fun a b => cond b (D' a) (D a)) hF hι (.const _) hι PTime.var.snd (by polytime)
    (by simp)

@[ptime] theorem ptime_ker_mulVecLin {M : ∀ a, Matrix (κ a) (ι a) (F a)} (hF : PField e F) (hι : Listed e ι) (hM : PTime e M) :
    PTime e fun a => LinearMap.ker (M a).mulVecLin :=
  (ptime_perp hF (ptime_span hF hι hM.rows)).congr fun a => (Submodule.perp_span_rows (M a)).symm

@[ptime] theorem ptime_smul_code {n : α → ℕ} {g : ∀ a, Perm (Fin (n a))} {C : ∀ a, LinearCode (F a) (Fin (n a))}
    (hF : PField e F) (hg : PTime e g) (hC : PTime e C) : PTime e fun a => g a • C a :=
  have hn := listed_of_subspace hC
  ptime_comap (f := fun a => LinearMap.funLeft (F a) (F a) (g a)) hF hn
    (show PTime (ext e fun a => Fin (n a) → F a) fun p i => p.2 (g p.1 i) by polytime) hC

end WorstCaseEquivalence
