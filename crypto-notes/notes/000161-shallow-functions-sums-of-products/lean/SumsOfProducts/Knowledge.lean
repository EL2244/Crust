import SumsOfProducts.Definitions
import Shared.Algebra.SubmoduleProduct

/-!
# Spaces of functions (Section 7.1)

The proof describes what a player knows by a space of functions on the set `Ω` of inputs. A player who sees the members
of `𝒜` knows the functions in `𝒟 𝒜`. A function lies in a sum `⨆ v, 𝒟 (𝒜 v)` of such spaces when the players hold shares
of it.
-/

noncomputable section

namespace SumsOfProducts

open Submodule

/-- A space of functions on `Ω`. -/
abbrev Space (Ω : Type) := Submodule 𝔽₂ (Ω → 𝔽₂)

variable {Ω : Type} {ι κ : Type*} {𝒜 ℬ S S' : Set (Ω → 𝔽₂)} {f g : Ω → 𝔽₂} {V : Space Ω}

/-! ## Bits -/

theorem bit_cases : ∀ b : 𝔽₂, b = 0 ∨ b = 1 := by decide

theorem bit_mul_self : ∀ b : 𝔽₂, b * b = b := by decide

theorem mul_self (f : Ω → 𝔽₂) : f * f = f := funext fun _ => bit_mul_self _

theorem mul_prod_eq_prod_insert [DecidableEq ι] (x : ι → Ω → 𝔽₂) (i : ι) (T : Finset ι) :
    x i * ∏ j ∈ T, x j = ∏ j ∈ insert i T, x j := by
  by_cases hi : i ∈ T
  · rw [Finset.insert_eq_of_mem hi, ← Finset.mul_prod_erase T x hi, ← mul_assoc, mul_self]
  · rw [Finset.prod_insert hi]

/-- A member of a sum of spaces has a share in each. -/
theorem mem_iSup_iff_shares {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [Fintype ι]
    {U : ι → Submodule R M} {x : M} : x ∈ ⨆ i, U i ↔ ∃ share : ι → M, (∀ i, share i ∈ U i) ∧ ∑ i, share i = x := by
  refine ⟨fun h => ?_, fun ⟨share, mem, sum⟩ => sum ▸ sum_mem_iSup mem⟩
  obtain ⟨share, sum⟩ := (mem_iSup_finset_iff_exists_sum (s := .univ) U x).1 (by simpa using h)
  exact ⟨fun i => share i, fun i => (share i).2, sum⟩

/-! ## Polynomials of low degree -/

theorem one_mem_affine : 1 ∈ affine S := subset_span (Set.mem_insert _ _)

theorem subset_affine : S ⊆ affine S := fun _ h => subset_span (Set.mem_insert_of_mem _ h)

theorem affine_le : affine S ≤ V ↔ 1 ∈ V ∧ S ⊆ V := span_le.trans Set.insert_subset_iff

@[gcongr] theorem affine_mono (h : S ⊆ S') : affine S ≤ affine S' := affine_le.2 ⟨one_mem_affine, h.trans subset_affine⟩

/-- The polynomials of degree at most `d` in the members of `S`. -/
def polys (d : ℕ) (S : Set (Ω → 𝔽₂)) : Space Ω := affine S ^ d

variable {d d' : ℕ}

theorem polys_one : polys 1 S = affine S := pow_one _

theorem polys_add : polys (d + d') S = polys d S * polys d' S := pow_add _ _ _

theorem polys_le_polys (hd : d ≤ d') (h : S ⊆ affine S') : polys d S ≤ polys d' S' :=
  (pow_le_pow_left' (affine_le.2 ⟨one_mem_affine, h⟩) d).trans (pow_le_pow_right' (one_le.2 one_mem_affine) hd)

@[gcongr] theorem polys_mono (hd : d ≤ d') (h : S ⊆ S') : polys d S ≤ polys d' S' :=
  polys_le_polys hd (h.trans subset_affine)

theorem one_mem_polys : 1 ∈ polys d S := one_pow (M := Ω → 𝔽₂) d ▸ pow_mem_pow _ one_mem_affine d

theorem subset_polys (hd : 0 < d) : S ⊆ polys d S := fun _ h =>
  polys_mono hd le_rfl (polys_one (S := S) ▸ subset_affine h)

theorem mul_mem_polys (hf : f ∈ polys d S) (hg : g ∈ polys d' S) : f * g ∈ polys (d + d') S :=
  polys_add (S := S) ▸ mul_mem_mul hf hg

theorem prod_mem_polys {T : Finset ι} {x : ι → Ω → 𝔽₂} (hT : T.card ≤ d) (h : ∀ i ∈ T, x i ∈ affine S) :
    ∏ i ∈ T, x i ∈ polys d S :=
  polys_mono hT le_rfl (by simpa only [Finset.prod_const, polys] using prod_mem_prod h)

/-- The polynomials are spanned by the monomials without repeated factors. -/
theorem polys_range_le {x : ι → Ω → 𝔽₂} (h : ∀ T : Finset ι, T.card ≤ d → ∏ i ∈ T, x i ∈ V) :
    polys d (Set.range x) ≤ V := by
  classical
  suffices polys d (Set.range x) ≤ span 𝔽₂ {f | ∃ T : Finset ι, T.card ≤ d ∧ ∏ i ∈ T, x i = f} from
    this.trans (span_le.2 fun _ ⟨T, hT, e⟩ => e ▸ h T hT)
  clear h
  induction d with
  | zero => exact (pow_zero _).trans_le (one_le.2 (subset_span ⟨∅, by simp⟩))
  | succ d ih =>
    rw [polys_add, polys_one]
    refine (mul_le_mul' ih le_rfl).trans (span_mul_span_le.2 ?_)
    rintro _ ⟨T, hT, rfl⟩ _ (rfl | ⟨i, rfl⟩)
    · exact subset_span ⟨T, by omega, (mul_one _).symm⟩
    · exact subset_span ⟨insert i T, (Finset.card_insert_le _ _).trans (by omega),
        by rw [mul_comm, mul_prod_eq_prod_insert]⟩

/-! ## What a player knows -/

/-- The functions that are determined by the values of the members of `𝒜`. -/
def determined (𝒜 : Set (Ω → 𝔽₂)) : Space Ω where
  carrier := {f | ∀ ω ω', (∀ g ∈ 𝒜, g ω = g ω') → f ω = f ω'}
  zero_mem' _ _ _ := rfl
  add_mem' hf hg ω ω' h := congrArg₂ (· + ·) (hf ω ω' h) (hg ω ω' h)
  smul_mem' c _ hf ω ω' h := congrArg (c * ·) (hf ω ω' h)

@[inherit_doc] scoped notation "𝒟" => determined

theorem subset_determined : 𝒜 ⊆ 𝒟 𝒜 := fun f hf _ _ h => h f hf

theorem determined_le (h : 𝒜 ⊆ 𝒟 ℬ) : 𝒟 𝒜 ≤ 𝒟 ℬ := fun _ hf ω ω' same => hf ω ω' fun _ hg => h hg ω ω' same

@[gcongr] theorem determined_mono (h : 𝒜 ⊆ ℬ) : 𝒟 𝒜 ≤ 𝒟 ℬ := determined_le (h.trans subset_determined)

theorem one_mem_determined : 1 ∈ 𝒟 𝒜 := fun _ _ _ => rfl

theorem mul_mem_determined (hf : f ∈ 𝒟 𝒜) (hg : g ∈ 𝒟 𝒜) : f * g ∈ 𝒟 𝒜 :=
  fun ω ω' h => congrArg₂ (· * ·) (hf ω ω' h) (hg ω ω' h)

theorem prod_mem_determined {T : Finset ι} {x : ι → Ω → 𝔽₂} (h : ∀ i ∈ T, x i ∈ 𝒟 𝒜) : ∏ i ∈ T, x i ∈ 𝒟 𝒜 :=
  Finset.prod_induction x (· ∈ 𝒟 𝒜) (fun _ _ => mul_mem_determined) one_mem_determined h

/-- A function of known bits is known. -/
theorem comp_mem_determined (φ : (ι → 𝔽₂) → 𝔽₂) {x : ι → Ω → 𝔽₂} (h : ∀ i, x i ∈ 𝒟 𝒜) :
    (fun ω => φ fun i => x i ω) ∈ 𝒟 𝒜 :=
  fun ω ω' same => congrArg φ (funext fun i => h i ω ω' same)

theorem exists_comp_of_mem_determined {x : ι → Ω → 𝔽₂} (h : f ∈ 𝒟 (Set.range x)) :
    ∃ φ : (ι → 𝔽₂) → 𝔽₂, ∀ ω, f ω = φ fun i => x i ω := by
  have factors : f.FactorsThrough fun ω i => x i ω := fun ω ω' same => h ω ω' (Set.forall_mem_range.2 (congrFun same))
  exact ((Function.factorsThrough_iff f).1 factors).imp fun _ => congrFun

theorem affine_le_determined : affine 𝒜 ≤ 𝒟 𝒜 := affine_le.2 ⟨one_mem_determined, subset_determined⟩

theorem mul_le_determined {U U' : Space Ω} (h : U ≤ 𝒟 𝒜) (h' : U' ≤ 𝒟 𝒜) : U * U' ≤ 𝒟 𝒜 :=
  mul_le.2 fun _ hf _ hg => mul_mem_determined (h hf) (h' hg)

theorem polys_le_determined : polys d 𝒜 ≤ 𝒟 𝒜 := by
  induction d with
  | zero => exact (pow_zero _).trans_le (one_le.2 one_mem_determined)
  | succ d ih => rw [polys_add, polys_one]; exact mul_le_determined ih affine_le_determined

/-- Every function of `N` bits is a polynomial of degree at most `N` in them. -/
theorem determined_range_le_polys [Fintype ι] (x : ι → Ω → 𝔽₂) :
    𝒟 (Set.range x) ≤ polys (Fintype.card ι) (Set.range x) := fun f hf => by
  classical
  obtain ⟨φ, hφ⟩ := exists_comp_of_mem_determined hf
  have test : ∀ a b : 𝔽₂, a + (b + 1) = if a = b then 1 else 0 := by decide
  have expand : f = ∑ a : ι → 𝔽₂, φ a • ∏ i, (x i + (a i + 1) • 1) := funext fun ω => by
    simp [test, Fintype.prod_boole, ← funext_iff, hφ]
  rw [expand]
  exact sum_mem fun a _ => smul_mem _ _ <| prod_mem_polys le_rfl fun i _ =>
    add_mem (subset_affine ⟨i, rfl⟩) (smul_mem _ _ one_mem_affine)

/-- The functions of some bits are spanned by the monomials in them. -/
theorem determined_range_le [Finite ι] {x : ι → Ω → 𝔽₂} (h : ∀ T : Finset ι, ∏ i ∈ T, x i ∈ V) : 𝒟 (Set.range x) ≤ V :=
  have := Fintype.ofFinite ι
  (determined_range_le_polys x).trans (polys_range_le fun T _ => h T)

variable [Finite Ω]

/-- What two players know together is spanned by the products of what each knows. -/
theorem determined_union (𝒜 ℬ : Set (Ω → 𝔽₂)) : 𝒟 (𝒜 ∪ ℬ) = 𝒟 𝒜 * 𝒟 ℬ := by
  classical
  refine le_antisymm ?_
    (mul_le_determined (determined_mono Set.subset_union_left) (determined_mono Set.subset_union_right))
  rw [← Subtype.range_coe (s := 𝒜 ∪ ℬ)]
  refine determined_range_le fun T => ?_
  rw [← Finset.prod_filter_mul_prod_filter_not T fun g => g.1 ∈ 𝒜]
  exact mul_mem_mul (prod_mem_determined fun g hg => subset_determined (Finset.mem_filter.1 hg).2)
    (prod_mem_determined fun g hg => subset_determined (g.2.resolve_left (Finset.mem_filter.1 hg).2))

theorem determined_iUnion_le [Fintype ι] (𝒜 : ι → Set (Ω → 𝔽₂)) : 𝒟 (⋃ i, 𝒜 i) ≤ ∏ i, 𝒟 (𝒜 i) := by
  classical
  choose owner howner using fun g : ⋃ i, 𝒜 i => Set.mem_iUnion.1 g.2
  rw [← Subtype.range_coe (s := ⋃ i, 𝒜 i)]
  refine determined_range_le fun T => ?_
  rw [← Finset.prod_fiberwise T owner]
  exact prod_mem_prod fun i _ => prod_mem_determined fun g hg =>
    subset_determined ((Finset.mem_filter.1 hg).2 ▸ howner g)

/-- If the functions of each `𝒜 i` are shared among some players, then the functions of all of them together are shared
among the tuples of these players. -/
theorem determined_iUnion_le_iSup [Fintype ι] [Finite κ] {𝒜 : ι → Set (Ω → 𝔽₂)} {ℬ : ι → κ → Set (Ω → 𝔽₂)}
    (h : ∀ i, 𝒟 (𝒜 i) ≤ ⨆ v, 𝒟 (ℬ i v)) : 𝒟 (⋃ i, 𝒜 i) ≤ ⨆ v : ι → κ, 𝒟 (⋃ i, ℬ i (v i)) := by
  refine (determined_iUnion_le 𝒜).trans ((Finset.prod_le_prod fun i _ => h i).trans ?_)
  rw [prod_iSup]
  exact iSup_mono fun v => Finset.prod_induction _ (· ≤ 𝒟 (⋃ i, ℬ i (v i))) (fun _ _ => mul_le_determined)
    (one_le.2 one_mem_determined) fun i _ => determined_mono (Set.subset_iUnion (fun i => ℬ i (v i)) i)

/-- Sharing persists when everyone learns `𝒦`. -/
theorem determined_union_le_iSup {ℬ : κ → Set (Ω → 𝔽₂)} (𝒦 : Set (Ω → 𝔽₂)) (h : 𝒟 𝒜 ≤ ⨆ v, 𝒟 (ℬ v)) :
    𝒟 (𝒦 ∪ 𝒜) ≤ ⨆ v, 𝒟 (𝒦 ∪ ℬ v) := by
  simp only [determined_union, ← mul_iSup]
  exact mul_le_mul' le_rfl h

end SumsOfProducts
