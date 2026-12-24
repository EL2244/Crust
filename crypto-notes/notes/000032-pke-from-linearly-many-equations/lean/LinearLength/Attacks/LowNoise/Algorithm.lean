import LinearLength.Attacks.LowNoise.Test
import LinearLength.Background.Computed
import LinearLength.Background.Field
import Shared.Complexity.PolyTime.Circuit.Netlist

/-!
# The test at low noise runs in polynomial time

Gaussian elimination over the large field finds parity checks for the code `𝒞`. The space `Z` consists of the
multipliers `β` for which `β y` passes them all. Written out in a basis of the large field, these are linear conditions
over `F`, so the dimension of `Z` is a difference of two ranks over `F`.
-/

noncomputable section

namespace LinearLength.LowNoise
open Complexity Matrix Module Submodule

universe u

variable {F K Ω : Type} [Field F] [Field K] [Field Ω] [Algebra F Ω] [Algebra K Ω]

/-! ## Generators and parity checks -/

/-- Generators of the local codes give generators of `𝒞`. -/
theorem code_eq_span {ι : Type} (H : Triples) (L : H.Unknown → ι → H.Edge → F) (c : H.Edge → Fin 3 → K) :
    code Ω H (fun v => span F (.range (L v))) c =
      span Ω (.range fun p : H.Unknown × ι => times Ω (column H c p.1) (L p.1 p.2)) := by
  refine le_antisymm (span_le.2 ?_) (span_le.2 ?_)
  · rintro _ ⟨v, l, mem, rfl⟩
    refine span_subset_span F Ω _ (span_mono ?_ (apply_mem_span_image_of_mem_span _ mem))
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨(v, i), rfl⟩
  · rintro _ ⟨⟨v, i⟩, rfl⟩
    exact times_column_mem (subset_span ⟨i, rfl⟩)

/-- A word lies in the span of the rows of a matrix exactly when it passes the parity checks that Gaussian elimination
finds. -/
theorem mem_span_rows_iff {ι E : Type} [Fintype ι] [Fintype E] [Coded ι] [Coded E] [DecidableEq ι] [DecidableEq E]
    (W : ι → E → Ω) (w : E → Ω) : w ∈ span Ω (.range W) ↔ w ᵥ* kernelProjection (.of W) = 0 := by
  refine (LinearCode.mem_ofGenerator (G := .of W)).trans ⟨?_, ?_⟩
  · rintro ⟨c, rfl⟩
    rw [vecMul_vecMul, mul_kernelProjection, vecMul_zero]
  · intro passes
    rw [kernelProjection, vecMul_sub, vecMul_one, sub_eq_zero, ← vecMul_vecMul] at passes
    exact ⟨_, passes.symm⟩

/-! ## Machines -/

variable [Finite F] [Finite K] [Finite Ω]

section Machines
variable [Coded F] [Coded K] {α : Type u} {e : α → Tree}

/-- The fields are fixed, so any operation on their elements can be looked up in a table. -/
theorem polyTime_table {X Y Z : Type} [Finite X] [Finite Y] [Coded X] [Coded Y] [Coded Z] (f : X → Y → Z) :
    PolyTime fun p : X × Y => f p.1 p.2 :=
  PTime.polyTime (.subst (f := fun _ (p : X × Y) => f p.1 p.2) (.of_finite f.uncurry) (PTree.self (e := enc)))

section Elimination
variable [Coded Ω] {ι κ E : α → Type} [∀ a, Coded (ι a)] [∀ a, Coded (κ a)] [∀ a, Coded (E a)] [∀ a, Fintype (ι a)]
  [∀ a, Fintype (κ a)] [∀ a, Fintype (E a)] {G : ∀ a, ι a → E a → F}

/-- The dimension of the kernel of a linear map on a code is the rank of the generators minus that of their images. -/
theorem ptime_finrank_inf_ker {φ : ∀ a, (E a → F) →ₗ[F] E a → Ω} (positions : Listed e E) (generators : PTime e G)
    (images : PTime e fun a i => φ a (G a i)) :
    PTime e fun a => finrank F ↥(span F (.range (G a)) ⊓ LinearMap.ker (φ a)) := by
  -- The map `φ'` is `φ`, with its values written out in the basis `b`.
  let b := finBasis F Ω
  let φ' (a : α) : (E a → F) →ₗ[F] E a × Fin (finrank F Ω) → F := .pi fun p => b.coord p.2 ∘ₗ .proj p.1 ∘ₗ φ a
  have same_kernel (a : α) : LinearMap.ker (φ' a) = LinearMap.ker (φ a) := by
    ext β
    simp [φ', funext_iff, b.ext_elem_iff]
  have write_out {X : ∀ a, ι a → E a → Ω} (given : PTime e X) :
      PTime e fun a i (p : E a × Fin (finrank F Ω)) => b.coord p.2 (X a i p.1) := by
    have rows := given.listed
    polytime [polyTime_table fun t x => b.coord t x]
  have rank_before := generators.finrankSpan (.const F)
  have rank_after := (write_out images).finrankSpan (.const F)
  refine (rank_before.subNat rank_after).congr fun a => ?_
  have rank_nullity := finrank_map_add_finrank_inf_ker (φ' a) (span F (.range (G a)))
  rw [map_span, ← Set.range_comp, same_kernel] at rank_nullity
  exact Nat.eq_sub_of_add_eq' rank_nullity

/-- The dimension of `Z` is computed from the word `y` and from generators of the two codes. -/
theorem ptime_dim_locators {W : ∀ a, κ a → E a → Ω} {y : ∀ a, E a → K} (multipliers : PTime e G) (code : PTime e W)
    (word : PTime e y) : PTime e fun a => (locators (span F (.range (G a))) (span Ω (.range (W a))) (y a)).dim := by
  classical
  let syndrome (a : α) : (E a → F) →ₗ[F] E a → Ω :=
    (vecMulLinear (kernelProjection (.of (W a)))).restrictScalars F ∘ₗ times Ω (y a)
  have syndromes : PTime e fun a i => syndrome a (G a i) := by
    have rows := multipliers.listed
    have positions := word.listed
    show PTime e fun a i => (fun j => G a i j • algebraMap K Ω (y a j)) ᵥ* kernelProjection (.of (W a))
    polytime [polyTime_table fun (x : F) (y : K) => x • algebraMap K Ω y]
  refine (ptime_finrank_inf_ker word.listed multipliers syndromes).congr fun a => congrArg LinearCode.dim ?_
  ext β
  exact and_congr_right' (mem_span_rows_iff (W a) _)

end Elimination

variable (Ω) in
/-- **The test takes polynomial time,** given the triples, generators of the codes, and the equations. -/
theorem pdec_accepts (τ : ℚ) {H : α → Triples} [∀ a, Coded (H a).Edge] [∀ a, Coded (H a).Unknown]
    {T : ∀ a, (H a).Edge → (H a).Edge → F} {L : ∀ a, (H a).Unknown → (H a).Edge → (H a).Edge → F}
    {y : ∀ a, (H a).Edge → Equation K} (unknowns : Listed e fun a => (H a).Unknown)
    (triples : PTime e fun a => (H a).unknown) (multipliers : PTime e T) (local_codes : PTime e L)
    (equations : PTime e y) :
    PDec e fun a => Accepts Ω (H a) (span F (.range (T a))) (fun v => span F (.range (L a v))) τ (y a) := by
  let _ := Coded.ofFinite Ω
  have edges := triples.listed
  have code : PTime e fun a (p : (H a).Unknown × (H a).Edge) =>
      times Ω (column (H a) (fun j => (y a j).1) p.1) (L a p.1 p.2) := by
    show PTime e fun a (p : (H a).Unknown × (H a).Edge) j =>
      L a p.1 p.2 j • algebraMap K Ω (column (H a) (fun j => (y a j).1) p.1 j)
    polytime [polyTime_table fun (x : F) (y : K) => x • algebraMap K Ω y]
  have compare {d : α → ℕ} (given : PTime e d) : PDec e fun a => (τ : ℝ) * (H a).M ≤ d a :=
    PDec.congr (p := fun a => τ * Fintype.card (H a).Edge ≤ d a) (by polytime) fun a => by
      rw [Hypergraph.M]; norm_cast
  simp only [Accepts, code_eq_span]
  exact compare (ptime_dim_locators multipliers code (by polytime))

variable (F K Ω) in
/-- The inputs that the machine accepts. It first checks that each triple consists of distinct unknowns. -/
def accepted (τ : ℚ) : Set (TestInput F K) := {⟨M, N, unknown, T, L, y⟩ | ∃ distinct,
  Accepts Ω { Edge := Fin M, Unknown := Fin N, unknown, distinct } (.ofGenerator T) (fun v => .ofGenerator (L v)) τ y}

theorem polyDecidable_accepted (τ : ℚ) : PolyDecidable (accepted F K Ω τ) := by
  have length : PTime enc fun I : TestInput F K => I.1 := PTree.self.fst
  refine PDec.polyDecidable (.dand ?_ (pdec_accepts Ω τ ?_ ?_ ?_ ?_ ?_))
  all_goals polytime

end Machines

/-! ## Circuits -/

variable (F) in
/-- What is built into a circuit: the triples and the codes. -/
structure Advice where
  H : Triples
  T : LinearCode F H.Edge
  L : H.Unknown → LinearCode F H.Edge
  few_unknowns : Fintype.card H.Unknown ≤ H.M

variable (F Ω) in
/-- **The test has circuits of polynomial size.** -/
theorem exists_circuit (n : ℕ) [Algebra (GF n) Ω] (τ : ℚ) :
    ∃ c : ℕ, ∀ a : Advice F, ∃ test : (a.H.Edge → Equation (GF n)) → F2,
      HasCirc test ((a.H.M + 2) ^ c) ∧ (test · = 1) = Accepts Ω a.H a.T a.L τ := by
  classical
  let _ := Coded.ofFinite F
  -- The advice `e₁` holds the triples and the multipliers, and `e₂` adds the local codes. Both have polynomial length.
  have few_edges : PBound (fun a : Advice F => enc a.H.M) fun a => a.H.M := PTime.pbound PTree.self
  obtain ⟨_, _, e₁, -, short₁, computed⟩ :=
    exists_computed_from_advice Advice.H Advice.T few_edges (few_edges.of_le Advice.few_unknowns)
  have edges := computed.edges
  have unknowns := computed.unknowns
  choose L local_spans using fun (a : Advice F) v => exists_generators (a.L v)
  obtain ⟨e₂, includes, short₂, local_codes⟩ := exists_advised (Bounded.psize (e := e₁) (by ptime) L)
  obtain ⟨unknowns, triples, T, multipliers, spans⟩ := computed.pull (fun a => a) includes
  -- With this advice, a machine runs the test, and a circuit simulates the machine.
  have machine := pdec_accepts Ω τ (e := ext e₂ fun a => a.H.Edge → Equation (GF n))
    (unknowns.pull _ ptree_ext) triples.weaken multipliers.weaken local_codes.weaken .var
  simp only [spans, local_spans] at machine
  obtain ⟨size, polynomial, circuits⟩ :=
    machine.hasCirc (p := fun a : Advice F => Accepts Ω a.H a.T a.L τ) (.arrow triples.listed (.const _))
  obtain ⟨c, small⟩ := exists_le_pow_of_pbound ((polynomial.pull_of_size id short₂).pull_of_size id short₁)
  exact ⟨c, fun a => ⟨_, (hasCirc_decide.1 (circuits a)).mono (small a), by simp⟩⟩

end LinearLength.LowNoise
