import ProjectedQuotients.StaggeredBindingCompleteness
import ProjectedQuotients.ValuesAndFibres
import ProjectedQuotients.NonInteractiveMasks
import ProjectedQuotients.RejectedSampleCoins
/-!
# Statements: the staggered test
-/

section
open Polynomial Finset Module
open scoped Classical
namespace ProjQuotientTest
open PolyMultLevels (Pr Ex IsGenerator)
section
variable {B K W ι : Type} [Field B] [Fintype B] [Field K] [Algebra B K] [Fintype K] [Fintype W] [Fintype ι]
  (x : ι → B) (U : ι → W → B) {d n As r r₀ c' e' ρ₁ ρ₂ : ℕ} {ε' ε'' : ℝ} {low : Finset (ℕ × ℕ)} {cls : Finset Cls}

/-- **The staggered test**, with `ν₀ = min(ρ, max(0, Ā - e'))`. -/
theorem staggered_test_form (hn : Fintype.card ι ≤ n) (h2A : 2 * As ≤ n) (hA : d + 1 + r ≤ As) (he : max r 1 < finrank B K)
    (𝒜 : Finset K) (h𝒜 : ∀ ξ ∈ 𝒜, IsGenerator B ξ) (hc' : 2 ≤ c') (hρ : ρ₂ ≤ r + 1) (hs : Sorted d As r low cls)
    (h1 : 0 < ε') (h2 : 0 < ε'') :
    NamesStaggered d x U 𝒜 As r r₀ c' e'
      (epsStaggered (Fintype.card B) n d As r (finrank B K) ε' ε'' low cls #𝒜 ρ₁ (min (r + 1) (As - d - e')) ρ₂)
      (epsStaggeredA (Fintype.card B) n d As r (finrank B K) ε' ε'' low ρ₁ (min (r + 1) (As - d - e')) ρ₂)
      (epsStaggeredB (Fintype.card B) n r ε' low r₀ c') :=
  staggered_test hn (by omega) hA he h𝒜 hc' hρ (min_le_right _ _) hs h1 h2

/-- With `ξ` uniform in all of `K`, the chance of a non-generator is added. -/
theorem staggered_field {ε₁ ε₂ ε₃ : ℝ}
    (h : NamesStaggered d x U ({ξ | IsGenerator B ξ} : Finset K) As r r₀ c' e' ε₁ ε₂ ε₃) :
    NamesStaggered d x U (univ : Finset K) As r r₀ c' e'
      (ε₁ + 2 * Fintype.card B ^ (finrank B K / 2) / Fintype.card B ^ finrank B K) ε₂ ε₃ := h.field

/-- Cells exist for every admissible set of low types. -/
theorem cells_exist (h : ∀ t ∈ low, t.1 + t.2 ≤ r ∧ d + 1 + 2 * t.1 + t.2 ≤ As) : ∃ cls, Sorted d As r low cls :=
  cells_ex h
end
end ProjQuotientTest
end

section
open Polynomial Finset Module
open scoped Classical NNReal
namespace ProjQuotientTest
open PolyMultLevels (Pr Proto LastRound Split)
section
variable {B K W ι Out St Or Wit Qs : Type} [Field B] [Fintype B] [Field K] [Algebra B K] [Fintype K] [Fintype W]
  [Fintype ι] [Fintype Qs] {R' : Out → Type} [∀ o, AddCommGroup (R' o)] [∀ o, Module B (R' o)]
  [∀ o, Module B[X] (R' o)] [∀ o, IsScalarTower B B[X] (R' o)] [∀ o, Finite (R' o)] {Dom : Finset B}
  {d As r r₀ c' e' : ℕ} {x : Or → ι → B} {U : Or → ι → W → B} {𝒜 : Finset K} {E : Ends W R'}
  {π : 𝒜 × (W → K) → K → K → degreeLT B d → St → Proto Out} {ε₁ εγ₁ εγ₂ εq : ℝ≥0}
  {Rd : Vec B W → Option Wit} {Rel : St → Wit → Prop} {pts : Qs → Set Dom}

/-- **The compiler for the staggered test**: the compiled IOP with the extra round; all of `g₁` precedes the coins of `Π`. -/
theorem staggered_compiled (h1 : ∀ a, NamesStaggered d (x a) (U a) 𝒜 As r r₀ c' e' ε₁ εγ₁ εγ₂)
    (hgap : ∀ o', Gap B (R' o') c') (hdim : ∀ o', finrank B (R' o') ≤ e')
    (hπ : ∀ o v γ₀ g₁ st, SoundFF d r₀ E Rd (Rel st) (π o v γ₀ g₁ st)) (hq : LastRound pts (As - 1) εq) :
    ((commitStaggered d x U 𝒜 E π ε₁ εγ₁ εγ₂).bind (points As Rd εq pts)).Knowledge Rel ∧
      (commitStaggered d x U 𝒜 E π ε₁ εγ₁ εγ₂).RBR fun p => p.Columns As Rd Rel εq pts :=
  ⟨staggered_knowledge h1 hgap hdim hπ hq, staggered_columns h1 hgap hdim hπ hq⟩

/-- **The compiler for the staggered test**, binding: `v` and `g₁` together fix the extracted value for all statements. -/
theorem staggered_fixed_form {x : ι → B} {U : ι → W → B} {a b : ℝ}
    (h1 : NamesStaggered d x U 𝒜 As r r₀ c' e' a b εγ₂) (hgap : ∀ o', Gap B (R' o') c') (hdim : ∀ o', finrank B (R' o') ≤ e')
    (hπ : ∀ o v γ₀ g₁ st, SoundFF d r₀ E Rd (Rel st) (π o v γ₀ g₁ st)) (hq : LastRound pts (As - 1) εq) :
    Pr (fun o : 𝒜 × (W → K) => ¬ ∀ v : K, Pr (fun γ₀ : K => ¬ ∀ g₁ : degreeLT B d, ∃ w₀ : Option Wit, ∀ st,
      ((openingStaggered d x U E (π o v γ₀ g₁ st) εγ₂ o.1.1 o.2 v γ₀ g₁ st).bind (points As Rd εq pts)).RBR
        fun out => out.accept → out.extracted = w₀ ∧ ∃ w ∈ w₀, Rel st w) ≤ b) ≤ a :=
  staggered_fixed h1 hgap hdim hπ hq

/-- **The compiler for the staggered test**, completeness: the table of honest rows `f`, their answer and one first
response, all fixed before the statement, are accepted whenever `Π` can end in passed checks and a true claim. -/
theorem staggered_complete_form (h𝒜 : ∀ ξ ∈ 𝒜, PolyMultLevels.IsGenerator B ξ) (he : 2 ≤ finrank B K)
    (hg' : ∀ o', Gap B (R' o') 2) {x : ι → B} {f : W → B[X]} (hf : ∀ i, (f i).degree < (d + 1 : ℕ))
    (hx : ∀ q, ∀ b ∈ pts q, ∃ p, x p = b) (o : 𝒜 × (W → K)) (γ₀ : K) :
    ∃ g₁ : degreeLT B d, ∀ (st : St) (π : Proto Out),
      (π.Complete fun o' => E.ok o' ∧ ∑ i, f i • E.ψ o' i = E.v o') →
      ((openingStaggered d x (fun p i => (f i).eval (x p)) E π εγ₂ o.1.1 o.2 (∑ i, aeval o.1.1 (f i) * o.2 i) γ₀ g₁ st).bind
        (points As Rd εq pts)).Complete fun out => out.accept :=
  staggered_complete h𝒜 he hg' hf hx o γ₀

/-- The claim of the block fold has dimension at most `e' = [F : B₀] μ`. -/
theorem fold_claim_dim {B₀ F I : Type} [Field B₀] [Field F] [Algebra B₀ B] [Algebra B₀ F] [Finite F]
    [Fintype I] {μ : ℕ} (σ : Split B₀ B I μ) (ζ : F) : finrank B (FoldMod σ ζ) ≤ finrank B₀ F * μ := fold_dim σ ζ
end
end ProjQuotientTest
end

section
open Polynomial Finset Module
open scoped Classical NNReal
namespace ProjQuotientTest
open PolyMultLevels (Pr Proto Query Prog Accepts descent)
section
variable {B K W Ω Out St Wit Qs Lab Ctr Str Inp : Type} [Field B] [Fintype B] [Field K] [Algebra B K] [Fintype K]
  [Fintype W] [Fintype Ω] [Fintype Qs] [Fintype Lab] [Fintype Ctr] [Fintype Inp] [Inhabited B] {Dom : Finset B}
  {R : Ω → Type} [∀ o, AddCommGroup (R o)] [∀ o, Module B (R o)] [∀ o, Module B[X] (R o)]
  [∀ o, IsScalarTower B B[X] (R o)] [∀ o, Finite (R o)]
  {R' : Out → Type} [∀ o, AddCommGroup (R' o)] [∀ o, Module B (R' o)] [∀ o, Module B[X] (R' o)]
  [∀ o, IsScalarTower B B[X] (R' o)] [∀ o, Finite (R' o)] {d s As n : ℕ} {E : Ends W R'} {ε₁ εγ εγ₂ εq : ℝ≥0} {ε : ℝ}
  {Rd : Vec B W → Option Wit} {Rel : St → Wit → Prop} {pts : Qs → Set Dom} (path : Dom → List Bool)
  (tag : Inp → Query (W → B) Lab Str) {adv : Prog (Inp ⊕ Lab × Ctr) Lab} (hn : adv.Bound n)
include hn

/-- The non-interactive form of the compiler for the staggered test, one column a point, with expanded challenges (`clearStaggered`). -/
theorem staggered_noninteractive {𝒜 : Finset K} {π : 𝒜 × (W → K) → K → K → degreeLT B d → St → Proto Out}
    (h : ((commitStaggered d (fun _ : Dom → W → B => Subtype.val) id 𝒜 E π ε₁ εγ εγ₂).bind
      (points As Rd εq pts)).Knowledge Rel)
    (fmt : (clearStaggered Dom Qs d 𝒜 E π ε₁ εγ εγ₂ εq).Format Str (Lab × (Ctr → Lab))) (hε : Proto.Ground ε _ fmt) :
    Pr (fun H : Inp ⊕ Lab × Ctr → Lab =>
      let log := runX tag H adv []
      ∃ root tr, Accepts log ⟨_, fmt⟩ path (fun tr => pts tr.2) (fun tr U => (tr.1 U).accepts univ (pts tr.2)) root tr ∧
        ¬ ∃ w ∈ (tr.1 (descent log path root)).extract As Rd, Rel (tr.1 (descent log path root)).st w) ≤
      n * ε + 3 * n ^ 2 / (2 * Fintype.card Lab) := oracleStaggered path tag hn h fmt hε
end

/-- The fields of every row exist. -/
theorem fields_exist {L e : ℕ} (hL : L ≠ 0) [NeZero e] : ∃ (B K : Type) (_ : Field B) (_ : Fintype B) (_ : Field K)
    (_ : Fintype K) (_ : Algebra B K), Fintype.card B = 2 ^ L ∧ finrank B K = e :=
  have := Fintype.ofFinite (GaloisField 2 L)
  ⟨GaloisField 2 L, FiniteField.Extension (GaloisField 2 L) 2 e, _, _, _, Fintype.ofFinite _, _,
    by rw [← Nat.card_eq_fintype_card, GaloisField.card 2 L hL], FiniteField.finrank_extension _ 2 e⟩
end ProjQuotientTest
end

section
open Polynomial Finset Module
open scoped Classical
namespace ProjQuotientTest
open PolyMultLevels (Pr Ex IsGenerator)
section
variable {B K W ι : Type} [Field B] [Fintype B] [Field K] [Algebra B K] [Fintype K] [Fintype W] [Fintype ι]
  {d n : ℕ} {x : ι → B} {U : ι → W → B} {ξ v γ₀ : K} {ψ : W → K} {g₁ : B[X]} {S : Finset ι} {φ : Vec B W}
  (hξ : IsGenerator B ξ)
include hξ

/-- `Agrees1` is `Agrees` for the sample alone, under a bijection from `γ₀` to the linear maps `K → B`. -/
theorem first_row (he : 2 ≤ finrank B K) (hS : Tr x S) (hd : d ≤ #S) :
    ∃ γ : K → AEval B K ξ × ((∅ : Finset W) → B) →ₗ[B] Fin 1 → B, Function.Bijective γ ∧ ∀ γ₀,
      (∃ g₁ ∈ degreeLT B d, ∀ p ∈ S, Agrees1 x U ξ ψ v γ₀ g₁ p) ↔
        ∀ a ∈ IS d x U ∅ (fun i => AEval.of B K ξ (ψ i)) (AEval.of B K ξ v) S, γ γ₀ a = 0 :=
  ⟨_, gam1_bij hξ he, fun _ => kills1_iff hξ he hS hd⟩

/-- `∂Λ = 0` if `γ₀ ≠ 0`. -/
theorem lam_killed (h0 : γ₀ ≠ 0) (h : φ ∈ Lam1 B ξ ψ v γ₀ g₁) :
    defect (fun i => AEval.of B K ξ (ψ i)) (AEval.of B K ξ v) φ = 0 := Lam1_kill hξ h0 h

theorem agree_plane_lam (he : 2 ≤ finrank B K) (hS : Tr x S) (hd : d ≤ #S) (hg : g₁ ∈ degreeLT B d) :
    ((∀ p ∈ S, Agrees1 x U ξ ψ v γ₀ g₁ p) →
      ∀ φ ∈ NS d x U ∅ (fun i => AEval.of B K ξ (ψ i)) (AEval.of B K ξ v) S, φ ∈ Lam1 B ξ ψ v γ₀ g₁) ∧
    ∀ φ, IsFrac φ → φ ∈ Lam1 B ξ ψ v γ₀ g₁ → ∀ p, Fits x U φ p → Agrees1 x U ξ ψ v γ₀ g₁ p :=
  ⟨fun h _ => NS_Lam hξ he hS hd hg h, fun _ a b _ => Lam_agrees hξ he a b⟩

/-- **The union bound,** for any module `Pl` not inside `D = 0` and sets `T` of at least `ν` points
(the form that the staggered test uses). Codimension at least `ν` is written as probability at most `Q^(-ν)`. -/
theorem agree_plane_union (hn : Fintype.card ι ≤ n) {Pl : Submodule B[X] (Vec B W)} (h0 : ∃ a ∈ Pl, a.1 ≠ 0) (ν : ℕ) :
    Pr (fun γ₀ => ∃ T, ν ≤ #T ∧ Pr (JJ d x U ξ ψ v Pl T) ≤ 1 / (Fintype.card B : ℝ) ^ ν ∧
      JJ d x U ξ ψ v Pl T γ₀) ≤ ws (Fintype.card B) n 1 (0, ν) := unionStaggered hξ hn h0 ν

/-- For any module `Pl` not inside `D = 0` and any `ν ≤ n/2`. -/
theorem agree_plane_codim (hn : Fintype.card ι ≤ n) {Pl : Submodule B[X] (Vec B W)} (h0 : ∃ a ∈ Pl, a.1 ≠ 0) :
    ∃ G : Finset ι → Submodule B K, (∀ T γ₀, γ₀ ∈ G T ↔ JJ d x U ξ ψ v Pl T γ₀) ∧
      (∀ T p, finrank B (G T) ≤ finrank B (G (insert p T)) + 1) ∧ ∀ ν, 2 * ν ≤ n →
      Pr (fun γ₀ => ∃ T, finrank B (G T) + ν ≤ finrank B K ∧ γ₀ ∈ G T) ≤ ws (Fintype.card B) n 1 (0, ν) :=
  ⟨JS hξ d x U ψ v Pl, fun _ _ => Iff.rfl, JS_step hξ, fun _ => unionStaggered' hξ hn h0⟩
end
end ProjQuotientTest
end

section
/-! Statements: planes. -/
open Polynomial Finset Module
open scoped Classical
namespace ProjQuotientTest
open PolyMultLevels (Pr Ex IsGenerator)

section
variable {B K W ι : Type} [Field B] [Fintype B] [Field K] [Algebra B K] [Fintype K] [Fintype W] [Fintype ι]
  {d r t : ℕ} {x : ι → B} {U : ι → W → B} {Pl Pl' : Submodule B[X] (Vec B W)} {φ φ' : Vec B W} {S : Finset ι}

/-- The polynomial vectors in a space of rank 2 not inside `D = 0` form a plane in the sense of `IsPlane`. -/
theorem plane_exists (h0 : φ.1 ≠ 0) (h : LinearIndependent B[X] ![φ, φ']) : ∃ t Pl, IsPlane d t Pl ∧
    ∀ a, a ∈ Pl ↔ ∃ f g g' : B[X], f ≠ 0 ∧ f • a = g • φ + g' • φ' := plane_through h0 h

/-- A uniform `z` meets a plane of degree `t` with probability at most `Q^(-e-min(t,e))`. -/
theorem agree_plane_meets {e : ℕ} (h : IsPlane d t Pl) :
    Pr (Meets d (e := e) Pl) ≤ 1 / (Fintype.card B : ℝ) ^ (e + min t e) := meets_le (isPlane_iff.1 h)

/-- Two fractions in a plane of degree `t` fit at most `d + i + i' - t` common points, and
`e` fewer if congruent. -/
theorem plane_fraction_points (H : IsPlane d t Pl) (h : φ ∈ Pl) (h' : φ' ∈ Pl) (f : IsFrac φ) (f' : IsFrac φ') (ne : φ ≠ φ')
    (hS : Tr x S) (hf : ∀ p ∈ S, Fits x U φ p ∧ Fits x U φ' p) : #S + t ≤ d + nrm d φ + nrm d φ' ∧
    ∀ ξ : K, IsGenerator B ξ → 1 < finrank B K → ¬ LinearIndependent K ![valAt ξ φ, valAt ξ φ'] →
      #S + t + finrank B K ≤ d + nrm d φ + nrm d φ' := two_fractions_one_plane H h h' f f' ne hS hf

/-- Two planes of degree `t` through `φ` have `(1,U(x))` in both fibres on at most `2t - i`
points not fitted by `φ`. -/
theorem plane_pair_fibres (H : IsPlane d t Pl) (H' : IsPlane d t Pl') (ne : Pl ≠ Pl') (h : φ ∈ Pl) (h' : φ ∈ Pl')
    (f : IsFrac φ) (hS : Tr x S) (hf : ∀ p ∈ S, ¬ Fits x U φ p ∧ InFibre x U Pl p ∧ InFibre x U Pl' p) :
    #S + nrm d φ ≤ 2 * t := one_fraction_two_planes H H' ne h h' f hS hf

/-- For any module: if `∂` kills the plane and `φ` has a whole set, then `i ≤ t`. -/
theorem plane_defect_degree {M : Type} [AddCommGroup M] [Module B M] [Module B[X] M] [IsScalarTower B B[X] M] [Finite M]
    {ψ : W → M} {v : M} (hM : Gap B M 2) (H : IsPlane d t Pl) (h0 : ∀ a ∈ Pl, defect ψ v a = 0) (h : φ ∈ Pl)
    (f : IsFrac φ) (hS : Tr x S) (hd : d ≤ #S) (n0 : NS d x U ∅ ψ v S ≠ ⊥)
    (hw : ∀ χ ∈ NS d x U ∅ ψ v S, ∃ g : B[X], χ = g • φ) : nrm d φ ≤ t :=
  plane_fraction_norm hM (isPlane_iff.1 H) h0 h f hS hd n0 hw

/-- Three vectors of rank 3 and norm at most `ρ = r + 1` have `∂ = 0` for some `v`, the first
two independent at `ξ`, with probability at most `p₃`. -/
theorem plane_rank3_prob (𝒜 : Finset K) {a b c : Vec B W} (ha : nrm d a ≤ r + 1) (hb : nrm d b ≤ r + 1)
    (hc : nrm d c ≤ r + 1) (h : LinearIndependent B[X] ![a, b, c]) :
    Pr (fun o : 𝒜 × (W → K) => LinearIndependent K ![valAt o.1.1 a, valAt o.1.1 b] ∧ ∃ v : K,
      ∀ φ ∈ ({a, b, c} : Set (Vec B W)),
        defect (fun i => AEval.of B K o.1.1 (o.2 i)) (AEval.of B K _ v) φ = 0) ≤
      p3 (Fintype.card B) d r (finrank B K) #𝒜 := three_values_chance ha hb hc h
end
end ProjQuotientTest
end
