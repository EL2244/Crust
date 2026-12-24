import Shared.Quantum.Definitions.Degree
import Shared.Probability.Basic

/-! # Rules for the degree of a function of a table -/

noncomputable section
namespace Shared.Quantum.DegreeIn
open Matrix Finset
open scoped Kronecker
variable {Ω Ω' X X' M N P ι κ ν α : Type} {Y : X → Type} {Y' : X' → Type} [AddCommMonoid M] [AddCommMonoid N]
  [AddCommMonoid P] {table : Ω → ∀ x, Y x} {d e : ℕ} {f : Ω → M}

/-! ## Sums, products and substitutions -/

theorem congr {g : Ω → M} (h : DegreeIn table d f) (eq : ∀ ω, f ω = g ω) : DegreeIn table d g := funext eq ▸ h

theorem const (c : M) : DegreeIn table d fun _ => c := reads ∅ (Nat.zero_le d) fun _ _ _ => rfl

/-- Any function of one entry has degree 1. -/
theorem entry (x : X) (φ : Y x → M) : DegreeIn table 1 fun ω => φ (table ω x) :=
  reads {x} (card_singleton x).le fun _ _ h => congrArg φ (h x (mem_singleton_self x))

theorem mono (h : DegreeIn table d f) (le : d ≤ e) : DegreeIn table e f := by
  induction h with
  | reads S hS h => exact reads S (hS.trans le) h
  | add _ _ hf hg => exact hf.add hg

theorem sum {s : Finset α} {f : α → Ω → M} (h : ∀ a ∈ s, DegreeIn table d (f a)) :
    DegreeIn table d fun ω => ∑ a ∈ s, f a ω :=
  (sum_induction f (DegreeIn table d) (fun _ _ => add) (const 0) h).congr fun ω => Finset.sum_apply ω s f

/-- An additive map does not raise the degree. -/
theorem map (h : DegreeIn table d f) (L : M → N) (hL : ∀ a b, L (a + b) = L a + L b) : DegreeIn table d fun ω => L (f ω) := by
  induction h with
  | reads S hS h => exact reads S hS fun ω ω' e => congrArg L (h ω ω' e)
  | add _ _ hf hg => exact (hf.add hg).congr fun _ => (hL _ _).symm

/-- Under any kind of product, degrees add. -/
theorem map₂ {g : Ω → N} (hf : DegreeIn table d f) (hg : DegreeIn table e g) (B : M → N → P)
    (left : ∀ a a' b, B (a + a') b = B a b + B a' b) (right : ∀ a b b', B a (b + b') = B a b + B a b') :
    DegreeIn table (d + e) fun ω => B (f ω) (g ω) := by
  classical
  induction hf with
  | add _ _ h h' => exact (h.add h').congr fun _ => (left _ _ _).symm
  | reads S hS hf =>
    induction hg with
    | add _ _ h h' => exact (h.add h').congr fun _ => (right _ _ _).symm
    | reads T hT hg =>
      exact reads (S ∪ T) ((card_union_le S T).trans (add_le_add hS hT)) fun ω ω' h =>
        congrArg₂ B (hf ω ω' fun x hx => h x (mem_union_left T hx)) (hg ω ω' fun x hx => h x (mem_union_right S hx))

theorem mul {R : Type} [Semiring R] {f g : Ω → R} (hf : DegreeIn table d f) (hg : DegreeIn table e g) :
    DegreeIn table (d + e) fun ω => f ω * g ω := hf.map₂ hg (· * ·) add_mul mul_add

theorem prod {R : Type} [CommSemiring R] {s : Finset α} {f : α → Ω → R} {d : α → ℕ} (h : ∀ a ∈ s, DegreeIn table (d a) (f a)) :
    DegreeIn table (∑ a ∈ s, d a) fun ω => ∏ a ∈ s, f a ω := by
  classical
  induction s using Finset.induction_on with
  | empty => exact const 1
  | insert a s ha ih =>
    simp only [sum_insert ha, prod_insert ha]
    exact (h a (mem_insert_self a s)).mul (ih fun b hb => h b (mem_insert_of_mem hb))

/-- If each entry of a table is computed from at most `m` entries of another, the degree grows by at most the factor `m`.
With `m = 1`, this covers fixing, renaming and postprocessing entries. -/
theorem comp (h : DegreeIn table d f) {table' : Ω' → ∀ x, Y' x} {g : Ω' → Ω} {m : ℕ}
    (hg : ∀ x, ∃ T : Finset X', T.card ≤ m ∧ ReadsOnly table' T fun ω => table (g ω) x) :
    DegreeIn table' (d * m) fun ω => f (g ω) := by
  classical
  choose T hT hg using hg
  induction h with
  | add _ _ h h' => exact h.add h'
  | reads S hS h =>
    refine reads (S.biUnion T) (card_biUnion_le.trans ((sum_le_sum fun x _ => hT x).trans ?_)) fun ω ω' e =>
      h _ _ fun x hx => hg x ω ω' fun z hz => e z (mem_biUnion.2 ⟨x, hx, hz⟩)
    simpa using Nat.mul_le_mul_right m hS

theorem ex {K : Type} (μ : Law K) {f : K → Ω → ℝ} (h : ∀ k ∈ μ.support, DegreeIn table d (f k)) :
    DegreeIn table d fun ω => μ.ex fun k => f k ω :=
  (sum fun k hk => (h k hk).map (μ.mass k * ·) (mul_add _)).congr fun _ => (μ.ex_eq_sum_support _).symm

/-! ## Vectors and matrices -/

theorem apply {f : Ω → ι → M} (h : DegreeIn table d f) (i : ι) : DegreeIn table d fun ω => f ω i :=
  h.map (· i) fun _ _ => rfl

theorem pi [Fintype ι] {f : Ω → ι → M} (h : ∀ i, DegreeIn table d fun ω => f ω i) : DegreeIn table d f := by
  classical
  refine (sum (s := univ) fun i _ => (h i).map (fun a (j : ι) => if j = i then a else 0) fun a b => ?_).congr fun ω => ?_
  · ext j; by_cases e : j = i <;> simp [e]
  · ext j; simp [Finset.sum_apply]

theorem matrix_apply {A : Ω → Matrix κ ι ℂ} (h : DegreeIn table d A) (k : κ) (i : ι) : DegreeIn table d fun ω => A ω k i :=
  h.map (· k i) fun _ _ => rfl

theorem matrix [Fintype κ] [Fintype ι] {A : Ω → Matrix κ ι ℂ} (h : ∀ k i, DegreeIn table d fun ω => A ω k i) :
    DegreeIn table d A := (pi (f := fun ω k i => A ω k i) fun k => pi (h k)).map Matrix.of fun _ _ => rfl

theorem matrix_mul [Fintype κ] {A : Ω → Matrix ν κ ℂ} {B : Ω → Matrix κ ι ℂ} (hA : DegreeIn table d A)
    (hB : DegreeIn table e B) : DegreeIn table (d + e) fun ω => A ω * B ω := hA.map₂ hB (· * ·) Matrix.add_mul Matrix.mul_add

theorem mulVec [Fintype ι] {A : Ω → Matrix κ ι ℂ} {ψ : Ω → Ket ι} (hA : DegreeIn table d A) (hψ : DegreeIn table e ψ) :
    DegreeIn table (d + e) fun ω => A ω *ᵥ ψ ω := hA.map₂ hψ (· *ᵥ ·) add_mulVec mulVec_add

theorem conjTranspose {A : Ω → Matrix κ ι ℂ} (h : DegreeIn table d A) : DegreeIn table d fun ω => (A ω)ᴴ :=
  h.map _ conjTranspose_add

theorem kronecker {A : Ω → Matrix κ ι ℂ} {B : Ω → Matrix ν α ℂ} (hA : DegreeIn table d A) (hB : DegreeIn table e B) :
    DegreeIn table (d + e) fun ω => A ω ⊗ₖ B ω := hA.map₂ hB (· ⊗ₖ ·) add_kronecker kronecker_add

theorem braket [Fintype ι] {φ ψ : Ω → Ket ι} (hφ : DegreeIn table d φ) (hψ : DegreeIn table e ψ) :
    DegreeIn table (d + e) fun ω => braket (φ ω) (ψ ω) := sum fun i _ => ((hφ.apply i).map star star_add).mul (hψ.apply i)

theorem norm_sq {f : Ω → ℂ} (h : DegreeIn table d f) : DegreeIn table (2 * d) fun ω => ‖f ω‖ ^ 2 := by
  have re := h.map Complex.re Complex.add_re
  have im := h.map Complex.im Complex.add_im
  rw [two_mul]
  exact ((re.mul re).add (im.mul im)).congr fun ω => by rw [Complex.sq_norm, Complex.normSq_apply]

/-- Measuring a vector of degree `d` gives probabilities of degree `2d`. -/
theorem outcomeProb [Fintype ι] {ψ : Ω → Ket ι} (h : DegreeIn table d ψ) (E : ι → Prop) :
    DegreeIn table (2 * d) fun ω => outcomeProb (ψ ω) E := sum fun i _ => by
  by_cases hE : E i
  · simpa only [ite_eq_left hE] using (h.apply i).norm_sq
  · simpa only [ite_eq_right hE] using const 0

/-! ## What low degree implies -/

/-- One term for each set of at most `d` positions suffices. -/
theorem exists_eq_sum [Fintype X] (h : DegreeIn table d f) : ∃ g : Finset X → Ω → M,
    (∀ S, ReadsOnly table S (g S)) ∧ ∀ ω, f ω = ∑ S ∈ univ.filter fun S : Finset X => S.card ≤ d, g S ω := by
  classical
  induction h with
  | @reads f S hS h =>
    refine ⟨fun T ω => if T = S then f ω else 0, fun T ω ω' e => ?_, fun ω => by simp [hS]⟩
    by_cases hT : T = S
    · simp only [ite_eq_left hT]; exact h ω ω' (hT ▸ e)
    · simp only [ite_eq_right hT]
  | add _ _ h h' =>
    obtain ⟨g, hg, eq⟩ := h
    obtain ⟨g', hg', eq'⟩ := h'
    exact ⟨fun S ω => g S ω + g' S ω, fun S ω ω' e => congrArg₂ (· + ·) (hg S ω ω' e) (hg' S ω ω' e),
      fun ω => by rw [sum_add_distrib, ← eq, ← eq']⟩

open Classical in
/-- A function of degree `d` is a linear combination of indicators of events that fix at most `d` entries. -/
theorem mem_span [Finite Ω] {R : Type} [CommRing R] {f : Ω → R} (h : DegreeIn table d f) :
    f ∈ Submodule.span R {g : Ω → R | ∃ (S : Finset X) (ω₀ : Ω),
      S.card ≤ d ∧ g = fun ω => if ∀ x ∈ S, table ω x = table ω₀ x then 1 else 0} := by
  have := Fintype.ofFinite Ω
  induction h with
  | add _ _ h h' => exact Submodule.add_mem _ h h'
  | @reads f S hS h =>
    let view (ω : Ω) (x : S) := table ω x
    have same (ω ω₀ : Ω) : view ω = view ω₀ ↔ ∀ x ∈ S, table ω x = table ω₀ x := by simp [view, funext_iff]
    have split : f = ∑ v ∈ univ.image view, fun ω => if view ω = v then f ω else 0 := by
      ext ω; simp [Finset.sum_apply]
    rw [split]
    refine Submodule.sum_mem _ fun v hv => ?_
    obtain ⟨ω₀, -, rfl⟩ := mem_image.1 hv
    have term : (fun ω => if view ω = view ω₀ then f ω else 0) =
        f ω₀ • fun ω => if ∀ x ∈ S, table ω x = table ω₀ x then (1 : R) else 0 := by
      ext ω
      rw [Pi.smul_apply]
      by_cases e : view ω = view ω₀
      · rw [ite_eq_left e, ite_eq_left ((same _ _).1 e), h ω ω₀ ((same _ _).1 e), smul_eq_mul, mul_one]
      · rw [ite_eq_right e, ite_eq_right (mt (same _ _).2 e), smul_zero]
    rw [term]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨S, ω₀, hS, rfl⟩)

/-- The mean of a function of degree `d` depends only on the joint distributions of `d` entries. -/
theorem ex_eq {f : Ω → ℝ} (h : DegreeIn table d f) {μ ν : Law Ω}
    (same : ∀ S : Finset X, S.card ≤ d → (μ.map fun ω (x : S) => table ω x) = ν.map fun ω (x : S) => table ω x) :
    μ.ex f = ν.ex f := by
  induction h with
  | add _ _ h h' => rw [μ.ex_add, ν.ex_add, h, h']
  | @reads f S hS h =>
    have := μ.nonempty
    let view (ω : Ω) (x : S) := table ω x
    have factor (ω : Ω) : f ω = f (Function.invFun view (view ω)) :=
      h _ _ fun x hx => (congrFun (Function.invFun_eq (f := view) ⟨ω, rfl⟩) ⟨x, hx⟩).symm
    rw [μ.ex_congr factor, ν.ex_congr factor]
    exact congrArg (Law.ex · fun v => f (Function.invFun view v)) (same S hS)

end Shared.Quantum.DegreeIn
