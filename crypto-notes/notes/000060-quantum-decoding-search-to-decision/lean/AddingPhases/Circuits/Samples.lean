import AddingPhases.Circuits.Encodes
import Shared.Probability.Fourier.ComplexMean

/-!
# Random experiments without the measurement

An experiment turns an input `x` into a random output of law `μ x`. A circuit runs it coherently if, whatever the superposition
of inputs, measuring the output register has the same result as measuring the input and then running the experiment. Such
circuits can be composed like classical ones, at no extra cost, and can still be run backwards.
-/

noncomputable section
namespace AddingPhases
open Complexity Matrix Function Finset Shared.Quantum
open scoped Kronecker

variable {N J X X' Y Y' Z Z' : Type} [Fintype J] [DecidableEq J]
  [Register X] [Register X'] [Register Y] [Register Y'] [Register Z] [Register Z']

/-- `V` runs the experiment `μ` coherently, with its result in the part `out` of the final register: applying `V`, multiplying by
any function `φ` of the result, and applying `V` backwards multiplies `|x⟩` by the mean of `φ`. -/
def Dilates (V : Matrix Z X ℂ) (out : Z → Y) (μ : X → Law Y) : Prop :=
  ∀ φ : Y → ℂ, Vᴴ * diagonal (fun z => φ (out z)) * V = diagonal fun x => (μ x).cex φ

section
variable {V : Matrix Z X ℂ} {out : Z → Y} {μ : X → Law Y}

theorem dilates_iff : Dilates V out μ ↔
    ∀ (φ : Y → ℂ) x x', ∑ z, star (V z x) * φ (out z) * V z x' = if x = x' then (μ x).cex φ else 0 := by
  simp only [Dilates, ← Matrix.ext_iff, Matrix.mul_apply (N := V), mul_diagonal, conjTranspose_apply, diagonal_apply]

/-- It is enough to look at one outcome at a time. -/
theorem dilates_iff_mass : Dilates V out μ ↔
    ∀ y x x', ∑ z, (if out z = y then star (V z x) * V z x' else 0) = if x = x' then ((μ x).mass y : ℂ) else 0 := by
  refine dilates_iff.trans ⟨fun h y x x' => ?_, fun h φ x x' => ?_⟩
  · simpa [Law.cex_eq_sum_mass] using h (fun y' => if y' = y then 1 else 0) x x'
  · have sum := Fintype.sum_congr _ _ fun y => congrArg (· * φ y) (h y x x')
    simp only [sum_mul] at sum
    rw [sum_comm] at sum
    simpa [Law.cex_eq_sum_mass, mul_right_comm] using sum

end

/-- A circuit of size `s`, not counting the input, and depth `d` runs the experiment `μ o` coherently when the oracles are `o`. It
may leave any garbage `W` beside the result. -/
def Samples (kind : N → OracleKind) (μ : Tables kind → X → Law Y) (s d : ℕ) : Prop :=
  ∃ (W : Type) (_ : Register W) (V : Tables kind → Matrix (Y × W) X ℂ), Encodes kind V s d ∧ ∀ o, Dilates (V o) Prod.fst (μ o)

/-- The same for a function. -/
def Computes (kind : N → OracleKind) (f : X → Y) (s d : ℕ) : Prop := Samples kind (fun _ x => .pure (f x)) s d

variable {kind : N → OracleKind} {μ μ' : Tables kind → X → Law Y} {s s' d d' : ℕ}

theorem diagonal_fst (φ : X → ℂ) : diagonal (fun p : X × Y => φ p.1) = diagonal φ ⊗ₖ (1 : Op Y) := by
  simp [← diagonal_one, diagonal_kronecker_diagonal]

namespace Samples

theorem congr (h : Samples kind μ s d) (e : ∀ o x, μ o x = μ' o x) : Samples kind μ' s d := funext₂ e ▸ h

theorem mono (h : Samples kind μ s d) (hs : s ≤ s') (hd : d ≤ d') : Samples kind μ s' d' :=
  let ⟨W, _, V, encodes, dilates⟩ := h
  ⟨W, _, V, encodes.mono hs hd, dilates⟩

/-- The result may lie on any of the qubits. -/
theorem of_dilates {V : Tables kind → Matrix Z X ℂ} (h : Encodes kind V s d) (out : Z → Y) (onto : Surjective out)
    (dilates : ∀ o, Dilates (V o) out (μ o)) (selects : Selects out := by selects) : Samples kind μ s d := by
  obtain ⟨W, _, join, selects, bijective, first⟩ := selects.exists_rest onto
  refine ⟨W, _, _, h.rewire ⟨selects, bijective⟩ .id, fun o => dilates_iff.2 fun φ x x' => ?_⟩
  rw [← dilates_iff.1 (dilates o), ← bijective.sum_comp]
  simp only [first, submatrix_apply]

/-- One experiment after another. -/
theorem bind {ν : Tables kind → Y → Law Z} (hμ : Samples kind μ s d) (hν : Samples kind ν s' d') :
    Samples kind (fun o x => (μ o x).bind (ν o)) (s + s') (d + d') := by
  obtain ⟨W, _, V, hV, first⟩ := hμ
  obtain ⟨W', _, T, hT, second⟩ := hν
  refine of_dilates (((hT.kronecker (.one (X := W))).mul hV).mono (by omega) (by omega)) (·.1.1)
    (fun z => ⟨((z, 0), 0), rfl⟩) fun o φ => Eq.trans ?_ (first o fun y => (ν o y).cex φ)
  rw [diagonal_fst fun y => (ν o y).cex φ, ← second o φ, diagonal_fst fun p : Z × W' => φ p.1]
  have split : ((T o)ᴴ * diagonal (fun p => φ p.1) * T o) ⊗ₖ (1 : Op W) =
      (T o ⊗ₖ (1 : Op W))ᴴ * diagonal (fun p : Z × W' => φ p.1) ⊗ₖ (1 : Op W) * T o ⊗ₖ (1 : Op W) := by
    simp only [conjTranspose_kronecker, ← mul_kronecker_mul, conjTranspose_one, Matrix.mul_one]
  rw [split]
  simp only [conjTranspose_mul, Matrix.mul_assoc]

/-- Two experiments side by side. -/
theorem prod {ν : Tables kind → X' → Law Y'} (hμ : Samples kind μ s d) (hν : Samples kind ν s' d) :
    Samples kind (fun o (p : X × X') => (μ o p.1).prod (ν o p.2)) (s + s') d := by
  obtain ⟨W, _, V, hV, first⟩ := hμ
  obtain ⟨W', _, T, hT, second⟩ := hν
  refine of_dilates (hV.kronecker hT) (fun z => (z.1.1, z.2.1)) (fun y => ⟨((y.1, 0), y.2, 0), rfl⟩)
    fun o => dilates_iff_mass.2 fun y x x' => ?_
  have product := congrArg₂ (· * ·) (dilates_iff_mass.1 (first o) y.1 x.1 x'.1) (dilates_iff_mass.1 (second o) y.2 x.2 x'.2)
  simp only [sum_mul_sum, ite_zero_mul_ite_zero] at product
  rw [Fintype.sum_prod_type]
  simpa only [Prod.ext_iff, Law.mass_prod, Complex.ofReal_mul, kroneckerMap_apply, star_mul', mul_mul_mul_comm] using product

/-- Any number of experiments side by side. -/
theorem pi {μ : J → Tables kind → X → Law Y} (h : ∀ j, Samples kind (μ j) s d) :
    Samples kind (fun o (x : J → X) => Law.pi fun j => μ j o (x j)) (Fintype.card J * s) d := by
  choose W _ V encodes dilates using h
  refine of_dilates (.pi encodes) (fun z j => (z j).1) (fun y => ⟨fun j => (y j, 0), rfl⟩)
    fun o => dilates_iff_mass.2 fun y x x' => ?_
  have product := Fintype.prod_congr _ _ fun j => dilates_iff_mass.1 (dilates j o) (y j) (x j) (x' j)
  rw [prod_univ_sum, Fintype.piFinset_univ] at product
  simpa [prod_ite_zero, funext_iff, Law.mass_pi, tensorPi_apply, prod_mul_distrib] using product

end Samples

/-! ## Functions -/

namespace Computes
variable {f f' : X → Y}

theorem congr (h : Computes kind f s d) (e : ∀ x, f x = f' x) : Computes kind f' s d := funext e ▸ h

theorem mono (h : Computes kind f s d) (hs : s ≤ s') (hd : d ≤ d') : Computes kind f s' d' := Samples.mono h hs hd

/-- Rearranging and dropping bits is free. The right inverse `g` shows that no bit is used twice. -/
theorem wire (f : X → Y) (g : Y → X) (fg : ∀ y, f (g y) = y := by intro; rfl) (h : Selects f := by selects) :
    Computes kind f 0 0 :=
  Samples.of_dilates .one f (RightInverse.surjective fg) (fun _ φ => by simp [Law.cex_pure]) h

protected theorem id : Computes kind (fun x : X => x) 0 d := (wire (fun x : X => x) id).mono le_rfl d.zero_le

theorem of_basisMap (h : Encodes kind (fun _ => basisMap f) s d) (injective : Injective f) : Computes kind f s d :=
  Samples.of_dilates h (fun y => y) surjective_id fun _ => dilates_iff.2 fun φ x x' => by
    by_cases same : x = x' <;> simp [basisMap_apply, Law.cex_pure, injective.eq_iff, same, eq_comm (a := x')]

theorem duplicate : Computes kind (fun x : X => (x, x)) (2 * len X) 1 := of_basisMap .duplicate fun _ _ h => congrArg Prod.fst h

theorem andThen {g : Y → Z} (hf : Computes kind f s d) (hg : Computes kind g s' d') :
    Computes kind (fun x => g (f x)) (s + s') (d + d') := Samples.bind hf hg

/-- Any function of two bits. -/
theorem gate (f : X → F2) (small : len X ≤ 2 := by simp) : Computes kind f 2 1 :=
  (of_basisMap (.record small f) fun _ _ h => congrArg Prod.fst h).andThen (wire (fun p : X × F2 => p.2) (0, ·))

theorem prod {g : X' → Y'} (hf : Computes kind f s d) (hg : Computes kind g s' d) :
    Computes kind (fun p : X × X' => (f p.1, g p.2)) (s + s') d := Samples.prod hf hg

variable (J) in
theorem pi (h : Computes kind f s d) : Computes kind (fun (x : J → X) j => f (x j)) (Fintype.card J * s) d :=
  (Samples.pi fun _ : J => h).congr fun _ _ => Law.pi_pure _

end Computes

theorem Samples.map {f : Y → Z} (hμ : Samples kind μ s d) (hf : Computes kind f s' d') :
    Samples kind (fun o x => (μ o x).map f) (s + s') (d + d') := hμ.bind hf

theorem Samples.comp {f : Z → X} (hμ : Samples kind μ s d) (hf : Computes kind f s' d') :
    Samples kind (fun o z => μ o (f z)) (s' + s) (d' + d) := Samples.bind hf hμ

/-- Any circuit followed by a measurement is an experiment. It runs coherently once its input has been duplicated. -/
theorem Encodes.measure {V : Tables kind → Matrix Y X ℂ} (h : Encodes kind V s d) (isometry : ∀ o, IsIsometry (V o)) :
    ∃ μ : Tables kind → X → Law Y, Samples kind μ (s + 2 * len X) (d + 1) ∧ ∀ o x y, (μ o x).mass y = ‖V o y x‖ ^ 2 := by
  have total (o x) : ∑ y, ‖V o y x‖ ^ 2 = 1 := by
    simpa only [mulVec_ket, IsState, normSq] using (isometry o).isState_mulVec (isState_ket x)
  refine ⟨fun o x => .ofMass _ (fun _ => sq_nonneg _) (total o x), ⟨X, _, _, (h.kronecker .one).mul .duplicate,
    fun o => dilates_iff_mass.2 fun y x x' => ?_⟩, fun o x y => Law.mass_ofMass ..⟩
  rw [Fintype.sum_prod_type_right]
  by_cases same : x = x' <;> simp [mul_basisMap, Matrix.one_apply, Law.mass_ofMass, Complex.conj_mul', same, eq_comm (a := x')]

end AddingPhases
