import OneHardCode.Blocks.OneToOne
import OneHardCode.Rules.Conditioning
import OneHardCode.Rules.Pseudorandom
import OneHardCode.Rules.FixDraw

/-!
# Syndromes of a uniform matrix

A parity-check matrix is a list of blocks `H i`, an error is a list of blocks `W i`, and the syndrome is `∑ i, H i * W i`. A law of
errors is *hard* if its syndromes look uniform. This file has the changes of the error that keep it hard.
-/

noncomputable section
namespace OneHardCode
open Complexity Matrix Fintype Function

/-- Affine images of uniform coins have the same law if they have the same range. -/
theorem law_eq_of_same_range {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] [Finite X] [Finite Y]
    {f : X → Z} {g : Y → Z} (hf : Affine f) (hg : Affine g) (fg : ∀ x, ∃ y, g y = f x) (gf : ∀ y, ∃ x, f x = g y) :
    law f = law g := by
  obtain ⟨ℓ, c, hf⟩ := hf
  obtain ⟨ℓ', c', hg⟩ := hg
  obtain ⟨y₀, e⟩ := fg 0
  obtain rfl : ℓ' y₀ + c' = c := by simpa [hf, hg] using e
  have shifted (y) : g (y + y₀) = ℓ' y + (ℓ' y₀ + c') := by simp only [hg, map_add, add_assoc]
  rw [← law_shift y₀ g, funext hf, funext shifted]
  refine law_comp_congr (law_eq_of_range_eq ℓ ℓ' (le_antisymm ?_ ?_)) (· + _)
  · rintro _ ⟨x, rfl⟩
    obtain ⟨y, e⟩ := fg x
    exact ⟨y - y₀, add_right_cancel ((shifted _).symm.trans (by rw [sub_add_cancel, e, hf]))⟩
  · rintro _ ⟨y, rfl⟩
    exact (gf (y + y₀)).imp fun x e => add_right_cancel ((hf x).symm.trans (e.trans (shifted y)))

variable {Ω Ω' X X' Y Y' : Type} [AddCommGroup X] [AddCommGroup X'] [AddCommGroup Y] [AddCommGroup Y']
  [Finite X] [Finite X'] [Finite Y] [Finite Y'] {ε : ℝ}

/-- A pseudorandom string and fresh coins have a pseudorandom image under an affine map that is onto. -/
theorem Near.onto {μ : Law X} (h : μ ∼[ε] unif X) (f : X → X' → Y) (onto : ∀ y, ∃ x c, f x c = y)
    (hf : Affine fun p : X × X' => f p.1 p.2 := by affine) : (μ.bind fun x => law (f x)) ∼[ε] unif Y :=
  (h.process' (unif X') f fun c => ((AffineIn.refl fun x : X => x).pair (.const c)).map hf).congr rfl
    ((law_prod fun p : X × X' => f p.1 p.2).symm.trans (law_onto (fun y => let ⟨x, c, e⟩ := onto y; ⟨(x, c), e⟩) hf))

theorem Near.image {μ : Law X} (h : μ ∼[ε] unif X) (f : X → Y) (onto : Surjective f) (hf : Affine f := by affine) :
    μ.map f ∼[ε] unif Y := (h.map f hf).congr rfl (law_onto onto hf)

/-- The value of the secret function `f ω` at a uniform public point looks uniform. -/
def Fresh (ε : ℝ) (ρ : Law Ω) (f : Ω → X → Y) : Prop := (ρ.bind fun ω => law fun H => (H, f ω H)) ∼[ε] unif _

namespace Fresh
variable {ρ : Law Ω} {f : Ω → X → Y}

theorem congr {f' : Ω → X → Y} (h : Fresh ε ρ f) (e : ∀ ω ∈ ρ.support, ∀ H, f' ω H = f ω H) : Fresh ε ρ f' :=
  Near.congr h (ρ.bind_congr_support fun ω hω => by simp only [e ω hω]) rfl

/-- The public point may be a part of a longer one. -/
theorem pullback [Module F2 X] [Module F2 X'] (h : Fresh ε ρ f) (φ : X' → X) (add : ∀ x y, φ (x + y) = φ x + φ y)
    (onto : Surjective φ) : Fresh ε ρ fun ω H => f ω (φ H) := by
  obtain ⟨s, hs⟩ := (F2.linearMap (.mk' φ add)).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 onto)
  have back (H F) : φ (s (H - φ F) + F) = H := by rw [add, show φ (s _) = _ from LinearMap.congr_fun hs _]; simp
  have hφ : Affine φ := (AffineIn.refl _).additive φ add
  have uniform : (law fun p : X × X' => s (p.1 - φ p.2) + p.2) = unif X' := law_onto fun F => ⟨(φ F, F), by simp⟩
  refine (Near.onto h (fun p F => (s (p.1 - φ F) + F, p.2)) fun y => ⟨(φ y.1, y.2), y.1, by simp⟩).congr
    (each% ρ fun ω _ => Eq.trans ?_ (law_comp uniform _)) rfl
  simp only [back]
  exact (law_prod fun p : X × X' => (s (p.1 - φ p.2) + p.2, f ω p.1)).symm

/-- The value may be shortened, and a public term may be added to it. -/
theorem image (h : Fresh ε ρ f) (π : Y → Y') (g : X → Y') (onto : Surjective π) (hπ : Affine π := by affine)
    (hg : Affine g := by affine) : Fresh ε ρ fun ω H => π (f ω H) + g H :=
  Near.image h (fun p => (p.1, π p.2 + g p.1)) (fun y => let ⟨z, e⟩ := onto (y.2 - g y.1); ⟨(y.1, z), by simp [e]⟩)
    ((AffineIn.refl _).fst.pair (((AffineIn.refl _).snd.map hπ).add ((AffineIn.refl _).fst.map hg)))

end Fresh

variable {R R' I I' B B' Q Q' : Type} [Fintype R] [Fintype R'] [Fintype I] [Fintype I'] [Fintype B] [Fintype B']
  [Fintype Q] [Fintype Q']

/-- The syndrome of the error `W`. -/
def dot {R Q : Type} (H : I → Matrix R B F2) (W : I → Matrix B Q F2) : Matrix R Q F2 := ∑ i, H i * W i

theorem add_dot {R Q : Type} (H H' : I → Matrix R B F2) (W : I → Matrix B Q F2) : dot (H + H') W = dot H W + dot H' W := by
  simp only [dot, Pi.add_apply, Matrix.add_mul, Finset.sum_add_distrib]

theorem dot_add {R Q : Type} (H : I → Matrix R B F2) (W W' : I → Matrix B Q F2) : dot H (W + W') = dot H W + dot H W' := by
  simp only [dot, Pi.add_apply, Matrix.mul_add, Finset.sum_add_distrib]

theorem mul_dot {R' Q : Type} (A : Matrix R' R F2) (H : I → Matrix R B F2) (W : I → Matrix B Q F2) :
    A * dot H W = dot (fun i => A * H i) W := by simp only [dot, Matrix.mul_sum, Matrix.mul_assoc]

theorem dot_mul {R Q' : Type} (H : I → Matrix R B F2) (W : I → Matrix B Q F2) (X : Matrix Q Q' F2) :
    dot H W * X = dot H fun i => W i * X := by simp only [dot, Matrix.sum_mul, Matrix.mul_assoc]

/-- For a uniform matrix with rows `R`, the syndrome of an error drawn from `μ` looks uniform. -/
def Hard (R : Type) [Fintype R] (μ : Law (I → Matrix B Q F2)) (ε : ℝ) : Prop := Fresh ε μ fun W (H : I → Matrix R B F2) => dot H W

theorem Fresh.hard {ρ : Law Ω} {f : Ω → (I → Matrix R B F2) → Matrix R Q F2} {W : Ω → I → Matrix B Q F2} (h : Fresh ε ρ f)
    (e : ∀ ω H, dot H (W ω) = f ω H) : Hard R (ρ.map W) ε := (h.congr fun ω _ => e ω :)

namespace Hard
variable {μ : Law (I → Matrix B Q F2)}

theorem mono {ε' : ℝ} (h : Hard R μ ε) (le : ε ≤ ε') : Hard R μ ε' := Near.mono h le

theorem congr {ν : Law (I → Matrix B Q F2)} (h : Hard R μ ε) (e : μ = ν) : Hard R ν ε := e ▸ h

theorem bind (ρ : Law Ω) {μ : Ω → Law (I → Matrix B Q F2)} (h : ∀ ω, Hard R (μ ω) ε) : Hard R (ρ.bind μ) ε :=
  (Near.bind ρ fun ω _ => h ω).congr rfl (ρ.bind_const _)

/-- Fewer checks. -/
theorem rows (h : Hard R μ ε) (le : card R' ≤ card R) : Hard R' μ ε := by
  obtain ⟨M, one⟩ := exists_oneToOne le
  have onto {n : Type} := OneToOne.onto_left (n := n) (A := Mᵀ) one
  have uniform : (law fun (H : I → Matrix R B F2) i => Mᵀ * H i) = unif _ := law_onto onto.comp_left
  refine (Near.image h (fun p => (fun i => Mᵀ * p.1 i, Mᵀ * p.2)) (onto.comp_left.prodMap onto)).congr
    (each% μ fun W _ => Eq.trans ?_ (law_comp uniform _)) rfl
  exact law_congr fun H => congrArg (Prod.mk _) (mul_dot _ _ _)

/-- Fewer columns. -/
theorem columns (h : Hard R μ ε) {X : Matrix Q Q' F2} (one : OneToOne X) : Hard R (μ.map fun W i => W i * X) ε :=
  (Fresh.image h (· * X) (fun _ => 0) one.onto).hard fun W H => by simp [dot_mul]

/-- Larger blocks. -/
theorem enlarge (h : Hard R μ ε) {X : Matrix B' B F2} (one : OneToOne X) : Hard R (μ.map fun W i => X * W i) ε :=
  (Fresh.pullback h (fun (H : I → Matrix R B' F2) i => H i * X) (fun _ _ => funext fun _ => Matrix.add_mul _ _ _)
    one.onto.comp_left).hard fun W H => by simp only [dot, Matrix.mul_assoc]

/-- New blocks that are sums of the old ones, and determine them. -/
theorem combine (h : Hard R μ ε) {M : Matrix I' I F2} (one : OneToOne M) : Hard R (μ.map fun W i => codeword W (M i)) ε := by
  classical
  obtain ⟨L, inverse⟩ := oneToOne_iff_inverse.1 one
  refine (Fresh.pullback h (fun (H : I' → Matrix R B F2) i => codeword H (M · i))
    (fun _ _ => funext fun _ => codeword_add_left _ _ _)
    fun H => ⟨fun j => codeword H (L · j), funext fun i => ?_⟩).hard fun W H => ?_
  · have : codeword H ((L * M) · i) = H i := by simp [inverse, codeword_def, Matrix.one_apply]
    simp only [← this, codeword_def, Matrix.mul_apply, Finset.smul_sum, Finset.sum_smul, smul_smul, mul_comm (M _ _)]
    exact Finset.sum_comm
  · simp only [dot, codeword_def, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    exact Finset.sum_comm

/-- The blocks are moved to distinct new positions. -/
theorem place [DecidableEq I'] (h : Hard R μ ε) {e : I → I'} (distinct : Injective e) :
    Hard R (μ.map fun W => extend e W 0) ε := by
  classical
  have one : OneToOne (Matrix.of fun j i => if e i = j then (1 : F2) else 0) := fun v w h => funext fun i => by
    simpa [mulVec, dotProduct, distinct.eq_iff] using congrFun h (e i)
  refine (h.combine one).congr (μ.map_congr fun W => funext fun j => ?_)
  by_cases hit : ∃ i, e i = j
  · obtain ⟨i, rfl⟩ := hit
    simp [codeword_def, distinct.eq_iff, distinct.extend_apply]
  · simp [codeword_def, extend_apply' _ _ _ hit, not_exists.1 hit]

/-- The blocks are repeated. -/
theorem duplicate (h : Hard R μ ε) {f : I' → I} (onto : Surjective f) : Hard R (μ.map fun W j => W (f j)) ε := by
  classical
  have one : OneToOne (Matrix.of fun j i => if f j = i then (1 : F2) else 0) := fun v w h => funext <| onto.forall.2 fun j => by
    simpa [mulVec, dotProduct] using congrFun h j
  simpa [codeword_def] using h.combine one

end Hard
end OneHardCode
