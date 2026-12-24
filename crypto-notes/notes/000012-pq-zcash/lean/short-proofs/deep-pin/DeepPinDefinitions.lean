import ComposedSoundness

/-! Definitions for the deep pin (DP). The rows have dimension k = κ+1. -/
open Polynomial Finset
namespace DeepPin
open ComposedSoundness (Pr)
set_option linter.unusedSectionVars false
variable {F ι R : Type} [Field F] [Fintype ι] [DecidableEq ι] [Fintype R]

/-- transversal: distinct x -/
def Tr (x : ι → F) (S : Finset ι) : Prop := Set.InjOn x S

/-- vectors supported on S and orthogonal to RS_κ -/
def dual (x : ι → F) (κ : ℕ) (S : Finset ι) : Submodule F (ι → F) where
  carrier := {l | (∀ s, s ∉ S → l s = 0) ∧ ∀ t < κ, ∑ s, l s * x s ^ t = 0}
  zero_mem' := by simp
  add_mem' := fun ha hb => ⟨fun s h => by simp [ha.1 s h, hb.1 s h], fun t h => by
    simp [add_mul, sum_add_distrib, ha.2 t h, hb.2 t h]⟩
  smul_mem' := fun c a ha => ⟨fun s h => by simp [ha.1 s h], fun t h => by
    simp [mul_assoc, ← mul_sum, ha.2 t h]⟩

/-- I(S) -/
def I {A : Type} [AddCommGroup A] [Module F A] (x : ι → F) (κ : ℕ) (W : ι → A) (S : Finset ι) :
    Submodule F A := (dual x κ S).map (Fintype.linearCombination F W)

/-- (p, g) -/
abbrev PG (F R : Type) [Field F] := F[X] × (R → F[X])

noncomputable def nrm (κ : ℕ) (π : PG F R) : ℕ :=
  max π.1.natDegree (univ.sup fun i => (π.2 i).natDegree - κ)

/-- p monic, gcd(p, g_1..g_r) = 1 -/
def Red (π : PG F R) : Prop := π.1.Monic ∧ ∃ a, ∃ b : R → F[X], a * π.1 + ∑ i, b i * π.2 i = 1

open Classical in
noncomputable def Ag (x : ι → F) (v : ι → R → F) (π : PG F R) : Finset ι :=
  univ.filter fun s => ∀ i, π.1.eval (x s) * v s i = (π.2 i).eval (x s)

noncomputable def cross (π π' : PG F R) : R → F[X] := fun i => π.2 i * π'.1 - π'.2 i * π.1

/-- normalised pairs on S0 + s (at most q^(|S0|-κ) of them) -/
def Fam (x : ι → F) (v : ι → R → F) (κ : ℕ) (S0 : Finset ι) (s : ι) : Set (PG F R) :=
  {π | s ∉ S0 ∧ Tr x (insert s S0) ∧ κ + nrm κ π ≤ S0.card ∧ insert s S0 ⊆ Ag x v π ∧
    π.1.eval (x s) = 1}

/-- (p_λ, g_λ) = Z_S Σ λ_s (1, v_s)/(X - x_s) -/
noncomputable def pg (x : ι → F) (v : ι → R → F) (S : Finset ι) (l : ι → F) : PG F R :=
  (∑ s ∈ S, C (l s) * ∏ s' ∈ S.erase s, (X - C (x s')),
   fun i => ∑ s ∈ S, C (l s * v s i) * ∏ s' ∈ S.erase s, (X - C (x s')))

/-- linear-algebra extractor: the kernel on E is nonzero and every kernel vector gives g/p -/
def Ker {A : Type} [AddCommGroup A] [Module F A] (x : ι → F) (v : ι → R → F) (κ : ℕ) (W : ι → A)
    (E : Finset ι) (π : PG F R) : Prop :=
  (∃ l ∈ dual x κ E, l ≠ 0 ∧ ∑ s, l s • W s = 0) ∧
  ∀ l ∈ dual x κ E, ∑ s, l s • W s = 0 → cross π (pg x v E l) = 0

section
variable {B : Type} [CommRing B] [Algebra F B]
/-- <ψ, g(θ)> = y p(θ) -/
def Fit (θ : B) (ψ : R → B) (y : B) (π : PG F R) : Prop :=
  ∑ i, ψ i * aeval θ (π.2 i) = y * aeval θ π.1

/-- all places of θ have degree ≥ D -/
def Gen (F : Type) [Field F] [Algebra F B] (θ : B) (D : ℕ) : Prop :=
  ∀ h : F[X], h ≠ 0 → h.natDegree < D → IsUnit (aeval θ h)

/-- (<ψ,v> - y)/(x - θ) -/
noncomputable def quo (θ : B) (ψ : R → B) (y : B) (a : F) (w : R → F) : B :=
  (∑ i, w i • ψ i - y) * Ring.inverse (algebraMap F B a - θ)

variable {K0 : Type} [Field K0] [Algebra F K0]
noncomputable def Wd (x : ι → F) (v : ι → R → F) (ξ : K0) (φ : R → K0) (y0 : K0)
    (θ : B) (ψ : R → B) (y : B) (s : ι) : K0 × B :=
  (quo ξ φ y0 (x s) (v s), quo θ ψ y (x s) (v s))
end

noncomputable instance finLin {A G : Type} [AddCommGroup A] [Module F A] [Finite A]
    [AddCommGroup G] [Module F G] [Finite G] : Fintype (A →ₗ[F] G) :=
  @Fintype.ofFinite _ (Finite.of_injective _ DFunLike.coe_injective)

/-- the column check z(x) = γ(Wd(x,v)) -/
def Chk {A G : Type} [AddCommGroup A] [Module F A] [AddCommGroup G] [Module F G] {κ : ℕ}
    (x : ι → F) (W : ι → A) (γ : A →ₗ[F] G) (z : Fin κ → G) (s : ι) : Prop :=
  ∑ t : Fin κ, x s ^ (t : ℕ) • z t = γ (W s)

/-- The conclusion of deep_pin_sound for a pin generator (ξ, φ) : Ω → K0 × K0^r; G = F^η. -/
def PinOK (G : Type) [AddCommGroup G] [Module F G] [Finite G] {K0 Ω : Type} [Field K0] [Algebra F K0]
    [Finite K0] [Fintype Ω] (ξ : Ω → K0) (φ : Ω → R → K0) (x : ι → F) (v : ι → R → F)
    (κ a D' σ0 : ℕ) (εp εg : ℚ) : Prop :=
  ∃ bad : Ω → Prop, Pr bad ≤ εp ∧ ∀ ω, ¬ bad ω → ∀ y0 : K0, ∃ π : PG F R, Red π ∧ nrm κ π ≤ σ0 ∧
    ∀ (B : Type) [CommRing B] [Algebra F B] [Finite B] (θ : B) (ψ : R → B) (y : B), Gen F θ D' →
      Pr (fun γ : (K0 × B) →ₗ[F] G => ∃ (z : Fin κ → G) (E : Finset ι), Tr x E ∧ E.card = a ∧
        (∀ s ∈ E, Chk x (Wd x v (ξ ω) (φ ω) y0 θ ψ y) γ z s) ∧
        ¬ (Fit θ ψ y π ∧ Fit (ξ ω) (φ ω) y0 π ∧
            Ker x v κ (Wd x v (ξ ω) (φ ω) y0 θ ψ y) E π)) ≤ εg
end DeepPin
