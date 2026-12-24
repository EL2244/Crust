import MinRankToLPN.Conventions.Degree
import Shared.Probability.Part

/-!
# Pseudorandom generators of constant degree

A generator is a random polynomial map whose value at a uniform point looks uniform, even to someone who knows the map. When
generators are composed, their degrees multiply.
-/

noncomputable section
namespace MinRankToLPN.Labels
open Complexity Cryptography PlainMinRank Conditioning

variable {J : Type} [Fintype J] {n k d e : ℕ} {𝒟 : Tests} {ε ε' : ℝ}

/-- The random map `G` has degree at most `d`, and its value at a uniform point looks uniform given the map. -/
structure IsGenerator (𝒟 : Tests) (ε : ℝ) (d : ℕ) (G : Law (Str n → J → F2)) : Prop where
  degree : ∀ f ∈ G.support, DegLE f d
  near : 𝒟.Near ε (G.bind fun f => law fun x => (f, f x)) (G.prod (unif _))

/-- Substituting polynomials for the variables of a polynomial. -/
theorem degLE_subst {α V : Type} [Bits α] [AddCommGroup V] [Module F2 V] {g : Str n → V} {f : α → Str n} (hg : DegLE g d)
    (hf : ∀ i, DegLE (fun x => f x i) e) : DegLE (fun x => g (f x)) (d * e) := hg.comp fun i => hf i.1

/-- An entry of the map is one bit of the challenge. -/
theorem degLE_entry (x : Str n) (j : J) : DegLE (fun p : (Str n → J → F2) × (J → F2) => p.1 x j) 1 :=
  DegLE.bit (α := (Str n → J → F2) × (J → F2)) (Sum.inl ⟨x, j, ()⟩)

/-- So is a bit of the output. -/
theorem degLE_output (j : J) : DegLE (fun p : (Str n → J → F2) × (J → F2) => p.2 j) 1 :=
  DegLE.bit (α := (Str n → J → F2) × (J → F2)) (Sum.inr ⟨j, ()⟩)

/-- A generator that does not stretch. -/
theorem isGenerator_prefix (le : k ≤ n) (hε : 0 ≤ ε) : IsGenerator 𝒟 ε 1 (.pure fun (x : Str n) i => x (Fin.castLE le i)) where
  degree f hf := by
    rw [Law.support_pure, Finset.mem_singleton] at hf
    exact hf ▸ degLE_pi.2 fun _ => DegLE.apply _
  near := .of_eq hε (law_comp (law_restrict (Fin.castLE_injective le)) fun y => (fun (x : Str n) i => x (Fin.castLE le i), y))

/-- Replace the output of the inner generator by a uniform string, and then that of the outer one. The first step has to evaluate the
outer generator, so it is not affine. -/
theorem IsGenerator.comp {G : Law (Str n → Str k)} {G' : Law (Str k → J → F2)} (outer : IsGenerator 𝒟 ε' e G')
    (inner : IsGenerator (afterDegree e 𝒟) ε d G) :
    IsGenerator 𝒟 (ε + ε') (e * d) (G'.bind fun g => G.map fun f x => g (f x)) where
  degree := by
    simp only [Law.mem_support_map, Law.mem_support_bind]
    rintro _ ⟨g, hg, f, hf, rfl⟩
    exact degLE_subst (outer.degree g hg) (degLE_pi.1 (inner.degree f hf))
  near := by
    have first := Tests.Near.bind G' fun g hg =>
      near_map_of_degLE inner.near (f := fun p => (fun x => g (p.1 x), g p.2)) <| (degLE_pair
        (degLE_pi.2 fun x => degLE_subst (outer.degree g hg) (degLE_entry x))
        (degLE_subst (outer.degree g hg) degLE_output)).mono (mul_one e).le
    exact first.trans ((outer.near.process G (fun f p => (fun x => p.1 (f x), p.2)) fun f =>
      (AffineIn.refl _).additive (fun p : (Str k → J → F2) × (J → F2) => (fun x => p.1 (f x), p.2)) fun _ _ => rfl).congr
        (Law.bind_comm G G' fun f g => law fun z => (fun x => g (f x), g z))
        (Law.bind_comm G G' fun f g => law fun y : J → F2 => (fun x => g (f x), y)))

end MinRankToLPN.Labels
