import PlainMinRank.Rules.Tests
import Shared.Quantum.Circuits.Indist

/-!
# From circuits to tests, and back

An affine map between strings of polynomial length has a circuit of polynomial size. So, up to a polynomial factor in the size,
it makes no difference whether a circuit is given such a map for free. This is the only place where the kind of circuit matters,
and it is all that Corollary 18.1(b) needs.
-/

noncomputable section
namespace PlainMinRank
open Complexity Cryptography Shared.Quantum

namespace Circuits
variable {𝒞 : Circuits} {Ω X Y V : Type} [Bits X] [Bits Y] [AddCommGroup V] [Bits V] [LinearBits V] {S S' s : ℕ} {ε ε' : ℝ}

/-- Some circuit of this kind and of size `S` accepts each `x` with probability `φ x`. -/
def Accepts (𝒞 : Circuits) (S : ℕ) (φ : X → ℝ) : Prop :=
  match 𝒞 with
  | .classical => ∃ D : X → F2, HasCirc D S ∧ φ = fun x => if D x = 1 then 1 else 0
  | .quantum G _ advice => ∃ D : X → Law F2, HasQCirc G advice D S ∧ φ = fun x => (D x).pr (· = 1)

theorem Accepts.bounded {φ : X → ℝ} (h : 𝒞.Accepts S φ) (x : X) : 0 ≤ φ x ∧ φ x ≤ 1 := by
  cases 𝒞 <;> obtain ⟨D, -, rfl⟩ := h
  · dsimp only
    split_ifs <;> simp
  · exact ⟨Law.pr_nonneg _ _, Law.pr_le_one _ _⟩

theorem Accepts.mono {φ : X → ℝ} (h : 𝒞.Accepts S φ) (le : S ≤ S') : 𝒞.Accepts S' φ := by
  cases 𝒞 <;> exact Exists.imp (fun _ h => ⟨h.1.mono le, h.2⟩) h

/-- Every kind of circuit can first run a Boolean circuit. -/
theorem Accepts.comp {φ : Y → ℝ} {f : X → Y} (h : 𝒞.Accepts S φ) (hf : HasCirc f s) :
    𝒞.Accepts (S + 9 * s + 4 * len Y) fun x => φ (f x) := by
  rcases 𝒞 with _ | ⟨G, hG, advice⟩ <;> obtain ⟨D, hD, rfl⟩ := h
  · exact ⟨_, (hD.comp hf).mono (by omega), rfl⟩
  · exact ⟨_, hD.comp hG.contains hf, rfl⟩

theorem indist_iff {μ ν : Law X} : 𝒞.Indist μ ν S ε ↔ ∀ φ, 𝒞.Accepts S φ → |μ.ex φ - ν.ex φ| ≤ ε := by
  cases 𝒞
  · simp only [Indist, Cryptography.Indist, Law.pr_eq]
    exact ⟨fun h _ ⟨D, hD, e⟩ => e ▸ h D hD, fun h D hD => h _ ⟨D, hD, rfl⟩⟩
  · exact ⟨fun h _ ⟨D, hD, e⟩ => e ▸ h D hD, fun h D hD => h _ ⟨D, hD, rfl⟩⟩

namespace Indist
variable {μ ν ρ : Law X}

theorem mono (h : 𝒞.Indist μ ν S ε) (hS : S' ≤ S) (hε : ε ≤ ε') : 𝒞.Indist μ ν S' ε' :=
  indist_iff.2 fun φ hφ => (indist_iff.1 h φ (hφ.mono hS)).trans hε

theorem symm (h : 𝒞.Indist μ ν S ε) : 𝒞.Indist ν μ S ε :=
  indist_iff.2 fun φ hφ => (abs_sub_comm _ _).trans_le (indist_iff.1 h φ hφ)

theorem trans (h : 𝒞.Indist μ ν S ε) (h' : 𝒞.Indist ν ρ S ε') : 𝒞.Indist μ ρ S (ε + ε') :=
  indist_iff.2 fun φ hφ => (abs_sub_le _ _ _).trans (add_le_add (indist_iff.1 h φ hφ) (indist_iff.1 h' φ hφ))

theorem congr {μ' ν' : Law X} (h : 𝒞.Indist μ ν S ε) (hμ : μ = μ') (hν : ν = ν') : 𝒞.Indist μ' ν' S ε := hμ ▸ hν ▸ h

theorem of_close (h : Close ε μ ν) : 𝒞.Indist μ ν S ε := by
  cases 𝒞
  exacts [fun _ _ => h _, h.qIndist]

theorem map {f : X → Y} (h : 𝒞.Indist μ ν S' ε) (hf : HasCirc f s) (size : S + 9 * s + 4 * len Y ≤ S') :
    𝒞.Indist (μ.map f) (ν.map f) S ε := indist_iff.2 fun _ hφ => indist_iff.1 h _ ((hφ.comp hf).mono size)

theorem bind (coins : Law Ω) {μ ν : Ω → Law X} (h : ∀ ω, 𝒞.Indist (μ ω) (ν ω) S ε) :
    𝒞.Indist (coins.bind μ) (coins.bind ν) S ε :=
  indist_iff.2 fun φ hφ => coins.abs_ex_sub_le_const fun ω => indist_iff.1 (h ω) φ hφ

end Indist

/-- The circuits of size `S` that read at most `S` bits, as a class of attackers. -/
def tests (𝒞 : Circuits) (S : ℕ) : Tests where
  attackers := insert 0 {D | ∃ (X : Type) (_ : AddCommGroup X) (_ : Bits X) (_ : LinearBits X) (φ : X → ℝ) (e : (ℕ → F2) →+ X),
    len X ≤ S ∧ 𝒞.Accepts S φ ∧ D = fun x => φ (e x)}
  nonempty := ⟨0, .inl rfl⟩
  bounded := by
    rintro _ (rfl | ⟨X, _, _, _, φ, e, -, h, rfl⟩) x
    exacts [⟨le_rfl, zero_le_one⟩, h.bounded _]

theorem Indist.near {μ ν : Law V} (h : 𝒞.Indist μ ν S' ε) (hε : 0 ≤ ε) (size : 14 * (len V + 1) * S ≤ S') :
    (𝒞.tests S).Near ε μ ν := by
  rintro _ (rfl | ⟨X, _, _, _, φ, e, short, hφ, rfl⟩) a ha
  · simpa using hε
  obtain ⟨ℓ, c, eq⟩ := ha.additive e (map_add e)
  have : IsAffine fun x => e (a x) := funext eq ▸ (IsAffine.of_additive (map_add ℓ)).add (by fun_prop)
  refine indist_iff.1 h _ ((hφ.comp this.hasCirc).mono (le_trans ?_ size))
  nlinarith [Nat.mul_le_mul_right (len V) short, Nat.zero_le (len V * S)]

theorem _root_.PlainMinRank.Tests.Near.indist {μ ν : Law V} (h : (𝒞.tests S').Near ε μ ν) (size : S ≤ S')
    (short : len V ≤ S') : 𝒞.Indist μ ν S ε := by
  refine indist_iff.2 fun φ hφ => ?_
  obtain ⟨n, ⟨position⟩⟩ := Finite.exists_equiv_fin (Idx V)
  let read : (ℕ → F2) →+ V := .mk' (fun x => (bitsEquiv V).symm fun i => x (position i)) fun x y =>
    Faithful.inj (funext fun i => by simp only [bits, LinearBits.bit_add, bit_bitsEquiv_symm, Pi.add_apply])
  let write (x : V) (j : ℕ) : F2 := if h : j < n then bit (position.symm ⟨j, h⟩) x else 0
  have inverse (x : V) : read (write x) = x := Faithful.inj <|
    funext fun i => (bit_bitsEquiv_symm i _).trans (by simp [write, bits])
  simpa only [inverse] using h _ (.inr ⟨V, _, _, ‹_›, φ, read, short, hφ.mono size, rfl⟩) write
    ((AffineIn.refl _).additive write fun x y => funext fun j => by by_cases h : j < n <;> simp [write, h, LinearBits.bit_add])

end Circuits
end PlainMinRank
