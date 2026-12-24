import MinRankToLPN.Factors.Lists

/-!
# Uniform left factors

A product `α β` in a pad is replaced by a few products `Υ k * Z k` with uniform left factors, where `Z` is a list that carries `β`.
If `s` is the secret of the list, then `Υ k + s k * α` is uniform too, and `∑ (Υ k + s k * α) * Z k` differs from the new products
by `α β` and a thin term. So the new tensor is the old one plus a mask that is independent of it, once the lists look uniform. This is
the last sum of the paper's equation (10.5), with steps (2) and (3) of Section 10.6.
-/

noncomputable section
namespace MinRankToLPN.Factors
open Complexity PlainMinRank Module
open Fintype (card)

variable {K X A S B Y R κ : Type} [Field K] [Algebra F2 K] [Finite K] [Fintype X] [Finite A] [Fintype S] [Finite B] [Fintype Y]
  [Fintype R] [Fintype κ] {u f n n' w w' : ℕ} {𝒟 : Tests} {ε ε' : ℝ}

variable (K X A S B Y R u f) in
/-- There is a pad that is pseudorandom when all its coefficients are uniform. -/
def HasExtension (n w : ℕ) (𝒟 : Tests) (ε : ℝ) : Prop :=
  ∃ μ : Law (Pad K X A S B Y u f R), (∀ p ∈ μ.support, p.Thin n w) ∧
    𝒟.Near ε (μ.bind fun p => (unif _).bind fun Υ => (unif _).bind fun U => law fun P => p.tensor U P Υ) (unif _)

/-- The pad whose right factors are the lists `Z`, with the secrets `s`. -/
def Pad.withLists (p : Pad K X A S B Y u f R) (α : X → A × S × R → F2) (Z : S × R → κ → B → Y → K) (s : S × R → κ → F2) :
    Pad K X A S B Y u f (R × κ) where
  left := p.left
  Γ := p.Γ
  right ℓ k := Z (ℓ, k.1) k.2
  rest i := p.rest i + mix (fun ℓ ι b => codeword (Z (ℓ, ι)) (s (ℓ, ι)) b + p.right ℓ ι b) (α i)

omit [Finite K] [Fintype X] [Finite A] [Fintype S] [Finite B] [Fintype Y] in
/-- The new tensor is the old one plus a mask. -/
theorem Pad.tensor_withLists (p : Pad K X A S B Y u f R) (α Z) (s : S × R → κ → F2) (U P Υ) :
    (p.withLists α Z s).tensor U P Υ = p.tensor U P α + fun i => mix (fun ℓ (k : R × κ) => Z (ℓ, k.1) k.2)
      (Υ i + fun c => α i (c.1, c.2.1, c.2.2.1) * s (c.2.1, c.2.2.1) c.2.2.2) := by
  funext i
  have expand : mix (fun ℓ ι b => codeword (Z (ℓ, ι)) (s (ℓ, ι)) b + p.right ℓ ι b) (α i) =
      mix (fun ℓ (k : R × κ) => Z (ℓ, k.1) k.2) (fun c => α i (c.1, c.2.1, c.2.2.1) * s (c.2.1, c.2.2.1) c.2.2.2) +
        mix p.right (α i) := by
    funext c
    simp only [mix_apply, codeword, Fintype.sum_prod_type, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_add,
      Finset.smul_sum, mul_smul, Finset.sum_add_distrib]
  simp only [tensor, withLists, Pi.add_apply, expand, map_add]
  abel

/-- Lists make the left factors uniform. The number of products is multiplied by the length of a list. -/
theorem HasKeyedPad.hasExtension (pad : HasKeyedPad K X A S B Y R u f n w 𝒟 ε) (lists : HasLists K (S × R) B Y κ n' w' 𝒟 ε') :
    HasExtension K X A S B Y (R × κ) u f (n + n') (w + w') 𝒟 (ε' + ε) := by
  obtain ⟨Ω, μ, p, α, thin, near⟩ := pad
  choose ν near' carries using fun ω => lists fun o => (p ω).right o.1 o.2
  unfold Carries at carries
  choose! N' thin' s hs using carries
  refine ⟨μ.bind fun ω => (ν ω).map fun Z => (p ω).withLists (α ω) Z (s ω Z), ?_, ?_⟩
  · simp only [Law.mem_support_bind, Law.mem_support_map]
    rintro _ ⟨ω, -, Z, hZ, rfl⟩
    obtain ⟨N, hN, mem⟩ := thin ω
    exact ⟨_, hN.sup (thin' ω Z hZ), fun i c => Submodule.add_mem_sup (mem i c)
      (Submodule.sum_mem _ fun ι _ => Submodule.smul_of_tower_mem _ _ (hs ω Z hZ (c.2.1, ι) c.2.2))⟩
  simp only [Law.bind_bind, Law.map_bind]
  let old ω := (unif _).bind fun U => law fun P => (p ω).tensor U P (α ω)
  let mask (Z : S × R → κ → B → Y → K) (Υ : X → A × S × R × κ → F2) (i : X) := mix (fun ℓ (k : R × κ) => Z (ℓ, k.1) k.2) (Υ i)
  -- First the lists are replaced, and then the old tensor.
  have one := Tests.Near.bind μ fun ω _ => (near' ω).process' ((unif _).prod (old ω)) (fun Z c => c.2 + mask Z c.1) fun c =>
    .add (.const _) ((AffineIn.refl _).additive (mask · c.1) fun _ _ => by
      funext i a; simp only [mask, mix_apply, Pi.add_apply, smul_add, Finset.sum_add_distrib])
  have two := near_bind ((unif _).prod (unif _)) fun c => near_unif_add near (mask c.1 c.2)
  refine (one.trans (two.congr ?_ rfl)).congr (μ.bind_congr fun ω => (ν ω).bind_congr fun Z => ?_) rfl
  · exact Law.bind_comm ((unif _).prod (unif _)) μ fun c ω => (old ω).map (· + mask c.1 c.2)
  · exact (unif_bind_add (fun i c => α ω i (c.1, c.2.1, c.2.2.1) * s ω Z (c.2.1, c.2.2.1) c.2.2.2)
      fun Υ => (old ω).map (· + mask Z Υ)).symm.trans (Law.bind_congr _ fun Υ => (unif (X → Fin u → F2)).bind_congr fun U =>
        law_congr fun P => ((p ω).tensor_withLists (α ω) Z (s ω Z) U P Υ).symm)

end MinRankToLPN.Factors
