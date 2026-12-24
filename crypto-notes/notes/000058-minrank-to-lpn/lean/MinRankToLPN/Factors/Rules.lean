import MinRankToLPN.Conventions

/-!
# Small rules for laws that look uniform, and for contractions
-/

noncomputable section
namespace MinRankToLPN.Factors
open Complexity PlainMinRank Module
open Fintype (card)

section
variable {Ω V W : Type} [AddCommGroup V] [AddCommGroup W] {𝒟 : Tests} {ε δ : ℝ}

/-- Coins can be fixed. -/
theorem near_bind (coins : Law Ω) {μ : Ω → Law V} {ν : Law V} (h : ∀ ω, 𝒟.Near ε (μ ω) ν) : 𝒟.Near ε (coins.bind μ) ν :=
  (Tests.Near.bind coins fun ω _ => h ω).congr rfl (coins.bind_const ν)

/-- A few values of the coins may be bad. -/
theorem near_bind_of_mostly (coins : Law Ω) {μ : Ω → Law V} {ν : Law V} {good : Ω → Prop} (nonneg : 0 ≤ ε)
    (bad : (coins.pr fun ω => ¬good ω) ≤ δ) (h : ∀ ω, good ω → 𝒟.Near ε (μ ω) ν) : 𝒟.Near (ε + δ) (coins.bind μ) ν := by
  intro D hD a ha
  have bounds (ρ : Law V) : 0 ≤ (ρ.ex fun x => D (a x)) ∧ (ρ.ex fun x => D (a x)) ≤ 1 :=
    ⟨ρ.ex_nonneg _ fun _ => (𝒟.bounded D hD _).1, ρ.ex_le_const fun _ => (𝒟.bounded D hD _).2⟩
  rw [← coins.bind_const ν, Law.ex_bind, Law.ex_bind, ← Law.ex_sub]
  refine (coins.abs_ex_le _).trans (le_trans (coins.ex_le_add_pr (bad := fun ω => ¬good ω) nonneg (fun ω => ?_)
    fun ω hω => h ω (not_not.1 hω) D hD a ha) (by linarith))
  have := bounds (μ ω)
  have := bounds ν
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- A law can be repaired on a rare event. -/
theorem exists_near_forall {μ ν : Law V} {good : V → Prop} (h : 𝒟.Near ε μ ν) (bad : (μ.pr fun x => ¬good x) ≤ δ) {x₀ : V}
    (h₀ : good x₀) : ∃ μ' : Law V, 𝒟.Near (δ + ε) μ' ν ∧ ∀ x ∈ μ'.support, good x := by
  classical
  refine ⟨μ.map fun x => if good x then x else x₀, (Tests.Near.of_agree (Y := fun x => x)
    ((μ.pr_mono fun x ne hx => ne (ite_eq_left hx)).trans bad)).trans h, fun x hx => ?_⟩
  obtain ⟨x, -, rfl⟩ := Law.mem_support_map.1 hx
  split_ifs with hx
  exacts [hx, h₀]

/-- The rule (Masking). -/
theorem near_unif_map [Finite V] [Finite W] {μ : Law V} (h : 𝒟.Near ε μ (unif V)) (f : V → W)
    (add : ∀ x y, f (x + y) = f x + f y) (onto : Function.Surjective f) : 𝒟.Near ε (μ.map f) (unif W) :=
  (h.map f ((AffineIn.refl _).additive f add)).congr rfl (law_of_surjective (.mk' f add) onto)

theorem near_unif_add [Finite V] {μ : Law V} (h : 𝒟.Near ε μ (unif V)) (c : V) : 𝒟.Near ε (μ.map (· + c)) (unif V) :=
  (h.map (· + c)).congr rfl (law_add_right c)

theorem unif_bind_add [Finite V] (c : V) (f : V → Law Ω) : ((unif V).bind fun x => f (x + c)) = (unif V).bind f :=
  congrArg (·.bind f) (law_add_right c)

end

/-! `codeword T x` is the contraction of the first index of `T` with the binary vector `x`. -/

variable {X ι V : Type} [Fintype X] [AddCommGroup V] [Module F2 V]

theorem codeword_at (T : X → ι → V) (x : X → F2) (k : ι) : codeword T x k = codeword (fun i => T i k) x := by
  simp only [codeword, Finset.sum_apply, Pi.smul_apply]

theorem codeword_fun_add (T T' : X → V) (x : X → F2) : codeword (fun i => T i + T' i) x = codeword T x + codeword T' x :=
  codeword_add_left T T' x

theorem codeword_codeword [Fintype ι] (T : X → V) (G : ι → X → F2) (z : ι → F2) :
    codeword T (codeword G z) = codeword (fun k => codeword T (G k)) z :=
  map_codeword (Fintype.linearCombination F2 T).toAddMonoidHom G z

theorem codeword_eq_dotProduct (v x : X → F2) : codeword v x = v ⬝ᵥ x := dotProduct_comm x v

theorem codeword_smul_const (c x : X → F2) (v : V) : codeword (fun i => c i • v) x = (c ⬝ᵥ x) • v := by
  simp only [codeword, dotProduct, Finset.sum_smul, smul_smul, mul_comm]

end MinRankToLPN.Factors
