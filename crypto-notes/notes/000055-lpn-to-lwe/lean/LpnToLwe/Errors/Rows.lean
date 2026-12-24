import LpnToLwe.Basic.Instances
import LpnToLwe.Basic.TwoCopies
import Shared.Cryptography.Definitions.NoisyEquations
import Shared.Probability.Birthday
import Shared.Probability.Part

/-!
# A system as a list of equations

Given a hidden parameter `θ`, such as the secret, the equations of a system are independent. This file has the four
things that we do to such a system: change each equation separately, make the secret uniform, keep a few random
equations, and condition on an event of `θ`.
-/

noncomputable section
namespace LpnToLwe
open Matrix Function Fintype

variable {R X Y Θ Ξ ι ι' κ κ' : Type} [CommRing R] [Finite R] [AddCommGroup X] [Finite X] [AddCommGroup Y] [Finite Y]
  [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] {S : ℕ} {ε δ : ℝ} {ρ : Law Θ}

/-- One equation `(a, ⟨a, x⟩ + e)`, with a uniform `a` and an error from `χ`. -/
def equation (x : κ → R) (χ : Law R) : Law ((κ → R) × R) := χ.bind fun e => law fun a : κ → R => (a, a ⬝ᵥ x + e)

/-- LWE with `k` unknowns, `m` equations and independent errors from `χ` is pseudorandom. -/
def HardLWE (S : ℕ) (ε : ℝ) (k m : ℕ) (χ : Law R) : Prop :=
  ((unif (Fin k → R)).bind fun x => (equation x χ).iid (Fin m)) ≋[S, ε] unif _

/-- A matrix and a right-hand side, row by row. -/
def rows : Matrix ι κ R × (ι → X) ≃+ (ι → (κ → R) × X) where
  toFun p i := (p.1 i, p.2 i)
  invFun r := (fun i => (r i).1, fun i => (r i).2)
  map_add' _ _ := rfl

theorem system_map_rows (ρ : Law ((κ → R) × (ι → R))) :
    (system ρ).map rows = ρ.bind fun p => Law.pi fun i => equation p.1 (.pure (p.2 i)) :=
  Law.bind_congr ρ fun p => law_pi_eq_pi fun i (a : κ → R) => (a, a ⬝ᵥ p.1 + p.2 i)

theorem lwe_map_rows {q : ℕ} [NeZero q] (k m : ℕ) (χ : Law (ZMod q)) :
    (Cryptography.lwe q k m χ).sample.map rows = (unif _).bind fun x => (equation x χ).iid (Fin m) := by
  have : (Cryptography.lwe q k m χ).sample = system ((unif _).prod (χ.iid (Fin m))) :=
    Law.bind_comm (unif (Matrix (Fin m) (Fin k) (ZMod q))) ((unif (Fin k → ZMod q)).prod (χ.iid (Fin m)))
      fun A p => .pure (A, A *ᵥ p.1 + p.2)
  rw [this, system_map_rows]
  exact Law.bind_congr (unif (Fin k → ZMod q)) fun x => (Law.pi_bind (fun _ => χ) fun _ e => equation x (.pure e)).symm

theorem equation_unif (x : κ → R) : equation x (unif R) = unif _ := by
  rw [unif_prod]
  exact (Law.bind_comm _ _ _).trans (Law.bind_congr _ fun a => law_comp (law_add_left (a ⬝ᵥ x)) (Prod.mk a))

/-- An isomorphism keeps a distribution pseudorandom. -/
theorem AffIndist.map_equiv {μ : Law X} (h : μ ≋[S, ε] unif X) (e : X ≃+ Y) : μ.map e ≋[S, ε] unif Y :=
  (h.map e (.of_hom e.toAddMonoidHom)).congr rfl (law_bijective e.bijective)

/-- Apply to each row an affine map with coins of its own. -/
theorem AffIndist.rowwise {ν : Θ → ι → Law X} {ν' : Θ → ι → Law Y} (h : (ρ.bind fun θ => Law.pi (ν θ)) ≋[S, ε] unif _)
    (coins : Law Ξ) (f : Ξ → X → Y) (hf : ∀ ξ, Affine (f ξ))
    (real : ∀ θ i, (coins.bind fun ξ => (ν θ i).map (f ξ)) = ν' θ i)
    (uniform : (coins.bind fun ξ => (unif X).map (f ξ)) = unif Y) :
    (ρ.bind fun θ => Law.pi (ν' θ)) ≋[S, ε] unif _ := by
  have each (μ : ι → Law X) : ((Law.pi μ).bind fun x => (coins.iid ι).map fun ξ i => f (ξ i) (x i)) =
      Law.pi fun i => coins.bind fun ξ => (μ i).map (f ξ) := by
    rw [Law.pi_bind]
    exact (Law.bind_comm _ _ _).trans (Law.bind_congr _ fun ξ => (Law.pi_map μ fun i => f (ξ i)).symm)
  refine (h.reduce (coins.iid ι) (fun ξ x i => f (ξ i) (x i)) fun ξ => .pi fun i => (hf _).comp (.apply i)).congr ?_ ?_
  · simp only [Law.bind_bind, each, real]
  · rw [unif_pi, each, uniform, ← unif_pi]

/-- Add uniform columns and then a uniform vector to the secret. The new secret is independent of the errors. -/
theorem AffIndist.uniform_secret {x : Θ → κ → R} {χ : Θ → ι → Law R}
    (h : (ρ.bind fun θ => Law.pi fun i => equation (x θ) (χ θ i)) ≋[S, ε] unif _) (longer : card κ ≤ card κ') :
    (ρ.bind fun θ => (unif (κ' → R)).bind fun x => Law.pi fun i => equation x (χ θ i)) ≋[S, ε] unif _ := by
  obtain ⟨f, hf⟩ := Embedding.nonempty_of_card_le longer
  let change (x₀ a' : κ' → R) (q : (κ → R) × R) := (Function.extend f q.1 a', q.2 + Function.extend f q.1 a' ⬝ᵥ x₀)
  have affine (x₀ a') : Affine (change x₀ a') := by
    have entry (c) : Affine fun q : (κ → R) × R => Function.extend f q.1 a' c := by
      unfold Function.extend
      split_ifs <;> fun_prop
    exact (Affine.pi entry).prodMk (Affine.id.snd.add (.sum _ fun c => (entry c).mul_const _))
  have changes (x₀) (x : κ → R) (χ : Law R) :
      ((unif (κ' → R)).bind fun a' => (equation x χ).map (change x₀ a')) = equation (Function.extend f x 0 + x₀) χ := by
    simp only [equation, Law.bind_map, law_map]
    rw [Law.bind_comm]
    refine Law.bind_congr χ fun e => ?_
    rw [← law_comp (law_extend hf), law_prod]
    refine Law.bind_congr _ fun a' => law_congr fun a => Prod.ext rfl ?_
    have : a ⬝ᵥ x = Function.extend f a a' ⬝ᵥ Function.extend f x 0 :=
      sum_of_injective f hf _ _ (fun c hc => by simp [extend_apply' x _ c hc]) fun c => by simp [hf.extend_apply]
    simp only [change, dotProduct_add, ← this]
    abel
  have shifted (x₀ : κ' → R) := h.rowwise (unif (κ' → R)) (change x₀) (affine x₀) (fun θ i => changes x₀ (x θ) (χ θ i))
    (by rw [← equation_unif 0, changes, equation_unif])
  refine (AffIndist.bind (unif (κ' → R)) shifted).congr ?_ (Law.bind_const _ _)
  rw [Law.bind_comm]
  refine Law.bind_congr ρ fun θ => ?_
  conv_rhs => rw [← law_add_left (Function.extend f (x θ) 0), law_bind]

/-- A few random rows are nearly always distinct, and are then independent samples of the average row. -/
theorem close_subsample {A : Type} [Nonempty ι] (ν : ι → Law A) : Close (card ι' ^ 2 / card ι)
    ((Law.pi ν).bind fun x => (unif (ι' → ι)).map fun I k => x (I k)) (((unif ι).bind ν).iid ι') := by
  have := (Close.of_bad (unif (ι' → ι)) (bad := fun I => ¬Injective I)
    fun I hI => Law.pi_map_comp ν (not_not.1 hI)).mono pr_not_injective
  rw [Law.iid, Law.pi_bind, ← unif_pi]
  exact (congrArg (Close _ · _) (Law.bind_comm _ _ _)).mp this

/-- Keep a few random rows. -/
theorem AffIndist.subsample [Nonempty ι] {ν : Θ → ι → Law X} (h : (ρ.bind fun θ => Law.pi (ν θ)) ≋[S, ε] unif _)
    (ι' : Type) [Fintype ι'] :
    (ρ.bind fun θ => ((unif ι).bind (ν θ)).iid ι') ≋[S, ε + 2 * (card ι' ^ 2 / card ι)] unif _ := by
  have kept := h.reduce (unif (ι' → ι)) fun I x k => x (I k)
  have uniform := close_subsample (ι' := ι') fun _ : ι => unif X
  rw [Law.bind_const, ← unif_fun, ← unif_pi] at uniform
  exact (((Close.bind ρ fun θ => close_subsample (ν θ)).symm.affIndist.trans kept).trans uniform.affIndist).le
    (le_of_eq (by ring))

/-- Half of the rows stay pseudorandom when we condition the hidden parameter. -/
theorem AffIndist.cond_half {ν : Θ → Law X} (h : (ρ.bind fun θ => (ν θ).iid (ι ⊕ ι)) ≋[2 * S + 1, ε] unif _)
    {E : Θ → Prop} (hE : 0 < ρ.pr E) (hδ : 0 ≤ δ) (likely : 3 * ε ≤ δ ^ 2 * ρ.pr E) :
    ((ρ.cond E).bind fun θ => (ν θ).iid ι) ≋[S, δ] unif _ := by
  let halves (x : ι ⊕ ι → X) := (fun i => x (.inl i), fun i => x (.inr i))
  have split (μ : Law X) : (μ.iid (ι ⊕ ι)).map halves = (μ.iid ι).prod (μ.iid ι) := by
    rw [Law.iid, Law.pi_sumElim]; rfl
  refine AffIndist.cond ((h.map halves fun _ _ _ => rfl).congr (Law.bind_congr ρ fun θ => split _) ?_) hE hδ likely
  rw [unif_fun, split, ← unif_fun]

/-! ## Changing the errors -/

variable {k m : ℕ} {χ χ' : Law R}

theorem close_equations (h : Close δ χ χ') (x : κ → R) (m : ℕ) :
    Close (m * δ) ((equation x χ).iid (Fin m)) ((equation x χ').iid (Fin m)) := by
  simpa only [card_fin] using (show Close δ (equation x χ) (equation x χ') from h.bind_left _).iid (Fin m)

theorem HardLWE.of_close (h : HardLWE S ε k m χ) (close : Close δ χ' χ) : HardLWE S (m * δ + ε) k m χ' :=
  (Close.bind _ fun x => close_equations close x m).affIndist.trans h

/-- Multiplying an equation by a sign and adding a constant does the same to its error. -/
theorem equation_map_sign {σ : R} (hσ : σ * σ = 1) (c : R) (x : κ → R) (χ : Law R) :
    ((equation x χ).map fun q => (σ • q.1, c + σ * q.2)) = equation x (χ.map (c + σ * ·)) := by
  have flips : Involutive fun a : κ → R => σ • a := fun a => by simp [smul_smul, hσ]
  refine Law.bind_congr χ fun e => Eq.trans (law_congr fun a => ?_) (law_comp (law_bijective flips.bijective) _)
  simp only [smul_dotProduct, smul_eq_mul, mul_add, add_left_comm]

/-- Each error can be added to a random offset `z`, with a sign `σ z` that depends on the offset. -/
theorem HardLWE.signed_offset (h : HardLWE S ε k m χ) (offset : Law R) {σ : R → R} (sign : ∀ z, σ z * σ z = 1) :
    HardLWE S ε k m (offset.bind fun z => χ.map (z + σ z * ·)) := by
  let change (z : R) (q : (Fin k → R) × R) := (σ z • q.1, z + σ z * q.2)
  have changes (x χ) : (offset.bind fun z => (equation x χ).map (change z)) =
      equation x (offset.bind fun z => χ.map (z + σ z * ·)) :=
    Law.bind_congr offset fun z => equation_map_sign (sign z) z x χ
  have spread (z : R) : (unif R).map (z + σ z * ·) = unif R :=
    have flips : Involutive (σ z * ·) := fun e => by simp only [← mul_assoc, sign, one_mul]
    (law_comp (law_bijective flips.bijective) (z + ·)).trans (law_add_left z)
  refine AffIndist.rowwise h offset change (fun _ => by fun_prop) (fun x _ => changes x χ) ?_
  rw [← equation_unif 0, changes]
  simp only [spread, Law.bind_const]

/-- More noise can be added. -/
theorem HardLWE.add_noise (h : HardLWE S ε k m χ) (π : Law R) : HardLWE S ε k m (π + χ) := by
  simpa only [one_mul, add_law] using h.signed_offset π (σ := fun _ => 1) fun _ => one_mul 1

end LpnToLwe
