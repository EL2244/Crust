import PlantedClique.TensorPca.OneRun.NullRun
import PlantedClique.Gaussians.Density

/-!
# A real run is a weighted null run

Alice's signal reaches the core only by shifting `ξ = Y ψ`. The shift is `r √M ⟨φ, ψ⟩ c`, which has length about `r`. So
the cores of a real run are those of a null run, weighted by the likelihood ratio `W` of a short Gaussian shift.

This is the comparison that opens Section 14.7. The paper has a second factor `W'` for the rest of Alice's first
message. We leave that rest as it is, a spike `r √M c φᵀ` in fresh noise.
-/

noncomputable section

namespace PlantedClique.Pca

open CliqueToHypergraph Finset Matrix MeasureTheory

variable {Ω ι R C : Type} [MeasurableSpace Ω] [Fintype ι] [Fintype R] [Fintype C] {n t : ℕ} {s B : ℝ}

/-! ## One node -/

/-- The part `ξ` of a noisy matrix along a unit vector is independent of the rest, so the two can be drawn apart. -/
theorem withNoise_split {ψ : C → ℝ} (unit : l2Norm ψ = 1) (A : Matrix R C ℝ) : withNoise A
    = ((gaussian R).map (A *ᵥ ψ + ·)).bind fun ξ => (withNoise A).map fun Z => Z + vecMulVec (ξ - Z *ᵥ ψ) ψ := by
  have length : ∑ j, ψ j * ψ j = 1 := dotProduct_self_of_unit unit
  have fresh := gaussian_replace (read := fun (G : R × C → ℝ) i => ∑ j, G (i, j) * ψ j)
    (write := fun z q => z q.1 * ψ q.2)
    (fun G z => by simp only [dotProduct, Fintype.sum_prod_type, sum_mul, mul_assoc, mul_comm (z _)])
    fun z => by simp only [mul_assoc, ← mul_sum, length, mul_one]
  simp only [withNoise, gaussianMatrix]
  conv_lhs => rw [← fresh]
  flatten
  refine Random.bind_congr _ fun z => Random.bind_congr _ fun G => congrArg _ (Matrix.ext fun i j => ?_)
  simp [add_mulVec, vecMulVec_apply, mulVec, dotProduct, add_assoc]

/-- The rest of the core, once Alice's direction and `ξ` have been drawn. -/
private def rest (s : ℝ) (c ξ : Vec n (t + 1)) : Random (Core n t) :=
  (sphere _).bind fun d => (withNoise (s • vecMulVec d ξ)).bind fun X =>
    (turns (polar X *ᵥ c) d).map fun Us => ⟨ξ, d, X, c, Us⟩

@[fun_prop] private theorem measurable_rest {c ξ : Ω → Vec n (t + 1)} (hc : Measurable c) (hξ : Measurable ξ) :
    Measurable fun ω => rest s (c ω) (ξ ω) := by
  unfold rest; fun_prop

/-- In a null run, Alice can just as well draw her direction first. -/
private theorem core_eq_rest : core n t s = (sphere _).bind fun c => (gaussian _).bind (rest s c) := by
  have first : core n t s = (sphere _).bind fun c => (reply n t s).bind fun (ξ, d, X) =>
      (turns (polar X *ᵥ c) d).map fun Us => ⟨ξ, d, X, c, Us⟩ := by
    rw [Random.bind_comm (sphere _) _]
    simp only [core, talk]
    flatten
  rw [first, reply]
  unfold rest
  flatten

/-- The core of a real run, in which `ξ` is shifted by `δ c`. -/
private def shiftedCore (n t : ℕ) (s δ : ℝ) : Random (Core n t) :=
  (sphere _).bind fun c => ((gaussian _).map (δ • c + ·)).bind (rest s c)

/-- A conversation is its core, and the rest of Alice's first message drawn afterwards. -/
private theorem conversation_eq {ψ : C → ℝ} (unit : l2Norm ψ = 1) (φ : C → ℝ) : conversation n t s φ ψ
    = (shiftedCore n t s (√((n : ℝ) ^ (t + 1)) * φ ⬝ᵥ ψ)).bind fun ω =>
      (withNoise (√((n : ℝ) ^ (t + 1)) • vecMulVec ω.c φ)).map fun Z => ω.outcome ψ Z := by
  have reads (ξ : Vec n (t + 1)) (Z : Matrix _ C ℝ) : (Z + vecMulVec (ξ - Z *ᵥ ψ) ψ) *ᵥ ψ = ξ := by
    rw [add_mulVec, rankOne_mulVec, dotProduct_self_of_unit unit, one_smul, add_sub_cancel]
  rw [shiftedCore, Random.bind_bind _]
  refine Random.bind_congr _ fun c => ?_
  rw [withNoise_split unit, smul_mulVec, rankOne_mulVec, smul_smul]
  unfold rest
  flatten
  -- Bob reads only `ξ`. So the rest of the message can wait for his direction, for his reply and for the turns.
  simp only [reads]
  refine Random.bind_congr _ fun g => (Random.bind_comm _ _).trans ?_
  refine Random.bind_congr _ fun d => (Random.bind_comm _ _).trans ?_
  exact Random.bind_congr _ fun X => Random.bind_comm _ _

variable [NeZero n]

/-- The likelihood ratio of the cores is that of the shift, since all later draws follow the same rules. -/
private theorem hasDensity_shiftedCore (δ : ℝ) :
    (shiftedCore n t s δ).HasDensity (core n t s) fun ω => shiftDensity δ (ω.c ⬝ᵥ ω.ξ) 1 := by
  rw [core_eq_rest]
  refine .after (fun _ => (Real.exp_pos _).le) <| ae_sphere.mono fun c unit =>
    (Random.hasDensity_shift δ c).before (fun _ => (Real.exp_pos _).le) fun ξ => ?_
  rw [dotProduct_self_of_unit unit]
  exact Random.ae_bind <| ae_of_all _ fun d => Random.ae_bind <| ae_of_all _ fun X =>
    Random.ae_map_of (ae_of_all _ fun _ => rfl)

/-! ## All nodes -/

/-- The numbers `⟨c, ξ⟩`, which are all that the cores show of Alice's signal. -/
def readings (ω : ι → Core n t) (u : ι) : ℝ := (ω u).c ⬝ᵥ (ω u).ξ

/-- The matrices `± a c φᵀ` of all nodes, with the signs `σ`, as one vector. -/
def spikes (σ : ι → Bool) (a : ℝ) (c : ι → R → ℝ) (φ : ι → C → ℝ) (q : ι × R × C) : ℝ :=
  sgn (σ q.1) * a * c q.1 q.2.1 * φ q.1 q.2.2

/-- The outcomes at all nodes, given their cores and the rest of Alice's first messages. -/
def outcomes (ω : ι → Core n t) (ψ : ι → C → ℝ) (Z : ι × Fin (n ^ (t + 1)) × C → ℝ) (u : ι) : Outcome n t C :=
  (ω u).outcome (ψ u) (slice Z u)

section

omit [Fintype ι] [Fintype R] [NeZero n]

@[fun_prop] theorem measurable_readings {ω : Ω → ι → Core n t} (hω : Measurable ω) :
    Measurable fun a => readings (ω a) := by
  unfold readings; fun_prop

omit [Fintype C] in
@[fun_prop] theorem measurable_spikes (σ : ι → Bool) (a : ℝ) {c : Ω → ι → R → ℝ} {φ : Ω → ι → C → ℝ}
    (hc : Measurable c) (hφ : Measurable φ) : Measurable fun ω => spikes σ a (c ω) (φ ω) := by
  unfold spikes; fun_prop

@[fun_prop] theorem measurable_outcomes {ω : Ω → ι → Core n t} {ψ : Ω → ι → C → ℝ}
    {Z : Ω → ι × Fin (n ^ (t + 1)) × C → ℝ} (hω : Measurable ω) (hψ : Measurable ψ) (hZ : Measurable Z) :
    Measurable fun a => outcomes (ω a) (ψ a) (Z a) := by
  unfold outcomes; fun_prop

end

/-- In a null run the readings are independent standard Gaussians. -/
theorem core_map_readings : ((core n t s).iid ι).map readings = gaussian ι := by
  let normal : Random ℝ := ⟨stdNormal, inferInstance⟩
  have one : (core n t s).map (fun ω => ω.c ⬝ᵥ ω.ξ) = normal := by
    rw [core_eq_rest]
    unfold rest
    flatten
    refine (Random.bind_congr_ae (ae_sphere.mono fun c unit => ?_)).trans (Random.bind_const (sphere _) normal)
    exact Random.ext ((gaussian_marginal c).trans (show _ = stdNormal by simp [unit]))
  refine (Random.pi_map (f := fun _ (ω : Core n t) => ω.c ⬝ᵥ ω.ξ) _).symm.trans ?_
  simp only [one]
  rfl

/-- A mean over a real run, as a weighted mean over the cores of a null run. Alice has the strength `r` and the tensors
`σ φ`, and `g = σ √M ⟨φ, ψ⟩` lists their overlaps with Bob's. -/
theorem ex_conversations {ψ : ι → C → ℝ} (unit : ∀ u, l2Norm (ψ u) = 1) (φ : ι → C → ℝ) (r : ℝ) (σ : ι → Bool)
    {g : ι → ℝ} (overlap : ∀ u, g u = sgn (σ u) * (√((n : ℝ) ^ (t + 1)) * φ u ⬝ᵥ ψ u)) {f : (ι → Outcome n t C) → ℝ}
    (hf : Measurable f) (bounded : ∀ o, |f o| ≤ B) :
    (Random.pi fun u => conversation n t s ((r * sgn (σ u)) • φ u) (ψ u)).ex f
      = ((core n t s).iid ι).ex fun ω => shiftDensity r (g ⬝ᵥ readings ω) (g ⬝ᵥ g) * (gaussian _).ex fun G =>
        f (outcomes ω ψ (r • spikes σ √((n : ℝ) ^ (t + 1)) (fun u => (ω u).c) φ + G)) := by
  simp only [conversation_eq (unit _), withNoise]
  rw [Random.pi_bind _, Random.ex_bind_of_bounded _ bounded,
    (Random.HasDensity.pi fun _ => hasDensity_shiftedCore _).ex_eq]
  refine Random.ex_congr _ fun ω => congrArg₂ _ ?_ ?_
  · -- The likelihood ratios of the nodes multiply.
    simp only [shiftDensity, ← Real.exp_sum, dotProduct.eq_1 g, mul_sum, sum_div, ← sum_sub_distrib]
    exact congrArg _ (sum_congr rfl fun u _ => by simp only [overlap, readings, smul_dotProduct, smul_eq_mul]; ring)
  · -- The fresh noise of all nodes is one Gaussian vector.
    simp (disch := fun_prop) only [Random.map_map]
    rw [Random.pi_map _, Random.ex_map _, ← Random.iid, gaussianMatrix_iid, Random.ex_map _]
    refine Random.ex_congr _ fun G => congrArg f (funext fun u => congrArg _ (Matrix.ext fun i j => ?_))
    simp [slice, spikes, vecMulVec_apply]
    ring

/-- In a null run there is no weight and no spike. -/
theorem ex_null_conversations {ψ : ι → C → ℝ} (unit : ∀ u, l2Norm (ψ u) = 1) {f : (ι → Outcome n t C) → ℝ}
    (hf : Measurable f) (bounded : ∀ o, |f o| ≤ B) : (Random.pi fun u => conversation n t s 0 (ψ u)).ex f
      = ((core n t s).iid ι).ex fun ω => (gaussian _).ex fun G => f (outcomes ω ψ G) := by
  simpa [shiftDensity] using ex_conversations (s := s) (g := 0) unit 0 0 (fun _ => true) (by simp) hf bounded

end PlantedClique.Pca
