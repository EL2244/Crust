import Toolkit.ErrorDistributions.ErrorFreeSamples.FurtherSamples
/-!
# Inventing unknowns

The reduction picks values `t` for `J` new unknowns, gives them uniform coefficients `P` in the old samples, and appends `J`
samples that state their values. Then it changes the basis by an invertible matrix `M`. The result is a perfect instance
with `J` error-free samples, except that the rows of these samples are the first `J` rows of `M`.
-/
namespace Toolkit.ErrorFreeSamples
noncomputable section
open Classical Cryptography Law Matrix
open Completion (top bot)
variable {R N : Type} [CommRing R] [Finite R] [Fintype N] [DecidableEq N] {n m J : ℕ} (ι : Fin J ⊕ Fin n ≃ N)

/-- Output the matrix `(P A; I 0) M` and the labels `(P t + b; t)`. The first `J` rows of `M` are `top ι M`, and the
others are `bot ι M`. -/
def invent (M : Matrix N N R) (x : Samples R (Fin m) (Fin n)) : Law (Samples R (Fin (m + J)) N) := do
  let P ← unif (Matrix (Fin m) (Fin J) R)
  let t ← unif (Fin J → R)
  pure (above (P * top ι M + x.1 * bot ι M) (top ι M), Fin.append (P *ᵥ t + x.2) t)

section
variable {M : Matrix N N R} (unit : IsUnit M.det)
include unit

/-- For every invertible `M`, the first `m` rows of the new matrix are uniform. -/
theorem ex_first_rows (F : Matrix (Fin m) N R → ℝ) :
    ((unif (Matrix (Fin m) (Fin n) R)).ex fun A => (unif (Matrix (Fin m) (Fin J) R)).ex fun P =>
      F (P * top ι M + A * bot ι M)) = (unif _).ex F := by
  let rows (p : Matrix (Fin m) (Fin n) R × Matrix (Fin m) (Fin J) R) := p.2 * top ι M + p.1 * bot ι M
  refine (ex_unif_pair fun p => F (rows p)).symm.trans (ex_unif_onto rows (fun p q => ?_) (fun X => ?_) F)
  · simp only [rows, Prod.fst_add, Prod.snd_add, Matrix.add_mul]; abel
  · refine ⟨(X * (bot ι M⁻¹ᵀ)ᵀ, X * (top ι M⁻¹ᵀ)ᵀ), ?_⟩
    simp only [rows, Matrix.mul_assoc, ← Matrix.mul_add, (Completion.blocks ι unit).2.2.2, Matrix.mul_one]

/-- The new secret `M⁻¹ (t, s)` is uniform. -/
theorem ex_secret (F : (Fin n → R) → (Fin J → R) → ℝ) :
    ((unif _).ex fun s => (unif _).ex fun t => F s t)
      = (unif (N → R)).ex fun s' => F (bot ι M *ᵥ s') (top ι M *ᵥ s') := by
  refine (ex_unif_pair fun p : _ × _ => F p.1 p.2).symm.trans
    (ex_unif_onto (fun s' : N → R => (bot ι M *ᵥ s', top ι M *ᵥ s')) (fun _ _ => by simp [mulVec_add]) ?_ _).symm
  rintro ⟨s, t⟩
  obtain ⟨s', h⟩ : ∃ s', M *ᵥ s' = Sum.elim t s ∘ ι.symm :=
    ⟨M⁻¹ *ᵥ _, by rw [mulVec_mulVec, mul_nonsing_inv _ unit, one_mulVec]⟩
  exact ⟨s', Prod.ext (funext fun i => (congrFun h (ι (.inr i))).trans (by simp))
    (funext fun i => (congrFun h (ι (.inl i))).trans (by simp))⟩

/-- A real instance becomes a real one, and the old secret is `bot ι M` times the new one. -/
theorem invent_real (χ : Law (Fin m → R)) (F : (Fin n → R) → Samples R (Fin (m + J)) N → ℝ) :
    ((unif _).ex fun A => (unif _).ex fun s => χ.ex fun e => (invent ι M (A, A *ᵥ s + e)).ex (F s))
      = realGiven (unif _) χ (fun s' => F (bot ι M *ᵥ s')) (top ι M) := by
  simp only [invent, ex_bind', ex_pure']
  rw [realGiven, ex_reverse, ex_comm (unif (N → R))]
  refine ex_congr _ fun e => ?_
  rw [ex_congr _ fun s => ex_reverse _ _ _ _, ex_secret ι unit]
  refine ex_congr _ fun s' => ?_
  rw [← ex_first_rows ι unit, ex_comm]
  simp only [add_mulVec, mulVec_mulVec, add_assoc]

/-- Uniform labels stay uniform. -/
theorem invent_random (F : Samples R (Fin (m + J)) N → ℝ) :
    ((unif _).ex fun A => (unif _).ex fun b => (invent ι M (A, b)).ex F) = randomGiven F (top ι M) := by
  simp only [invent, ex_bind', ex_pure']
  rw [randomGiven, ← ex_first_rows ι unit]
  refine ex_congr _ fun A => (ex_comm _ _ _).trans (ex_congr _ fun P => (ex_comm _ _ _).trans (ex_congr _ fun t => ?_))
  exact ex_unif_add_left (P *ᵥ t) fun b => F (_, Fin.append b t)

end

/-- The matrix `rows c`, for coins `c ← κ`, is nearly uniform: with it, the mean of a test with values in `[-1, 1]` is
at most `δ` closer to zero. -/
def NearlyUniform {C : Type} (κ : Law C) (rows : C → Matrix (Fin J) N R) (δ : ℝ) : Prop :=
  ∀ F : Matrix (Fin J) N R → ℝ, (∀ Z, |F Z| ≤ 1) → |(unif _).ex F| ≤ |κ.ex fun c => F (rows c)| + δ

variable {C : Type} {κ : Law C} {M : C → Matrix N N R} {δ : ℝ} (unit : ∀ c ∈ κ.support, IsUnit (M c).det)
  (near : NearlyUniform κ (fun c => top ι (M c)) δ) (χ : Law (Fin m → R))
include unit near

/-- So if the first rows of a random `M` are nearly uniform, then a distinguisher keeps its advantage, up to `δ`. -/
theorem advantage_decision (D : Samples R (Fin (m + J)) N → Law Bool) :
    NoisyEquations.adv ⟨unif _, unif _, withZeros χ J⟩ D
      ≤ (Plain R n m χ).adv (fun x => κ >>= fun c => invent ι (M c) x >>= D) + δ := by
  rw [adv_eq_given, ← ex_sub]
  refine (near _ fun Z => abs_ex_sub_le_one (fun _ => ?_) fun _ => ?_).trans_eq (congrArg (|·| + δ) ?_)
  iterate 2 exact ⟨ex_nonneg _ _ fun _ => ex_nonneg _ _ fun _ => acc_nonneg _ _,
    ex_le_const _ fun _ => ex_le_const _ fun _ => acc_le_one _ _⟩
  simp only [decision_def, bind_assoc, pure_bind, pr_bind', ex_comm _ κ]
  rw [← ex_sub]
  refine ex_congr_support _ fun c drawn => ?_
  exact (congrArg₂ _ (invent_real ι (unit c drawn) χ fun _ => acc D) (invent_random ι (unit c drawn) (acc D))).symm

/-- For search, multiply the solver's answer by `M` and return the last `n` entries. -/
theorem advantage_search (S : Samples R (Fin (m + J)) N → Law (N → R)) :
    (NoisyEquations.search ⟨unif _, unif _, withZeros χ J⟩).adv S ≤ (Plain R n m χ).search.adv
      (fun x => κ >>= fun c => (invent ι (M c) x >>= S) >>= fun s' => pure (bot ι (M c) *ᵥ s')) + δ := by
  let success := realGiven (unif _) χ fun s' y => (S y).pr (· = s')
  have nonneg (Z) : 0 ≤ success Z := ex_nonneg _ _ fun _ => ex_nonneg _ _ fun _ => ex_nonneg _ _ fun _ => pr_nonneg _ _
  have le_one (Z) : success Z ≤ 1 := ex_le_const _ fun _ => ex_le_const _ fun _ => ex_le_const _ fun _ => pr_le_one _ _
  have close := near success fun Z => (abs_of_nonneg (nonneg Z)).trans_le (le_one Z)
  rw [abs_of_nonneg (ex_nonneg _ _ nonneg), abs_of_nonneg (ex_nonneg _ _ fun _ => nonneg _), ex_realGiven] at close
  simp only [Search.adv, search_def, ex_bind', ex_pure', bind_assoc, pr_bind' κ, ex_comm _ κ]
  refine close.trans (add_le_add (ex_mono_support _ fun c drawn => ?_) le_rfl)
  simp only [bind_pure_comp, Law.map_eq, pr_bind', pr_map]
  rw [invent_real ι (unit c drawn) χ fun s y => (S y).pr fun s' => bot ι (M c) *ᵥ s' = s]
  exact ex_mono _ fun _ => ex_mono _ fun _ => ex_mono _ fun _ => pr_mono _ fun _ found => by rw [found]

/-- Both reductions, for any way of drawing `M` and of computing with it. -/
theorem reduces_of_basis {B : Operations} [Layout C] {c₁ c₂ c₃ : ℕ} (draw : Draws B κ c₁)
    (forth : Program B (fun p : Samples R (Fin m) (Fin n) × C => invent ι (M p.2) p.1) c₂)
    (back : Computes B (fun p : C × (N → R) => bot ι (M p.1) *ᵥ p.2) c₃) :
    ReducesBoth B (Plain R n m χ) ⟨unif (Matrix _ N R), unif _, withZeros χ J⟩ (c₁ + c₂ + c₃ + 1) fun ε => ε + δ where
  decision :=
    have program := (Calls.of_program draw.draw).bind (next := fun D x c => invent ι (M c) x >>= D) (Calls.pre forth)
    .one (program.le le_rfl (by omega)) fun D _ small => (advantage_decision ι unit near χ D).trans (add_le_add small le_rfl)
  search :=
    have program := (Calls.of_program draw.draw).bind
      (next := fun S x c => (invent ι (M c) x >>= S) >>= fun s' => pure (bot ι (M c) *ᵥ s'))
      ((Calls.pre forth).bind (.of_program (Program.call₂ back Computes.id.fst.snd Computes.id.snd)))
    .one (program.le le_rfl (by omega)) fun S _ small => (advantage_search ι unit near χ S).trans (add_le_add small le_rfl)

end
end Toolkit.ErrorFreeSamples
