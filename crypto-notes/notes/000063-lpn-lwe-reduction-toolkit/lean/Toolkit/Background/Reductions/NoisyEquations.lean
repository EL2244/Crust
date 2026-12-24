import Toolkit.Background.Reductions.Composition
/-!
# Noisy equations with any index types

The statements index samples and unknowns by `Fin m` and `Fin n`. The proofs use any finite types, so that a block of
samples is a summand. This file has those forms of the problems, and the reductions that rename or discard samples and
rename unknowns.
-/
namespace Toolkit
noncomputable section
open Classical Cryptography Law Matrix
open Fintype (card)
variable {R m n m' n' m'' n'' : Type} [Ring R] [Finite R] [Fintype m] [Fintype n] [Fintype m'] [Fintype n'] [Fintype m'']
  [Fintype n'']

theorem decision_def (P : NoisyEquations R m n) : P.decision =
    ⟨P.matrix >>= fun A => P.secret >>= fun s => P.error >>= fun e => pure (A, A *ᵥ s + e),
      P.matrix >>= fun A => unif (m → R) >>= fun b => pure (A, b)⟩ := rfl

omit [Finite R] [Fintype m] in
theorem search_def (P : NoisyEquations R m n) : P.search =
    ⟨P.matrix >>= fun A => P.secret >>= fun s => P.error >>= fun e => pure ((A, A *ᵥ s + e), s), fun _ s y => y = s⟩ := rfl

section
variable (𝒜 : Law (Matrix m n R)) (σ : Law (n → R)) (χ : Law (m → R))

/-- The decision problem `Noisy(𝒜, σ, χ)`. -/
def noisy := NoisyEquations.decision ⟨𝒜, σ, χ⟩

/-- The search problem `Noisy(𝒜, σ, χ)`. -/
def noisySearch := NoisyEquations.search ⟨𝒜, σ, χ⟩

variable (R m n) in
def plain := noisy (unif (Matrix m n R)) (unif (n → R)) χ

variable (R m n) in
def plainSearch := noisySearch (unif (Matrix m n R)) (unif (n → R)) χ

theorem noisy_def : noisy 𝒜 σ χ =
    ⟨𝒜 >>= fun A => σ >>= fun s => χ >>= fun e => pure (A, A *ᵥ s + e),
      𝒜 >>= fun A => unif (m → R) >>= fun b => pure (A, b)⟩ := rfl

omit [Finite R] [Fintype m] in
theorem noisySearch_def : noisySearch 𝒜 σ χ =
    ⟨𝒜 >>= fun A => σ >>= fun s => χ >>= fun e => pure ((A, A *ᵥ s + e), s), fun _ s y => y = s⟩ := rfl

/-! ## Advantages as averages over the matrix or over the error -/

/-- The advantage of `D` at a fixed matrix, before the absolute value is taken. -/
def matrixGap (D : Samples R m n → Law Bool) (A : Matrix m n R) : ℝ :=
  (σ.ex fun s => χ.ex fun e => acc D (A, A *ᵥ s + e)) - (unif (m → R)).ex fun b => acc D (A, b)

theorem noisy_adv (D) : (noisy 𝒜 σ χ).adv D = |𝒜.ex (matrixGap σ χ D)| := by
  unfold matrixGap
  simp only [Decision.adv_eq, noisy_def, ex_bind', ex_pure', ex_sub]

omit [Finite R] [Fintype m] in
theorem noisySearch_adv (S) :
    (noisySearch 𝒜 σ χ).adv S = 𝒜.ex fun A => σ.ex fun s => χ.ex fun e => (S (A, A *ᵥ s + e)).pr (· = s) := by
  simp only [Search.adv, noisySearch_def, ex_bind', ex_pure']

theorem abs_matrixGap_le (D) (A : Matrix m n R) : |matrixGap σ χ D A| ≤ 1 :=
  abs_ex_sub_le_one (fun _ => ⟨ex_nonneg _ _ fun _ => acc_nonneg _ _, ex_le_const _ fun _ => acc_le_one _ _⟩)
    fun _ => ⟨acc_nonneg _ _, acc_le_one _ _⟩

/-- The probability that `D` accepts when the error is `e`. -/
def accAt (D : Samples R m n → Law Bool) (e : m → R) : ℝ := σ.ex fun s => 𝒜.ex fun A => acc D (A, A *ᵥ s + e)

/-- The random side of the decision problem is the real side with uniform noise. -/
theorem random_eq_real (χ : Law (m → R)) : (noisy 𝒜 σ χ).random = (noisy 𝒜 σ (unif _)).real :=
  Law.ext' fun f => by
    simp only [noisy_def, ex_bind', ex_pure']
    exact ex_congr _ fun A =>
      ((ex_congr _ fun s => ex_unif_add_left (A *ᵥ s) fun b => f (A, b)).trans (ex_const _ _)).symm

theorem decision_adv (χ : Law (m → R)) (D) :
    (noisy 𝒜 σ χ).adv D = |χ.ex (accAt 𝒜 σ D) - (unif _).ex (accAt 𝒜 σ D)| := by
  rw [Decision.adv_eq, random_eq_real]
  simp only [noisy_def, ex_bind', ex_pure']
  rw [ex_reverse, ex_reverse 𝒜]; rfl

end

/-! ## Reductions for decision and for search -/

namespace ReducesBoth
variable {B : Operations} {P : NoisyEquations R m n} {Q : NoisyEquations R m' n'} {Q' : NoisyEquations R m'' n''}
  {c d : ℕ} {f g : ℝ → ℝ}

/-- Round up the steps and the bound. -/
theorem round (r : ReducesBoth B P Q c f) (hc : c ≤ d) (h : ∀ ε, 0 ≤ ε → f ε ≤ g ε) : ReducesBoth B P Q d g :=
  ⟨r.decision.round one_pos (Decision.adv_nonneg _) hc h, r.search.round one_pos (Search.adv_nonneg _) hc h⟩

theorem cost (r : ReducesBoth B P Q c f) (hc : c ≤ d) : ReducesBoth B P Q d f := r.round hc fun _ _ => le_rfl

theorem «then» (r : ReducesBoth B P Q c f) (r' : ReducesBoth B Q Q' d g) : ReducesBoth B P Q' (c + d) fun ε => g (f ε) :=
  ⟨r.decision.then r'.decision, r.search.then r'.search⟩

variable (𝒜 : Law (Matrix m n R)) (σ : Law (n → R)) (χ : Law (m → R))

/-- Keep some of the samples, or all of them under other names. -/
theorem select_samples {row : m' → m} (distinct : Function.Injective row) :
    ReducesBoth B ⟨𝒜, σ, χ⟩ ⟨𝒜.map (·.submatrix row id), σ, χ.map (· ∘ row)⟩ (2 * card m') fun ε => ε := by
  have select : Computes B (fun x : Samples R m n => ((x.1.submatrix row id, x.2 ∘ row) : Samples R m' n)) (2 * card m') :=
    Program.le (Computes.pair (Computes.reindex (Y := n → R) (r := row) Computes.id.fst) Computes.id.snd.reindex) (by omega)
  refine ⟨.of_maps select (Law.ext' fun F => ?_) (Law.ext' fun F => ?_), .one (.ask select) fun S ε h => le_of_eq_of_le ?_ h⟩
  · simp only [decision_def, ex_bind', ex_map, ex_pure']; rfl
  · simp only [decision_def, ← uniform_comp (α := R) distinct, ex_bind', ex_map, ex_pure']
  · simp only [Search.adv, search_def, ex_bind', ex_map, ex_pure']; rfl

/-- Give the unknowns other names. -/
theorem rename_unknowns (e : n' ≃ n) :
    ReducesBoth B ⟨𝒜, σ, χ⟩ ⟨𝒜.map (·.submatrix id e), σ.map (· ∘ e), χ⟩ ((card m + 1) * (card n + 1)) fun ε => ε := by
  have rename : Computes B (fun x : Samples R m n => ((x.1.submatrix id e, x.2) : Samples R m n')) (card m * (card n + 1)) :=
    Program.le (Computes.pair Computes.id.fst.submatrix Computes.id.snd) (by rw [Fintype.card_congr e]; cost)
  have product (A : Matrix m n R) (s : n → R) : A.submatrix id e *ᵥ (s ∘ e) = A *ᵥ s :=
    funext fun i => e.sum_comp fun j => A i j * s j
  refine ⟨.of_maps (rename.le (by cost)) (Law.ext' fun F => ?_) (Law.ext' fun F => ?_),
    .one (((Calls.ask rename).seq (.of_program (Computes.id.reindex (r := e.symm)))).le le_rfl (by cost))
      fun S ε h => le_trans ?_ h⟩
  · simp only [decision_def, ex_bind', ex_map, ex_pure', product]
  · simp only [decision_def, ex_bind', ex_map, ex_pure']
  · simp only [Search.adv, search_def, bind_eq, pure_eq, Law.bind_pure_comp, ex_bind, ex_map, pr_map, product]
    exact ex_mono _ fun A => ex_mono _ fun s => ex_mono _ fun _ => pr_mono _ fun y hy => by ext j; simp [hy]

/-- With a uniform matrix: keep some of the samples, or all of them under other names. -/
theorem select_uniform {row : m' → m} (distinct : Function.Injective row) :
    ReducesBoth B ⟨unif _, σ, χ⟩ ⟨unif _, σ, χ.map (· ∘ row)⟩ (2 * card m') fun ε => ε :=
  submatrix_uniform (R := R) distinct (Function.injective_id (α := n)) ▸ select_samples (unif _) σ χ distinct

/-- With a uniform matrix and independent errors, fewer samples are no easier. -/
theorem fewer_samples (fewer : card m' ≤ card m) (ψ : Law R) :
    ReducesBoth B ⟨unif _, σ, ψ.iid m⟩ ⟨unif _, σ, ψ.iid m'⟩ (2 * card m') fun ε => ε := by
  obtain ⟨row⟩ := Function.Embedding.nonempty_of_card_le fewer
  exact iid_comp row.injective ψ ▸ select_uniform σ _ row.injective

/-- The plain problem depends only on the number of its unknowns. -/
theorem rename_plain (same : card n' = card n) :
    ReducesBoth B ⟨unif (Matrix m n R), unif _, χ⟩ ⟨unif (Matrix m n' R), unif _, χ⟩
      ((card m + 1) * (card n + 1)) fun ε => ε := by
  have e := Fintype.equivOfCardEq same
  have r := rename_unknowns (B := B) (unif _) (unif _) χ e
  rwa [submatrix_uniform Function.injective_id e.injective, uniform_comp e.injective] at r

end ReducesBoth

end
end Toolkit
