import OilAndVinegar.Background.Lift
import OilAndVinegar.SearchToDecision.Identities
import OilAndVinegar.SearchToDecision.SecondMoment
import Shared.Algebra.Counting.RandomMatrix

/-!
# Refreshing a list of samples (Section 6.2, "One call" and "Almost all lists d")

The solver has only one list of samples, and it has to call the distinguisher many times. For each call it embeds the
inputs at random in larger ones and shifts the key. For all but an exponentially small fraction of the lists, a test
then behaves about as it does on fresh instances.

The paper does this together with the guess. Here the guess is made beforehand, in the file `Guess`.
-/

noncomputable section
namespace OilAndVinegar.Search
open Matrix
open Fintype (card)

-- Samples and coins are long tuples of matrices, so their instances are large.
set_option synthInstance.maxSize 2000

variable {F : Type} [Field F] {n v t k : ℕ} (σ : F)

/-! ## Embedding an input in a larger one -/

/-- The matrix `J_N`, with the identity on top of `N`. -/
def graph (N : Matrix (Fin v) (Fin n) F) : Matrix (Fin (n + v)) (Fin n) F :=
  (fromRows 1 N).submatrix finSumFinEquiv.symm id

/-- The matrix `(A | B)`. -/
def beside (A : Matrix (Fin n) (Fin n) F) (B : Matrix (Fin n) (Fin v) F) : Matrix (Fin n) (Fin (n + v)) F :=
  (fromCols A B).submatrix id finSumFinEquiv.symm

theorem beside_mul_graph (A : Matrix (Fin n) (Fin n) F) (B : Matrix (Fin n) (Fin v) F) (N : Matrix (Fin v) (Fin n) F) :
    beside A B * graph N = A + B * N := by
  rw [beside, graph, submatrix_mul_equiv, submatrix_id_id, fromCols_mul_fromRows, Matrix.mul_one]

/-- The lift of an input over `x ↦ x|_{J_N}`, with coins `r`. -/
def embed (N : Matrix (Fin v) (Fin n) F) (x : Input F (Fin n) (Fin t)) (r : Input F (Fin (n + v)) (Fin t)) :
    Input F (Fin (n + v)) (Fin t) :=
  lift (restrict (graph N)) (restrict (beside 1 0)) x r

@[simp] theorem restrict_embed (N : Matrix (Fin v) (Fin n) F) (x : Input F (Fin n) (Fin t))
    (r : Input F (Fin (n + v)) (Fin t)) : restrict (graph N) (embed N x r) = x :=
  apply_lift (restrict_add _) (by simp [restrict_restrict, beside_mul_graph])

/-! ## Refreshing -/

/-- The coins for one refreshing: the matrix `N`, the shift `κ'` of the key, and the coins of the lifts. -/
abbrev RefreshCoins (F : Type) (n v t k : ℕ) : Type :=
  Matrix (Fin v) (Fin n) F × Key F (Fin (n + v)) (Fin t) × Inputs F (n + v) t k

/-- Embed each input in a larger one, shift it, and correct the output. -/
def refresh (samples : Samples F n t k) : RefreshCoins F n v t k → Samples F (n + v) t k
  | (N, κ', r) => fun u =>
    let x := embed N (samples u).1 (r u)
    (shift σ κ' x, (samples u).2 + correction σ κ' x)

/-- A key and inputs of the larger format, the paper's `ω`. -/
abbrev Outcome (F : Type) (n v t k : ℕ) : Type := Key F (Fin (n + v)) (Fin t) × Inputs F (n + v) t k

variable (κ : Key F (Fin n) (Fin t))

/-- The key and the inputs after refreshing with the coins `(N, κ', r)`, if they were `κ` and `d` before. -/
def outcome (N : Matrix (Fin v) (Fin n) F) (d : Inputs F n t k) :
    Key F (Fin (n + v)) (Fin t) × Inputs F (n + v) t k → Outcome F n v t k
  | (κ', r) => (enlarge (graph N) κ + κ', fun u => shift σ κ' (embed N (d u) (r u)))

/-- By the two identities, correct outputs stay correct. -/
theorem refresh_labeled (d : Inputs F n t k) (coins : RefreshCoins F n v t k) :
    refresh σ (labeled σ κ d) coins =
      labeled σ (outcome σ κ coins.1 d coins.2).1 (outcome σ κ coins.1 d coins.2).2 := by
  funext u
  simp only [refresh, labeled, outcome, Φ_shift, Φ_enlarge, restrict_embed]

/-- The paper's `φ_N`, which finds the old inputs from the outcome. -/
def recover (N : Matrix (Fin v) (Fin n) F) (ω : Outcome F n v t k) : Inputs F n t k :=
  fun u => restrict (graph N) (shift σ (enlarge (graph N) κ - ω.1) (ω.2 u))

theorem recover_outcome (N : Matrix (Fin v) (Fin n) F) (d : Inputs F n t k)
    (coins : Key F (Fin (n + v)) (Fin t) × Inputs F (n + v) t k) : recover σ κ N (outcome σ κ N d coins) = d := by
  funext u
  simp only [recover, outcome, sub_add_cancel_left, shift_neg_shift, restrict_embed]

/-! ## Two embeddings in general position -/

section GeneralPosition
variable {N N' : Matrix (Fin v) (Fin n) F} (full_rank : (N - N').rank = n)
include full_rank

/-- If `N - N'` has trivial kernel, then `(J_N | J_N')` has a left inverse. -/
theorem exists_separating : ∃ P P' : Matrix (Fin n) (Fin (n + v)) F,
    P * graph N = 1 ∧ P * graph N' = 0 ∧ P' * graph N = 0 ∧ P' * graph N' = 1 := by
  obtain ⟨G, inverse⟩ := rank_eq_card_width_iff_exists_left_inverse.1 (full_rank.trans (Fintype.card_fin n).symm)
  rw [Matrix.mul_sub] at inverse
  refine ⟨beside (-(G * N')) G, beside (G * N) (-G), ?_⟩
  simp [beside_mul_graph, neg_add_eq_sub, ← sub_eq_add_neg, inverse]

/-- The two restrictions of an input can then be prescribed freely, even if it is shifted differently for each. -/
theorem exists_restrict_shift_eq (κ₁ κ₂ : Key F (Fin (n + v)) (Fin t)) (y₁ y₂ : Input F (Fin n) (Fin t)) :
    ∃ x, restrict (graph N) (shift σ κ₁ x) = y₁ ∧ restrict (graph N') (shift σ κ₂ x) = y₂ := by
  obtain ⟨P, P', separating⟩ := exists_separating full_rank
  let glue (y₁ y₂ : Input F (Fin n) (Fin t)) := restrict P y₁ + restrict P' y₂
  have left (y₁ y₂) : restrict (graph N) (glue y₁ y₂) = y₁ := by
    simp [glue, restrict_add, restrict_restrict, separating]
  have right (y₁ y₂) : restrict (graph N') (glue y₁ y₂) = y₂ := by
    simp [glue, restrict_add, restrict_restrict, separating]
  -- Ignoring the shifts gets the matrices `L_w` right.
  let error₁ := y₁ - restrict (graph N) (shift σ κ₁ (glue y₁ y₂))
  let error₂ := y₂ - restrict (graph N') (shift σ κ₂ (glue y₁ y₂))
  have L_right₁ : error₁.1 = 0 := sub_eq_zero.2 (congrArg Prod.fst (left y₁ y₂)).symm
  have L_right₂ : error₂.1 = 0 := sub_eq_zero.2 (congrArg Prod.fst (right y₁ y₂)).symm
  -- So the remaining errors can be corrected without changing what the shifts add.
  have keeps_L : (glue error₁ error₂).1 = 0 := by simp [glue, restrict, L_right₁, L_right₂, ← Pi.zero_def]
  refine ⟨glue y₁ y₂ + glue error₁ error₂, ?_, ?_⟩
  · rw [shift_add, shift_eq_self σ κ₁ keeps_L, restrict_add, left, add_sub_cancel]
  · rw [shift_add, shift_eq_self σ κ₂ keeps_L, restrict_add, right, add_sub_cancel]

/-- So the inputs that are recovered with `N` and with `N'` are independent and uniform. -/
theorem unrelated_recover [Fintype F] : Unrelated (recover (k := k) σ κ) N N' := by
  refine law_prod_const fun key => law_eq_unif_of_additive (fun x x' => ?_) fun (d₁, d₂) => ?_
  · exact Prod.ext (funext fun u => by simp [recover, shift_add, restrict_add])
      (funext fun u => by simp [recover, shift_add, restrict_add])
  · choose x first second using fun u =>
      exists_restrict_shift_eq σ full_rank (enlarge (graph N) κ - key) (enlarge (graph N') κ - key) (d₁ u) (d₂ u)
    exact ⟨x, Prod.ext (funext first) (funext second)⟩

end GeneralPosition

/-! ## Refreshed samples are as good as fresh ones -/

variable [Fintype F]

/-- Two uniform matrices `N` and `N'` are almost always in general position. -/
theorem relatedPairs_recover_le : relatedPairs (recover (v := v) (k := k) σ κ) ≤ (card F : ℝ) ^ n / card F ^ v := calc
  _ ≤ (unif (Matrix (Fin v) (Fin n) F × Matrix (Fin v) (Fin n) F)).pr fun N => (N.1 - N.2).rank ≠ n :=
    Law.pr_mono _ fun _ => mt fun full_rank => unrelated_recover σ κ full_rank
  _ = (unif (Matrix (Fin v) (Fin n) F)).pr (·.rank ≠ n) :=
    pr_unif_comp (law_prod_const fun N => law_bijective (Equiv.subLeft N).bijective) (Matrix.rank · ≠ n)
  _ ≤ _ := by simpa using pr_rank_ne_card_width_le (K := F) (m := Fin v) (n := Fin n)

/-- For uniform inputs the outcome is uniform, whatever `N` is. -/
theorem ex_outcome (N : Matrix (Fin v) (Fin n) F) (ψ : Outcome F n v t k → ℝ) :
    ((unif (Inputs F n t k)).ex fun d => (unif _).ex fun coins => ψ (outcome σ κ N d coins)) = (unif _).ex ψ := by
  have embedded (f : Inputs F (n + v) t k → ℝ) :
      ((unif (Inputs F n t k)).ex fun d => (unif (Inputs F (n + v) t k)).ex fun r => f fun u => embed N (d u) (r u)) =
        (unif _).ex f :=
    ex_lift (φ := fun x u => restrict (graph N) (x u)) (back := fun d u => restrict (beside 1 0) (d u)) f
  have shifted (κ' : Key F (Fin (n + v)) (Fin t)) :
      (law fun (x : Inputs F (n + v) t k) u => shift σ κ' (x u)) = unif _ :=
    law_eq_unif_of_inverse (fun x u => shift σ (-κ') (x u)) (by simp) (by simp)
  calc _ = (unif _).ex fun κ' => (unif _).ex fun d => (unif _).ex fun r => ψ (outcome σ κ N d (κ', r)) := by
        rw [Law.ex_comm (unif (Key F (Fin (n + v)) (Fin t)))]
        exact Law.ex_congr _ fun d => ex_unif_pair _
    _ = (unif _).ex fun κ' => (unif _).ex fun x => ψ (enlarge (graph N) κ + κ', x) :=
      Law.ex_congr _ fun κ' => (embedded fun x => ψ (enlarge (graph N) κ + κ', fun u => shift σ κ' (x u))).trans
        (ex_unif_comp (shifted κ') fun x => ψ (enlarge (graph N) κ + κ', x))
    _ = (unif _).ex fun key => (unif _).ex fun x => ψ (key, x) :=
      ex_unif_comp (law_add_left (enlarge (graph N) κ)) fun key => (unif _).ex fun x => ψ (key, x)
    _ = _ := (ex_unif_pair ψ).symm

/-- **Refreshing works for almost all lists.** Whatever the key is, the probability that a test accepts the refreshed
samples is close in mean square to the probability that it accepts 𝒟(n + v, t, k). -/
theorem variance_refresh_le (accepts : Samples F (n + v) t k → Prop) :
    ((unif (Inputs F n t k)).ex fun d =>
        ((law (refresh σ (labeled σ κ d))).pr accepts - (decisionProblem σ (n + v) t k).pr accepts) ^ 2) ≤
      (card F : ℝ) ^ n / card F ^ v := by
  have bound := variance_pr_given_le (recover σ κ) (outcome σ κ) (recover_outcome σ κ) (ex_outcome σ κ)
    fun ω => accepts (labeled σ ω.1 ω.2)
  refine le_trans (le_of_eq ?_) (bound.trans (relatedPairs_recover_le σ κ))
  simp only [decisionProblem_eq_law, pr_law, refresh_labeled, pr_unif_prod]

end OilAndVinegar.Search
