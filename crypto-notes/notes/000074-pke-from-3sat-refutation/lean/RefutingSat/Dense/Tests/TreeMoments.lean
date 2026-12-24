import RefutingSat.Dense.Tests.Trees

/-!
# The number of trees is concentrated (second moment in Lemma 10.5)

The paper counts pairs of trees by the shape of their intersection. We follow the recursion instead. Given the two
subtrees, the number of trees is a sum of independent terms, one for each equation at the root. So two numbers suffice:
over the variables, the square of the mean number of trees and the mean of its square.
-/

noncomputable section
namespace RefutingSat.Dense.Trees
open Complexity Finset

variable {V J P I T : Type} [Fintype V] [Nonempty V] [Fintype J] [Finite P] [Finite I] [Fintype T]
  (W : Trees V J P I T)

/-- The number of trees is averaged over the variable, then squared, and then averaged over the layers and the state. -/
def squareOfMean : ℝ :=
  (unif ((P → Layer V J) × (I → V))).ex fun ω => ((unif V).ex fun a => W.count ω.1 a ω.2) ^ 2

/-- The square of the number of trees, averaged over the variable, the layers and the state. -/
def meanOfSquare : ℝ :=
  (unif ((P → Layer V J) × (I → V))).ex fun ω => (unif V).ex fun a => W.count ω.1 a ω.2 ^ 2

/-- Up to the constant `C` and a relative error `|J| / |V|`, the numbers of trees behave like independent Poisson
variables of mean `μ`. -/
structure Concentrated (μ C : ℝ) : Prop where
  squareOfMean_le : W.squareOfMean ≤ μ ^ 2 * (1 + C * (Fintype.card J / Fintype.card V))
  meanOfSquare_le : W.meanOfSquare ≤ μ ^ 2 * (1 + C * (Fintype.card J / Fintype.card V)) + C * μ

/-- The step that leaves and roots have in common. The choices `ξ` below the top layer give each equation a weight. -/
theorem concentrated_of_weights {Ξ : Type} (ν : Law Ξ) (weight : Ξ → V × V × F2 → ℝ) {μ C₁ C₂ : ℝ}
    (split : ∀ φ : (V → ℝ) → ℝ, ((unif ((P → Layer V J) × (I → V))).ex fun ω => φ fun a => W.count ω.1 a ω.2) =
      ν.ex fun ξ => (unif (Layer V J)).ex fun L => φ fun a => ∑ j, weight ξ (L (a, j)))
    (first : Fintype.card J ^ 2 * (ν.ex fun ξ => (unif _).ex (weight ξ) ^ 2) ≤
      μ ^ 2 * (1 + C₁ * (Fintype.card J / Fintype.card V)))
    (second : Fintype.card J * (ν.ex fun ξ => (unif _).ex fun e => weight ξ e ^ 2) ≤ C₂ * μ)
    (nonneg₁ : 0 ≤ C₁) (nonneg₂ : 0 ≤ C₂) (μ_nonneg : 0 ≤ μ) (many : 1 ≤ Fintype.card J * μ) :
    W.Concentrated μ (C₁ + C₂) := by
  have pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  constructor
  · refine (split fun f => (unif V).ex f ^ 2).le.trans ((ν.ex_mono fun ξ => layer_square_of_mean_le _).trans ?_)
    simp only [Law.ex_add, Law.ex_const_mul, Law.ex_div_const]
    refine (add_le_add first (div_le_div_of_nonneg_right
      (second.trans (le_mul_of_one_le_right (mul_nonneg nonneg₂ μ_nonneg) many)) pos.le)).trans_eq ?_
    ring
  · refine (split fun f => (unif V).ex fun a => f a ^ 2).le.trans
      ((ν.ex_mono fun ξ => layer_mean_of_square_le _).trans ?_)
    simp only [Law.ex_add, Law.ex_const_mul]
    refine (add_le_add first second).trans ?_
    gcongr <;> linarith

theorem concentrated_leaf {D : ℕ} (small : 2 * D ≤ Fintype.card V)
    (many : (1 : ℝ) ≤ Fintype.card J * (Fintype.card J * (2 * D / Fintype.card V))) :
    (leaf V J D).Concentrated (Fintype.card J * (2 * D / Fintype.card V)) 3 := by
  have pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  have sparse : (2 * D / Fintype.card V : ℝ) ≤ 1 := (div_le_one pos).2 (by exact_mod_cast small)
  let meets (e : V × V × F2) (u : V) : ℝ := ∑ third, indicator (u = neighbor third e)
  have over_equations (u) : ((unif _).ex fun e => meets e u) = 2 / Fintype.card V := by
    have each (third) : ((unif _).ex fun e => indicator (u = neighbor third e)) = 1 / Fintype.card V :=
      (pr_unif_comp (law_neighbor third) (u = ·)).trans ((Law.pr_congr _ fun _ => eq_comm).trans (pr_unif_eq u))
    simp only [meets, Law.ex_sum, each, Fintype.sum_bool, Law.ex_add]
    ring
  have over_variables (e) : (unif V).ex (meets e) = 2 / Fintype.card V := by
    simp only [meets, Fintype.sum_bool, Law.ex_add, ex_indicator, pr_unif_eq]
    ring
  have square (e) : ((unif V).ex fun u => meets e u ^ 2) ≤ 2 * (2 / Fintype.card V) := by
    rw [← over_variables e, ← Law.ex_const_mul]
    refine Law.ex_mono _ fun u => ?_
    simp only [meets, Fintype.sum_bool, indicator]
    split_ifs <;> norm_num
  rw [← zero_add (3 : ℝ)]
  refine concentrated_of_weights _ (unif (Fin D → V)) (fun S e => ∑ i, meets e (S i)) (fun φ => ?_) (le_of_eq ?_) ?_
    le_rfl (by norm_num) (by positivity) many
  · rw [ex_unif_pair, Law.ex_comm, unif_fun Unit]
    simp only [count_leaf]
    exact Law.ex_congr _ fun S =>
      Law.ex_pi_apply (fun _ => unif (Layer V J)) () fun L => φ fun a => ∑ j, ∑ i, meets (L (a, j)) (S i)
  · simp only [Law.ex_sum, over_equations, Law.ex_const, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  · rw [Law.ex_comm, mul_left_comm]
    refine mul_le_mul_of_nonneg_left (Law.ex_le_const _ fun e => ?_) (Nat.cast_nonneg _)
    refine (ex_sum_sq_le (e := fun i : Fin D => i) (fun _ _ e => e) (meets e)).trans ?_
    rw [over_variables, Fintype.card_fin]
    calc _ = (2 * D / Fintype.card V) * (2 * D / Fintype.card V) + D * (unif V).ex fun u => meets e u ^ 2 := by ring
      _ ≤ (2 * D / Fintype.card V) * 1 + D * (2 * (2 / Fintype.card V) : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left sparse (by positivity))
          (mul_le_mul_of_nonneg_left (square e) D.cast_nonneg)
      _ = _ := by ring

/-- The layers and the state of a tree consist of those of its two subtrees, and the layer of its root. -/
def graft : ((((P → Layer V J) × (I → V)) × ((P → Layer V J) × (I → V))) × Layer V J) ≃
    (Option (P ⊕ P) → Layer V J) × (I ⊕ I → V) where
  toFun ω := (fun node => node.elim ω.2 (Sum.elim ω.1.1.1 ω.1.2.1), Sum.elim ω.1.1.2 ω.1.2.2)
  invFun ω := (((left ω.1, ω.2 ∘ .inl), (right ω.1, ω.2 ∘ .inr)), ω.1 none)
  left_inv _ := rfl
  right_inv _ := Prod.ext (funext <| by rintro (_ | _ | _) <;> rfl) (funext <| by rintro (_ | _) <;> rfl)

theorem ex_neighbors_mul (f g : V → ℝ) :
    ((unif (V × V × F2)).ex fun e => f e.1 * g e.2.1) = (unif V).ex f * (unif V).ex g := by
  simp only [ex_unif_pair, Law.ex_const, Law.ex_const_mul, Law.ex_mul_const]

variable {W} in
/-- As long as a variable has at most one tree on average, the constant only gets squared. -/
theorem Concentrated.join {μ C : ℝ} (h : W.Concentrated μ C) (one : 1 ≤ C) (nonneg : 0 ≤ μ) (rare : μ ≤ 1)
    (sparse : Fintype.card J ≤ Fintype.card V) (many : 1 ≤ Fintype.card J * (Fintype.card J * μ ^ 2)) :
    W.join.Concentrated (Fintype.card J * μ ^ 2) (3 * C ^ 2 + 9 * C ^ 2) := by
  obtain ⟨first, second⟩ := h
  have η_le : (Fintype.card J / Fintype.card V : ℝ) ≤ 1 :=
    (div_le_one (Nat.cast_pos.2 Fintype.card_pos)).2 (Nat.cast_le.2 sparse)
  have η_nonneg : (0 : ℝ) ≤ Fintype.card J / Fintype.card V := by positivity
  let ν := unif ((P → Layer V J) × (I → V))
  refine concentrated_of_weights _ (ν.prod ν) (fun ω e => W.count ω.1.1 e.1 ω.1.2 * W.count ω.2.1 e.2.1 ω.2.2)
    (fun φ => ?_) ?_ ?_ (by positivity) (by positivity) (by positivity) many
  · have : Finite (Layer V J) := inferInstance
    rw [← ex_unif_equiv graft, ex_unif_pair, unif_prod_unif]
    exact Law.ex_congr _ fun ω => Law.ex_congr _ fun L => congrArg φ (funext fun a => count_join W _ a _ _)
  all_goals generalize (Fintype.card J / Fintype.card V : ℝ) = η at *
  · calc _ = Fintype.card J ^ 2 * W.squareOfMean ^ 2 := by
          rw [sq W.squareOfMean, squareOfMean, ← Law.ex_prod_mul]
          refine congrArg _ (Law.ex_congr _ fun ω => ?_)
          rw [← mul_pow, ← ex_neighbors_mul]
      _ ≤ Fintype.card J ^ 2 * (μ ^ 2 * (1 + C * η)) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Law.ex_nonneg _ _ fun _ => sq_nonneg _) first 2) (sq_nonneg _)
      _ = (Fintype.card J * μ ^ 2) ^ 2 * (1 + 2 * (1 * C) * η + C ^ 2 * (η * η)) := by ring
      _ ≤ (Fintype.card J * μ ^ 2) ^ 2 * (1 + 2 * (C * C) * η + C ^ 2 * (1 * η)) := by gcongr
      _ = _ := by ring
  · have small : W.meanOfSquare ≤ 3 * C * μ :=
      calc _ ≤ μ * μ * (1 + C * η) + C * μ := sq μ ▸ second
        _ ≤ 1 * μ * (C + C * 1) + C * μ := by gcongr
        _ = _ := by ring
    calc _ = Fintype.card J * W.meanOfSquare ^ 2 := by
          rw [sq W.meanOfSquare, meanOfSquare, ← Law.ex_prod_mul]
          refine congrArg _ (Law.ex_congr _ fun ω => ?_)
          simp only [← ex_neighbors_mul, mul_pow]
      _ ≤ Fintype.card J * (3 * C * μ) ^ 2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ fun _ => sq_nonneg _) small 2)
        (Nat.cast_nonneg _)
      _ = _ := by ring

end RefutingSat.Dense.Trees
