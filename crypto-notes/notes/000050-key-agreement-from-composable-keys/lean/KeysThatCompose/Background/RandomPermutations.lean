import Shared.Probability.Birthday
import Shared.Probability.Concentration.WithoutReplacement

/-!
# Uniform permutations

A uniform permutation moves a few letters almost independently, and it makes two sets overlap about as much as expected.
It also stays uniform when it is composed with a random permutation of our own choosing. Our choice is always to pair
off letters across the boundary of a set, and to toss a coin for each pair to decide whether its letters are exchanged.
-/

noncomputable section
namespace KeysThatCompose
open Equiv Finset Function

variable {Ω ι : Type}

/-- The probability of an event may be computed after a random perturbation that preserves the distribution. -/
theorem pr_eq_perturbed {μ : Law Ω} {f : ι → Ω → Ω} (preserves : ∀ i, μ.map (f i) = μ) (ν : Law ι) (E : Ω → Prop) :
    μ.pr E = μ.ex fun a => ν.pr fun i => E (f i a) :=
  calc μ.pr E = ν.ex fun i => (μ.map (f i)).pr E := by simp only [preserves, Law.ex_const]
    _ = _ := ν.ex_comm μ _

theorem pr_unif_eq_perturbed {G : Type} [Group G] [Finite G] (ν : Law G) (E : G → Prop) :
    (unif G).pr E = (unif G).ex fun π => ν.pr fun σ => E (π * σ) :=
  pr_eq_perturbed law_mul_right ν E

section
variable [Fintype Ω] [Nonempty Ω]

/-- If each letter is related to at most a fraction `p` of the letters, then the image of one letter is related to the
images of `k` others with probability hardly more than `p ^ k`. -/
theorem pr_images_related_le {k : ℕ} {x : Fin (k + 1) → Ω} (distinct : Injective x) (R : Ω → Ω → Prop) {p : ℝ}
    (rare : ∀ a, (unif Ω).pr (R a) ≤ p) :
    ((unif (Perm Ω)).pr fun π => ∀ i : Fin k, R (π (x 0)) (π (x i.succ))) ≤
      p ^ k + (k + 1).choose 2 / Fintype.card Ω := by
  have independent : ((unif (Fin (k + 1) → Ω)).pr fun y => ∀ i : Fin k, R (y 0) (y i.succ)) ≤ p ^ k := by
    rw [unif_fun, Law.iid, Law.pi_finCons, Law.pr_bind]
    refine Law.ex_le_const _ fun a => ?_
    simp only [Law.pr_map, Fin.cons_zero, Fin.cons_succ]
    rw [Law.pr_iid_forall (unif Ω) (R a), Fintype.card_fin]
    exact pow_le_pow_left₀ (Law.pr_nonneg ..) (rare a) k
  have close := (close_perm_comp distinct).pr_le fun y => ∀ i : Fin k, R (y 0) (y i.succ)
  rw [pr_law, Fintype.card_fin] at close
  exact close.trans (add_le_add independent le_rfl)

/-- Chernoff's bound for the number of members of `S` that a uniform permutation sends into `T`. -/
theorem pr_small_overlap_le (place : ι ↪ Ω) (S : Finset ι) (T : Ω → Prop) [DecidablePred T] {M : ℝ} (nonneg : 0 ≤ M)
    (mean : M ≤ #S * (#{z | T z} / Fintype.card Ω)) :
    ((unif (Perm Ω)).pr fun π => #{i ∈ S | T (π (place i))} ≤ M / 2) ≤ Real.exp (-(M / 8)) := by
  have poisson := subPoisson_perm_sum (S.map place) (w := fun z => if T z then 1 else 0)
    fun z => by split_ifs <;> norm_num
  rw [card_map, ← Law.pr_eq, pr_unif] at poisson
  simpa only [sum_map, natCast_card_filter] using poisson.half mean nonneg

end

/-! ## Exchanging letters across the boundary of a set -/

/-- Disjoint pairs of letters, each with one letter inside `A` and one outside. -/
structure Pairing (ι : Type) (A : Finset Ω) where
  inside : ι ↪ Ω
  outside : ι ↪ Ω
  inside_mem : ∀ i, inside i ∈ A
  outside_notMem : ∀ i, outside i ∉ A

namespace Pairing
variable {A : Finset Ω} (P : Pairing ι A) (coins : ι → Bool)

/-- The letter belongs to no pair. -/
def Avoids (z : Ω) : Prop := ∀ i, P.inside i ≠ z ∧ P.outside i ≠ z

theorem trichotomy (z : Ω) : (∃ i, P.inside i = z) ∨ (∃ i, P.outside i = z) ∨ P.Avoids z := by
  unfold Avoids
  grind

theorem exists_exchange : ∃ σ : Perm Ω, (∀ i, σ (P.inside i) = if coins i then P.outside i else P.inside i) ∧
    (∀ i, σ (P.outside i) = if coins i then P.inside i else P.outside i) ∧ ∀ z, P.Avoids z → σ z = z := by
  let f := extend P.inside (fun i => if coins i then P.outside i else P.inside i)
    (extend P.outside (fun i => if coins i then P.inside i else P.outside i) id)
  have inside (i : ι) : f (P.inside i) = _ := P.inside.injective.extend_apply ..
  have outside (i : ι) : f (P.outside i) = _ :=
    (extend_apply' _ _ _ fun ⟨j, eq⟩ => P.outside_notMem i (eq ▸ P.inside_mem j)).trans
      (P.outside.injective.extend_apply ..)
  have avoided (z : Ω) (hz : P.Avoids z) : f z = z :=
    (extend_apply' _ _ _ fun ⟨i, eq⟩ => (hz i).1 eq).trans (extend_apply' _ _ _ fun ⟨i, eq⟩ => (hz i).2 eq)
  refine ⟨Involutive.toPerm f fun z => ?_, inside, outside, avoided⟩
  obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ | hz := P.trichotomy z
  · by_cases h : coins i <;> simp [inside, outside, h]
  · by_cases h : coins i <;> simp [inside, outside, h]
  · rw [avoided z hz, avoided z hz]

/-- The permutation that exchanges the letters of each pair whose coin shows `true`. -/
def exchange : Perm Ω := (P.exists_exchange coins).choose

theorem exchange_inside (i : ι) : P.exchange coins (P.inside i) = if coins i then P.outside i else P.inside i :=
  (P.exists_exchange coins).choose_spec.1 i

theorem exchange_outside (i : ι) : P.exchange coins (P.outside i) = if coins i then P.inside i else P.outside i :=
  (P.exists_exchange coins).choose_spec.2.1 i

theorem exchange_of_avoids {z : Ω} (hz : P.Avoids z) : P.exchange coins z = z :=
  (P.exists_exchange coins).choose_spec.2.2 z hz

end Pairing
end KeysThatCompose
