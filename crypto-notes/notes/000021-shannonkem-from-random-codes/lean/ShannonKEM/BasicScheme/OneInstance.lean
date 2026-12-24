import ShannonKEM.Quantum.Near
import ShannonKEM.Quantum.Solver.Trial
/-!
# Asking about a set of columns

A trial replaces the columns in a set `V` by new ones, permutes all columns, eliminates, and recombines
the rows. If `V` has no error, the syndrome is still a syndrome. Otherwise a column that was replaced is a
one-time pad on it. Recombining the rows (`Mixer.recombining`) makes the distinguisher's rate right for
almost every single matrix, and not only on average.
-/
noncomputable section
namespace ShannonKEM.KEM.Basic
open Finset Function Solver
variable {α β γ ν ρ Ω : Type}

/-! ## Uniform columns -/

section
variable [Fintype ν] [DecidableEq ν] [Fintype ρ]

/-- A sum of columns is uniform if one of them is. -/
theorem ex_combine_update {e : Bits ν} {j : ν} (error : e j = 1) (H : ν → Bits ρ) (φ : Bits ρ → ℝ) :
    ((unif (Bits ρ)).ex fun h => φ (combine e (update H j h))) = (unif _).ex φ := by
  have pad (h) : combine e (update H j h) = (∑ i ∈ univ.erase j, if e i = 1 then H i else 0) + h := by
    rw [combine, ← add_sum_erase _ _ (mem_univ j), ite_eq_left error, update_self, add_comm]
    exact congrArg (· + h) (sum_congr rfl fun i hi => by rw [update_of_ne (ne_of_mem_erase hi)])
  simp only [pad]
  exact ex_unif_comp (law_add_left _) φ

/-- The columns in `S` are linearly independent. -/
def Independent (H : ν → Bits ρ) (S : ν → Prop) : Prop :=
  ∀ u : Bits ν, (∀ j, u j = 1 → S j) → combine u H = 0 → u = 0

theorem pr_dependent (S : Finset ν) :
    ((unif (ν → Bits ρ)).pr fun H => ¬ Independent H (· ∈ S)) ≤ 2 ^ S.card / 2 ^ Fintype.card ρ := by
  classical
  let U := univ.filter fun u : Bits ν => (∀ j, u j = 1 → j ∈ S) ∧ u ≠ 0
  have few : U.card ≤ 2 ^ S.card := by
    rw [← card_powerset, ← card_image_of_injective U ones_injective]
    refine card_le_card fun s hs => ?_
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hs
    exact mem_powerset.2 fun j hj => (mem_filter.1 hu).2.1 j (mem_filter.1 hj).2
  have each (u) (hu : u ∈ U) :
      ((unif (ν → Bits ρ)).pr fun H => combine u H = 0) = 1 / 2 ^ Fintype.card ρ := by
    obtain ⟨j, hj⟩ := not_forall.1 fun h => (mem_filter.1 hu).2.2 (funext h)
    rw [Law.pr, ← ex_update j]
    refine Eq.trans (b := (unif (ν → Bits ρ)).ex fun _ => 1 / 2 ^ Fintype.card ρ)
      (Law.ex_congr _ fun H => ?_) (Law.ex_const _ _)
    have uniform : (law fun h => combine u (update H j h)) = unif (Bits ρ) :=
      Law.ext' (ex_combine_update ((bit_cases _).resolve_left hj) H)
    have mass : (unif (Bits ρ)).mass 0 = 1 / 2 ^ Fintype.card ρ := by simp [mass_unif]
    rwa [← uniform] at mass
  calc _ ≤ (unif (ν → Bits ρ)).pr fun H => ∃ u ∈ U, combine u H = 0 :=
        Law.pr_mono _ fun H dependent => by
          by_contra none
          exact dependent fun u inside zero => by
            by_contra ne; exact none ⟨u, mem_filter.2 ⟨mem_univ _, inside, ne⟩, zero⟩
    _ ≤ _ := Law.pr_exists_mem_le _ _ _
    _ ≤ _ := by
        rw [sum_congr rfl each, sum_const, nsmul_eq_mul, mul_one_div]
        exact div_le_div_of_nonneg_right (by exact_mod_cast few) (by positivity)

open Classical in
/-- The columns in `V` are replaced by those of `F`. -/
def resample (V : ν → Prop) (F H : ν → Bits ρ) : ν → Bits ρ := fun j => if V j then F j else H j

theorem ex_resample (V : ν → Prop) (φ : (ν → Bits ρ) → ℝ) :
    ((unif _).ex fun H => (unif _).ex fun F => φ (resample V F H)) = (unif _).ex φ := by
  rw [unif_fun ν (Bits ρ)]
  exact congrArg (·.ex φ)
    (@Law.pi_resample _ _ _ (fun _ : ν => unif (Bits ρ)) V fun _ => Classical.propDecidable _)

/-- **A replaced error is a one-time pad**: the syndrome is uniform, and independent of the new matrix. -/
theorem ex_resample_error {V : ν → Prop} {e : Bits ν} {j : ν} (error : e j = 1) (inside : V j)
    (φ : (ν → Bits ρ) → Bits ρ → ℝ) :
    ((unif _).ex fun H => (unif _).ex fun F => φ (resample V F H) (combine e H)) =
      (unif _).ex fun H => (unif _).ex (φ H) := by
  have gone (F H : ν → Bits ρ) (h) : resample V F (update H j h) = resample V F H :=
    funext fun i => by by_cases same : i = j <;> simp [resample, same, inside]
  rw [← ex_update j, ← ex_resample V fun H => (unif _).ex (φ H)]
  simp only [gone]
  exact Law.ex_congr _ fun H =>
    (ex_combine_update error H fun s => (unif _).ex fun F => φ (resample V F H) s).trans (Law.ex_comm _ _ _)

end

/-! ## Accuracy on the scale of square roots -/

/-- The squared distance of the square roots. -/
def rootGap (p q : ℝ) : ℝ := (√p - √q) ^ 2

theorem rootGap_ex_le (μ : Law Ω) {p q : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ ω, 0 ≤ q ω) :
    rootGap (μ.ex p) (μ.ex q) ≤ μ.ex fun ω => rootGap (p ω) (q ω) := by
  have root (ω) := abs_le.1 (Real.sqrt_sq_eq_abs (√(p ω) - √(q ω))).ge
  have up := Near.sqrt_ex_le μ (e := fun ω => (√(p ω) - √(q ω)) ^ 2) hp hq (fun _ => sq_nonneg _)
    fun ω => by linarith [root ω]
  have down := Near.sqrt_ex_le μ (e := fun ω => (√(p ω) - √(q ω)) ^ 2) hq hp (fun _ => sq_nonneg _)
    fun ω => by linarith [root ω]
  unfold rootGap
  rw [← Real.sq_sqrt (μ.ex_nonneg (fun ω => (√(p ω) - √(q ω)) ^ 2) fun _ => sq_nonneg _)]
  exact sq_le_sq' (by linarith) (by linarith)

private theorem rootGap_le_abs {p : ℝ} (hp : 0 ≤ p) (q : ℝ) :
    rootGap p q ≤ |p - q| ∧ p * rootGap p q ≤ (q - p) ^ 2 := by
  obtain ⟨x, x0, rfl⟩ : ∃ x, 0 ≤ x ∧ x ^ 2 = p := ⟨√p, Real.sqrt_nonneg p, Real.sq_sqrt hp⟩
  rw [rootGap, Real.sqrt_sq x0]
  rcases le_total q 0 with hq | hq
  · rw [Real.sqrt_eq_zero_of_nonpos hq]
    exact ⟨by linarith [le_abs_self (x ^ 2 - q)], by nlinarith [mul_nonneg (neg_nonneg.2 hq) hp, sq_nonneg q]⟩
  obtain ⟨y, y0, rfl⟩ : ∃ y, 0 ≤ y ∧ y ^ 2 = q := ⟨√q, Real.sqrt_nonneg q, Real.sq_sqrt hq⟩
  rw [Real.sqrt_sq y0]
  refine ⟨?_, by linarith [show 0 ≤ (x - y) ^ 2 * (2 * x * y + y ^ 2) by positivity]⟩
  rcases le_total x y with h | h
  · linarith [neg_abs_le (x ^ 2 - y ^ 2), mul_le_mul_of_nonneg_left h x0]
  · linarith [le_abs_self (x ^ 2 - y ^ 2), mul_le_mul_of_nonneg_left h y0]

/-- A variance that is proportional to the mean is the same accuracy everywhere on this scale. -/
theorem rootGap_of_accurate [Finite Ω] [Nonempty Ω] {r : Ω → ℝ} {p ε fail : ℝ}
    (h : Accurate ε fail r p) (hr : ∀ ω, 0 ≤ r ω) (hp : 0 ≤ p) (hε : 0 ≤ ε) :
    ((unif Ω).ex fun ω => rootGap (r ω) p) ≤ 2 * (ε + fail) := by
  obtain ⟨r', close, variance⟩ := h
  have ideal : ((unif Ω).ex fun ω => rootGap p (r' ω)) ≤ ε := by
    rcases hp.eq_or_lt with rfl | pos
    · have jensen := (unif Ω).ex_sq_le fun ω => |0 - r' ω|
      simp only [abs_sub_comm (0 : ℝ), sq_abs] at jensen
      refine (Law.ex_mono _ fun ω => (rootGap_le_abs le_rfl _).1.trans_eq (abs_sub_comm _ _)).trans ?_
      nlinarith
    · have := (unif Ω).ex_mono fun ω => (rootGap_le_abs hp (r' ω)).2
      rw [Law.ex_const_mul] at this
      exact le_of_mul_le_mul_left (by linarith [mul_nonneg hε (sq_nonneg p)]) pos
  calc _ ≤ (unif Ω).ex fun ω => 2 * (rootGap p (r' ω) + |r ω - r' ω|) := Law.ex_mono _ fun ω => by
        have := (rootGap_le_abs (hr ω) (r' ω)).1
        unfold rootGap at this ⊢
        linarith [sq_nonneg (√(r ω) - 2 * √(r' ω) + √p)]
    _ ≤ _ := by rw [Law.ex_const_mul, Law.ex_add]; linarith

/-! ## One instance suffices -/

variable [Fintype α] [DecidableEq α] [Fintype β] [Fintype γ] (E : Elimination α (β ⊕ γ))
  (ψ : (Option α → Bits (α ⊕ β)) → ℝ)

/-- The paper's ρ_V(H): the probability that the distinguisher `ψ` accepts in the trial for `V`. -/
def blockRate (V : α ⊕ α → Prop) (H : α ⊕ α → Bits (α ⊕ β ⊕ γ)) (s : Bits (α ⊕ β ⊕ γ)) : ℝ :=
  (unif (Equiv.Perm (α ⊕ α))).ex fun π => (unif _).ex fun F =>
    rate E (.uniform _ _) ψ π.symm (resample V F H) s

variable {ψ} (hψ : ∀ M, 0 ≤ ψ M ∧ ψ M ≤ 1) {V : α ⊕ α → Prop} {e : Bits (α ⊕ α)}
include hψ

private theorem for_each_permutation {p : Equiv.Perm (α ⊕ α) → ℝ} (hp : ∀ π, 0 ≤ p π) {b : ℝ}
    (h : ∀ π : Equiv.Perm (α ⊕ α), ((unif _).ex fun H => (unif _).ex fun F =>
      rootGap (rate E (.uniform _ _) ψ π.symm (resample V F H) (combine e H)) (p π)) ≤ b) :
    ((unif _).ex fun H => rootGap (blockRate E ψ V H (combine e H)) ((unif _).ex p)) ≤ b := by
  have nonneg (σ : α ⊕ α → α ⊕ α) (H s) : 0 ≤ rate E (.uniform _ _) ψ σ H s := (ex_mem _ fun _ => hψ _).1
  refine (Law.ex_mono _ fun H =>
    rootGap_ex_le _ (fun _ => Law.ex_nonneg _ _ fun _ => nonneg _ _ _) hp).trans ?_
  rw [Law.ex_comm]
  refine Law.ex_le_const _ fun π => (Law.ex_mono _ fun H => ?_).trans (h π)
  simpa only [Law.ex_const] using
    rootGap_ex_le (unif _) (fun F => nonneg π.symm (resample V F H) (combine e H)) fun _ => hp π

/-- For an error-free set, the rate is close to that on the syndrome of a shuffled `e`. -/
theorem rate_without_error (free : ∀ j, e j = 1 → ¬ V j) :
    ((unif _).ex fun H => rootGap (blockRate E ψ V H (combine e H))
      ((unif (Equiv.Perm (α ⊕ α))).ex fun π => syndromeRate ψ (e ∘ π.symm))) ≤
      2 * (1 / 2 ^ Fintype.card γ + E.fail) := by
  refine for_each_permutation E hψ (fun _ => (ex_mem _ fun _ => hψ _).1) fun π => ?_
  have same (F H : α ⊕ α → Bits (α ⊕ β ⊕ γ)) : combine e (resample V F H) = combine e H :=
    sum_congr rfl fun j _ => by by_cases h : e j = 1 <;> simp [resample, h, free j]
  have close := rootGap_of_accurate
    (accurate_complete E (.uniform _ _) hψ π.symm.injective (e := e) fun j _ => π.symm.surjective j)
    (fun _ => (ex_mem _ fun _ => hψ _).1) (ex_mem _ fun _ => hψ _).1 (by positivity)
  rw [← ex_resample V] at close
  simp only [same] at close
  exact close

/-- For a set with an error, the rate is close to that on a uniform vector. -/
theorem rate_with_error {j : α ⊕ α} (error : e j = 1) (inside : V j) :
    ((unif _).ex fun H => rootGap (blockRate E ψ V H (combine e H)) ((unif _).ex ψ)) ≤
      2 * (1 / 2 ^ Fintype.card γ + E.fail) := by
  rw [← (unif (Equiv.Perm (α ⊕ α))).ex_const ((unif _).ex ψ)]
  refine for_each_permutation E hψ (fun _ => (ex_mem _ hψ).1) fun π => ?_
  have close := rootGap_of_accurate (accurate_uniform E (.uniform _ _) hψ π.symm.injective)
    (fun _ => (ex_mem _ fun _ => hψ _).1) (ex_mem _ hψ).1 (by positivity)
  rw [ex_unif_pair] at close
  exact (ex_resample_error error inside
    fun H s => rootGap (rate E (.uniform _ _) ψ π.symm H s) ((unif _).ex ψ)).trans_le
    close

end ShannonKEM.KEM.Basic
