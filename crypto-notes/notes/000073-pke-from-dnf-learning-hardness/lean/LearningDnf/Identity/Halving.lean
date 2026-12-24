import LearningDnf.Identity.Tools

/-! # The algebra that halves the degree

Think of σ and z as bits that the referee knows, and of η and z + σ η as bits that the players can compute. -/

noncomputable section
namespace LearningDnf.Identity
open Pke Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

/-- Up to a function of what the players know, σ times a monomial of degree 2d + 1 in η has degree d in η. -/
theorem halve_degree {M : Finset ι} (small : #M ≤ 2 * d + 1) : ∃ Ψ : (ι → F2) → (ι → F2) → F2,
    ∀ (σ : F2) (z : ι → F2), DegLE (fun η => σ * monom M η + Ψ η fun k => z k + σ * η k) d := by
  -- Write η = η' + (η + η') and multiply out. The players take the terms with few factors of the second kind.
  let term (η η' : ι → F2) (A : Finset M) : F2 := (∏ k ∈ A, η' k) * ∏ k ∈ Aᶜ, (η k + η' k)
  have all (η η' : ι → F2) : monom M η = ∑ A, term η η' A := by
    rw [← Fintype.prod_add (fun k : M => η' k) fun k => η k + η' k, monom, ← prod_coe_sort M]
    exact prod_congr rfl fun k _ => by rw [add_comm (η k), add_add_cancel_left]
  have shifted (z : ι → F2) (A : Finset M) : DegLE (fun η : ι → F2 => ∏ k ∈ A, (η k + z k)) #A :=
    (DegLE.prod A (d := fun _ => 1) fun k _ => (DegLE.apply k.1).add (.const (z k))).mono (by simp)
  refine ⟨fun η η' => ∑ A with #Aᶜ ≤ d, term η η' A, fun σ z => ?_⟩
  rcases F2.eq_zero_or_one σ with rfl | rfl
  · -- Now η' = z, so the players' terms have small degree.
    refine (DegLE.sum {A : Finset M | #Aᶜ ≤ d} fun A hA =>
      ((DegLE.const (d := 0) (∏ k ∈ A, z k)).mul (shifted z Aᶜ)).mono ?_).congr fun η => ?_
    · exact (Nat.zero_add _).le.trans (mem_filter.1 hA).2
    · simp only [term, zero_mul, zero_add, add_zero]
  · -- Now η + η' = z, so the other terms have small degree.
    refine (DegLE.sum {A : Finset M | ¬#Aᶜ ≤ d} fun A hA =>
      ((shifted z A).mul (DegLE.const (d := 0) (∏ k ∈ Aᶜ, z k))).mono ?_).congr fun η => ?_
    · have many := (mem_filter.1 hA).2
      have total : #A + #Aᶜ = #M := by simpa using card_add_card_compl A
      omega
    · simp only [one_mul]
      rw [all η fun k => z k + η k, ← sum_filter_add_sum_filter_not univ fun A : Finset M => #Aᶜ ≤ d, add_add_cancel_middle]
      exact sum_congr rfl fun A _ => congrArg₂ (· * ·) (prod_congr rfl fun k _ => add_comm _ _)
        (prod_congr rfl fun k _ => by beta_reduce; rw [add_comm (z k), add_add_cancel_left])

variable (P : Type) [Fintype P] [Nonempty P]

/-- A function of sums of pieces is a sum of functions that each read one piece of every sum. -/
theorem expand_in_pieces (g : (ι → F2) → F2) :
    ∃ g' : (ι → P) → (ι → F2) → F2, ∀ z : ι → P → F2, g (fun k => ∑ i, z k i) = ∑ π, g' π fun k => z k (π k) := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty P›
  refine ⟨fun π x => ∑ w : ι → F2, g w * ∏ k, (x k + if π k = i₀ then w k + 1 else 0), fun z => ?_⟩
  rw [eq_sum_indicators g, sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [← mul_sum, ← Fintype.prod_sum fun k i => z k i + if i = i₀ then w k + 1 else 0]
  simp [sum_add_distrib]

/-- The same for a polynomial in η whose coefficients are such functions. -/
theorem expand_polynomial {F : (ι → F2) → (ι → F2) → F2} (low : ∀ z, DegLE (F z) d) :
    ∃ g : Finset ι × (ι → P) → (ι → F2) → F2, (∀ p x, d < #p.1 → g p x = 0) ∧
      ∀ (z : ι → P → F2) η, F (fun k => ∑ i, z k i) η = ∑ p, g p (fun k => z k (p.2 k)) * monom p.1 η := by
  choose c large expansion using fun z => (low z).exists_coeff
  choose g pieces using fun M => expand_in_pieces P fun z => c z M
  refine ⟨fun p x => if d < #p.1 then 0 else g p.1 p.2 x, fun p x h => ite_eq_left h, fun z η => ?_⟩
  rw [expansion, Fintype.sum_prod_type]
  refine sum_congr rfl fun M _ => ?_
  by_cases h : d < #M
  · simp [large _ M h, h]
  · simp only [ite_eq_right h, pieces M z, sum_mul]

end LearningDnf.Identity
