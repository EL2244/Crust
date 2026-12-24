import RankBarrier.Background.HasseDerivatives
import Shared.LinearAlgebra.Subspaces

/-!
# Spans of derivatives, and Petridis's argument (Appendix A.1, and Step 2 of Lemma A.2)

For a subspace `S` of `K^ν` and a set `Λ` of exponents, `ΛS` is the span of the derivatives `∂^α u` with `α ∈ Λ` and `u ∈ S`.
These operations commute, like the addition of sets in an abelian group, and Petridis's proof of the Plünnecke inequality
carries over to them.
-/

noncomputable section

namespace RankBarrier

open Module Finset

variable {F ν : Type} [Field F] {h : ℕ} {Λ Λ' : Finset (Fin h →₀ ℕ)} {α : Fin h →₀ ℕ}
  {S T : Submodule (RationalFn F h) (ν → RationalFn F h)}

local notation "K" => RationalFn F h

/-! ## Derivatives of vectors -/

/-- The Hasse derivative `∂^α u` of a vector. -/
def hasseVec (α : Fin h →₀ ℕ) : (ν → K) →+ ν → K := (hasse α).toAddMonoidHom.compLeft ν

theorem hasseVec_apply (α : Fin h →₀ ℕ) (u : ν → K) (i : ν) : hasseVec α u i = hasse α (u i) := rfl

@[simp] theorem hasseVec_zero (u : ν → K) : hasseVec 0 u = u := funext fun _ => hasse_zero _

theorem hasseVec_smul (α : Fin h →₀ ℕ) (c : K) (u : ν → K) :
    hasseVec α (c • u) = ∑ x ∈ antidiagonal α, hasse x.1 c • hasseVec x.2 u :=
  funext fun i => by simp [hasseVec_apply, hasse_mul, Finset.sum_apply]

theorem hasseVec_hasseVec (α β : Fin h →₀ ℕ) (u : ν → K) :
    hasseVec α (hasseVec β u) = (multiChoose α β : K) • hasseVec (α + β) u :=
  funext fun _ => hasse_hasse _ _ _

theorem lineDeriv_eq_sum (y : Fin h → K) (k : ℕ) (u : ν → K) :
    lineDeriv y k u = ∑ α ∈ MvPolynomial.monomialsOfDegree (Fin h) k, (∏ j, y j ^ α j) • hasseVec α u :=
  funext fun i => by simp only [lineDeriv, coeff_alongLine, Finset.sum_apply]; rfl

private theorem exists_linear_modulo {L V : Type} [Field L] [AddCommGroup V] [Module L V] {S T : Submodule L V} (D : V →+ V)
    (linear : ∀ c : L, ∀ u ∈ S, D (c • u) - c • D u ∈ T) : ∃ A : S →ₗ[L] V ⧸ T, ∀ u : S, A u = T.mkQ (D u.1) :=
  ⟨⟨⟨fun u => T.mkQ (D u.1), fun _ _ => by simp⟩, fun c u => (Submodule.Quotient.eq T).2 (linear c u u.2)⟩, fun _ => rfl⟩

/-- Modulo the lower derivatives, a derivative is linear over `K`. -/
theorem exists_inducedDeriv (lower : ∀ β < α, ∀ u ∈ S, hasseVec β u ∈ T) :
    ∃ A : S →ₗ[K] (ν → K) ⧸ T, ∀ u : S, A u = T.mkQ (hasseVec α u.1) := by
  refine exists_linear_modulo (hasseVec α) fun c u hu => ?_
  rw [hasseVec_smul, ← add_sum_erase _ _ (by simp : (0, α) ∈ antidiagonal α), hasse_zero, add_sub_cancel_left]
  refine sum_mem fun ⟨β, β'⟩ mem => T.smul_mem _ (lower _ ?_ u hu)
  obtain ⟨ne, rfl⟩ : (β, β') ≠ (0, α) ∧ β + β' = α := by simpa only [mem_erase, HasAntidiagonal.mem_antidiagonal] using mem
  exact le_add_self.lt_of_ne fun e => ne (by simpa using e)

/-! ## Their spans -/

/-- The span `ΛS` of the derivatives `∂^α u` with `α ∈ Λ` and `u ∈ S`. -/
def derivSpan (Λ : Finset (Fin h →₀ ℕ)) (S : Submodule K (ν → K)) : Submodule K (ν → K) :=
  .span K {w | ∃ α ∈ Λ, ∃ u ∈ S, hasseVec α u = w}

theorem derivSpan_le : derivSpan Λ S ≤ T ↔ ∀ α ∈ Λ, ∀ u ∈ S, hasseVec α u ∈ T :=
  Submodule.span_le.trans ⟨fun le α hα u hu => le ⟨α, hα, u, hu, rfl⟩, fun mem _ ⟨α, hα, u, hu, e⟩ => e ▸ mem α hα u hu⟩

theorem hasseVec_mem_derivSpan {u : ν → K} (hα : α ∈ Λ) (hu : u ∈ S) : hasseVec α u ∈ derivSpan Λ S :=
  derivSpan_le.1 le_rfl α hα u hu

theorem derivSpan_mono (hΛ : Λ ⊆ Λ') (hS : S ≤ T) : derivSpan Λ S ≤ derivSpan Λ' T :=
  derivSpan_le.2 fun _ hα _ hu => hasseVec_mem_derivSpan (hΛ hα) (hS hu)

theorem le_derivSpan (zero : 0 ∈ Λ) : S ≤ derivSpan Λ S := fun _ hu => by simpa using hasseVec_mem_derivSpan zero hu

theorem derivSpan_eq_self (zero : 0 ∈ Λ) (only : ∀ α ∈ Λ, α = 0) : derivSpan Λ S = S :=
  le_antisymm (derivSpan_le.2 fun α hα u hu => by rwa [only α hα, hasseVec_zero]) (le_derivSpan zero)

/-- **Fact (i).** For sets of exponents that are closed downward, the operations `S ↦ ΛS` commute. -/
theorem derivSpan_comm_le (closed : IsLowerSet (SetLike.coe Λ)) : derivSpan Λ (derivSpan Λ' S) ≤ derivSpan Λ' (derivSpan Λ S) := by
  refine derivSpan_le.2 fun α hα w hw => ?_
  induction hw using Submodule.span_induction generalizing α with
  | mem w hw =>
    obtain ⟨β, hβ, u, hu, rfl⟩ := hw
    rw [hasseVec_hasseVec, multiChoose_comm, add_comm, ← hasseVec_hasseVec]
    exact hasseVec_mem_derivSpan hβ (hasseVec_mem_derivSpan hα hu)
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ ih ih' => rw [map_add]; exact add_mem (ih α hα) (ih' α hα)
  | smul c _ _ ih =>
    rw [hasseVec_smul]
    exact sum_mem fun x hx => Submodule.smul_mem _ _ (ih _ (closed (HasAntidiagonal.antidiagonal.snd_le hx) hα))

variable [Fintype ν]

/-- **Fact (ii).** With `Λ⁺ = Λ ∪ {α}`, the derivative `∂^α` maps `S` linearly onto `Λ⁺S / ΛS`. We record its kernel. -/
theorem exists_derivKernel (lower : ∀ β < α, β ∈ Λ) (S : Submodule K (ν → K)) :
    ∃ kernel ≤ S, (∀ U ≤ S, U ≤ kernel ↔ derivSpan (insert α Λ) U ≤ derivSpan Λ S) ∧
      finrank K (derivSpan (insert α Λ) S) + finrank K kernel = finrank K (derivSpan Λ S) + finrank K S := by
  obtain ⟨A, hA⟩ := exists_inducedDeriv (S := S) fun β hβ _ => hasseVec_mem_derivSpan (lower β hβ)
  have mem_ker (u : S) : A u = 0 ↔ hasseVec α u.1 ∈ derivSpan Λ S := hA u ▸ Submodule.Quotient.mk_eq_zero _
  refine ⟨(LinearMap.ker A).map S.subtype, Submodule.map_subtype_le _ _, fun U hU => ?_, ?_⟩
  · rw [derivSpan_le, forall_mem_insert]
    refine ⟨fun le => ⟨fun u hu => ?_, fun β hβ u hu => hasseVec_mem_derivSpan hβ (hU hu)⟩,
      fun le u hu => ⟨⟨u, hU hu⟩, (mem_ker _).2 (le.1 u hu), rfl⟩⟩
    obtain ⟨u, zero, rfl⟩ := le hu
    exact (mem_ker u).1 zero
  have onto : (derivSpan (insert α Λ) S).map (derivSpan Λ S).mkQ = LinearMap.range A := by
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap, derivSpan_le, forall_mem_insert]
      exact ⟨fun u hu => ⟨⟨u, hu⟩, hA _⟩, fun β hβ u hu =>
        ⟨0, A.map_zero.trans ((Submodule.Quotient.mk_eq_zero _).2 (hasseVec_mem_derivSpan hβ hu)).symm⟩⟩
    · rintro _ ⟨u, rfl⟩
      exact ⟨_, hasseVec_mem_derivSpan (mem_insert_self α Λ) u.2, (hA u).symm⟩
  have quotient := Submodule.finrank_map_add_finrank_inf_ker (derivSpan Λ S).mkQ (derivSpan (insert α Λ) S)
  rw [onto, Submodule.ker_mkQ, inf_eq_right.2 (derivSpan_mono (subset_insert α Λ) le_rfl)] at quotient
  rw [Submodule.finrank_map_subtype_eq, ← quotient, ← A.finrank_range_add_finrank_ker]
  ring

/-! ## Petridis's argument -/

/-- By how much `ΘS` exceeds `rate` times the dimension of `S`. -/
def excess (Θ : Finset (Fin h →₀ ℕ)) (rate : ℝ) (S : Submodule K (ν → K)) : ℝ :=
  finrank K (derivSpan Θ S) - rate * finrank K S

variable {Θ : Finset (Fin h →₀ ℕ)} {rate : ℝ}

theorem exists_least_excess (Θ : Finset (Fin h →₀ ℕ)) (rate : ℝ) (S : Submodule K (ν → K)) :
    ∃ S' ≤ S, ∀ U ≤ S, excess Θ rate S' ≤ excess Θ rate U := by
  have bound (U : Submodule K (ν → K)) : finrank K U < Fintype.card ν + 1 := Nat.lt_succ_of_le U.finrank_le_card
  have finite : (excess Θ rate '' {U | U ≤ S}).Finite :=
    (Set.finite_range fun d : Fin (Fintype.card ν + 1) × Fin (Fintype.card ν + 1) => (d.1 - rate * d.2 : ℝ)).subset <| by
      rintro _ ⟨U, -, rfl⟩
      exact ⟨(⟨_, bound (derivSpan Θ U)⟩, ⟨_, bound U⟩), rfl⟩
  obtain ⟨_, ⟨S', le, rfl⟩, least⟩ := Set.exists_min_image _ id finite ⟨_, S, le_refl S, rfl⟩
  exact ⟨S', le, fun U hU => least _ ⟨U, hU, rfl⟩⟩

/-- **Inequality (A.4).** If no subspace of `S` has a smaller excess, then one more derivative does not raise the excess. -/
theorem excess_insert_le (hΘ : IsLowerSet (SetLike.coe Θ)) (least : ∀ U ≤ S, excess Θ rate S ≤ excess Θ rate U) (hΛ : IsLowerSet (SetLike.coe Λ))
    (hα : IsLowerSet (SetLike.coe (insert α Λ))) : excess Θ rate (derivSpan (insert α Λ) S) ≤ excess Θ rate (derivSpan Λ S) := by
  have comm {Λ : Finset (Fin h →₀ ℕ)} (hΛ : IsLowerSet (SetLike.coe Λ)) (U : Submodule K (ν → K)) : derivSpan Λ (derivSpan Θ U) = derivSpan Θ (derivSpan Λ U) :=
    (derivSpan_comm_le hΛ).antisymm (derivSpan_comm_le hΘ)
  have lower : ∀ β < α, β ∈ Λ := fun β hβ => (mem_insert.1 (hα hβ.le (mem_insert_self α Λ))).resolve_left hβ.ne
  obtain ⟨kernel, le, spec, dim⟩ := exists_derivKernel lower S
  obtain ⟨kernel', -, spec', dim'⟩ := exists_derivKernel lower (derivSpan Θ S)
  -- By commutativity, the kernel of `∂^α` on `ΘS` contains `Θ` of its kernel on `S`.
  have contains : derivSpan Θ kernel ≤ kernel' := (spec' _ (derivSpan_mono subset_rfl le)).2 <| by
    rw [comm hα, comm hΛ]
    exact derivSpan_mono subset_rfl ((spec _ le).1 le_rfl)
  rw [comm hα, comm hΛ] at dim'
  have contains := (Nat.cast_le (α := ℝ)).2 (Submodule.finrank_mono contains)
  have dim := congrArg (Nat.cast (R := ℝ)) dim
  have dim' := congrArg (Nat.cast (R := ℝ)) dim'
  have least := least kernel le
  simp only [excess, Nat.cast_add] at least dim dim' ⊢
  linear_combination least + contains + dim' - rate * dim

/-- **Petridis's lemma.** If no subspace of `S` has a smaller excess than `S`, then no span `ΛS` has a larger one. -/
theorem excess_derivSpan_le (hΘ : IsLowerSet (SetLike.coe Θ)) (least : ∀ U ≤ S, excess Θ rate S ≤ excess Θ rate U) (hΛ : IsLowerSet (SetLike.coe Λ))
    (zero : 0 ∈ Λ) : excess Θ rate (derivSpan Λ S) ≤ excess Θ rate S := by
  induction Λ using Finset.strongInduction with | H Λ ih => ?_
  obtain ⟨α, hα, maximal⟩ := Λ.exists_maximalFor id ⟨0, zero⟩
  by_cases top : α = 0
  · subst top
    rw [derivSpan_eq_self zero fun β hβ => (maximal hβ fun _ => Nat.zero_le _).antisymm fun _ => Nat.zero_le _]
  have rest : IsLowerSet (SetLike.coe (Λ.erase α)) := coe_erase α Λ ▸ hΛ.erase fun _ hβ le => (maximal hβ le).antisymm le
  have step := excess_insert_le hΘ least rest (α := α)
  rw [insert_erase hα] at step
  exact (step hΛ).trans (ih _ (erase_ssubset hα) rest (mem_erase.2 ⟨Ne.symm top, zero⟩))

end RankBarrier
