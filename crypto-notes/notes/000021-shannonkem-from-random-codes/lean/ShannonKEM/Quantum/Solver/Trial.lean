import ShannonKEM.Quantum.Solver.Accuracy
import ShannonKEM.Quantum.Solver.Mixing
import ShannonKEM.Quantum.Solver.Selections
/-!
# One trial

A trial selects some columns of the instance, turns the first of them into unit vectors, recombines the
rows, and gives the other selected columns and the syndrome to the test. If the selection omits no
error, the test sees a uniform matrix and a syndrome for it. If an error is omitted or resampled, its
column is a one-time pad on the syndrome, and the test sees a uniform vector.

The rows are `α ⊕ β ⊕ γ`. The unit vectors lie in `α`, the test reads `α ⊕ β`, and `γ` is spare.
-/
noncomputable section
namespace ShannonKEM.KEM.Solver
open Finset Sum Function
set_option linter.unusedSectionVars false

/-- Invertible row operations that turn uniform columns `P` into unit vectors, except with probability
`fail`. -/
structure Elimination (α ρ : Type) [Fintype α] [Fintype ρ] where
  apply : (α → Bits (α ⊕ ρ)) → Bits (α ⊕ ρ) →+ Bits (α ⊕ ρ)
  injective : ∀ P, Injective (apply P)
  fail : ℝ
  works : (unif (α → Bits (α ⊕ ρ))).pr
    (fun P => ¬ ∀ u, apply P (combine u P) = u ⧺ (0 : Bits ρ)) ≤ fail

variable {α β γ J ν : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype J] [Fintype ν]
  [DecidableEq ν]

/-- Add the combinations `Λ` of the spare rows to the other rows. -/
def mix (Λ : γ → Bits (α ⊕ β)) : Bits (α ⊕ β ⊕ γ) →+ Bits (α ⊕ β) :=
  AddMonoidHom.mk' (fun x => (x ∘ inl ⧺ x ∘ inr ∘ inl) + combine (x ∘ inr ∘ inr) Λ) fun x y => by
    rw [add_add_add_comm, ← combine_add]
    exact congrArg₂ (· + ·) (funext fun i => by cases i <;> rfl) rfl

theorem mix_units (Λ : γ → Bits (α ⊕ β)) (u : Bits α) :
    mix Λ (u ⧺ (0 : Bits (β ⊕ γ))) = u ⧺ (0 : Bits β) := by
  show (u ⧺ (0 : Bits β)) + combine 0 Λ = _
  rw [combine_zero, add_zero]

theorem mix_variance (mixer : Mixer γ (α ⊕ β)) {ψ : (J → Bits (α ⊕ β)) → ℝ}
    (hψ : ∀ M, 0 ≤ ψ M ∧ ψ M ≤ 1) {g : Bits (α ⊕ β ⊕ γ) → Bits (α ⊕ β ⊕ γ)} (hg : Injective g) :
    (unif (J → Bits (α ⊕ β ⊕ γ))).ex (fun X =>
      (mixer.law.ex (fun Λ => ψ fun j => mix Λ (g (X j))) - (unif _).ex ψ) ^ 2) ≤
    1 / 2 ^ Fintype.card γ * ((unif _).ex ψ * (1 - (unif _).ex ψ)) := by
  have variance : (unif _).variance ψ ≤ (unif _).ex ψ * (1 - (unif _).ex ψ) := by
    have : (unif _).ex (fun M => ψ M ^ 2) ≤ (unif _).ex ψ :=
      Law.ex_mono _ fun M => by nlinarith [(hψ M).1, (hψ M).2]
    rw [Law.variance_eq]
    linarith
  refine le_trans (le_of_eq ?_)
    ((mixer.recombining ψ).trans (mul_le_mul_of_nonneg_left variance (by positivity)))
  let φ (p : (J → Bits γ) × (J → Bits (α ⊕ β))) : ℝ :=
    (mixer.law.ex (fun Λ => ψ fun j => p.2 j + combine (p.1 j) Λ) - (unif _).ex ψ) ^ 2
  let split (X : J → Bits (α ⊕ β ⊕ γ)) : (J → Bits γ) × (J → Bits (α ⊕ β)) :=
    (fun j => X j ∘ inr ∘ inr, fun j => X j ∘ inl ⧺ X j ∘ inr ∘ inl)
  have bijective : Bijective fun (X : J → Bits (α ⊕ β ⊕ γ)) j => g (X j) :=
    Finite.injective_iff_bijective.1 fun X Y h => funext fun j => hg (congrFun h j)
  exact (ex_unif_comp (law_bijective bijective) fun X => φ (split X)).trans <|
    (ex_of_inverse split (fun p j => p.2 j ∘ inl ⧺ p.2 j ∘ inr ⧺ p.1 j)
      (fun X => by funext j i; rcases i with _ | _ | _ <;> rfl)
      (fun p => Prod.ext rfl (by funext j i; cases i <;> rfl)) φ).symm.trans (ex_unif_pair φ)

-- The test `ψ` reads the columns `some j` of a matrix, and one vector `none`.
variable (E : Elimination α (β ⊕ γ)) (mixer : Mixer γ (α ⊕ β)) (ψ : (Option J → Bits (α ⊕ β)) → ℝ)
  (σ : α ⊕ J → ν)

/-- The input of the test, for the selection `σ` and the instance `(H, s)`. -/
def trial (H : ν → Bits (α ⊕ β ⊕ γ)) (s : Bits (α ⊕ β ⊕ γ)) (Λ : γ → Bits (α ⊕ β)) :
    Option J → Bits (α ⊕ β) :=
  fun o => mix Λ (E.apply (H ∘ σ ∘ inl) (o.elim s (H ∘ σ ∘ inr)))

/-- The probability that a run accepts. -/
def rate (H : ν → Bits (α ⊕ β ⊕ γ)) (s : Bits (α ⊕ β ⊕ γ)) : ℝ :=
  mixer.law.ex fun Λ => ψ (trial E σ H s Λ)

/-- The test's rate on a uniform matrix and the syndrome of `f`. -/
def syndromeRate (f : Bits (α ⊕ J)) : ℝ :=
  (unif (J → Bits (α ⊕ β))).ex fun C => ψ fun o => o.elim (syn C f) C

variable {ψ σ} (hψ : ∀ M, 0 ≤ ψ M ∧ ψ M ≤ 1) (hσ : Injective σ) {e : Bits ν}
include hψ hσ

theorem accurate_uniform : Accurate (1 / 2 ^ Fintype.card γ) E.fail
    (fun p : (ν → Bits (α ⊕ β ⊕ γ)) × Bits (α ⊕ β ⊕ γ) => rate E mixer ψ σ p.1 p.2) ((unif _).ex ψ) := by
  refine ⟨fun p => rate E mixer ψ σ p.1 p.2, ?_, ?_⟩
  · simpa only [sub_self, abs_zero, Law.ex_const] using (Law.pr_nonneg _ _).trans E.works
  rw [ex_unif_pair]
  refine (ex_select hσ fun X => (unif (Bits (α ⊕ β ⊕ γ))).ex fun s =>
    (rate E mixer ψ id X s - (unif _).ex ψ) ^ 2).trans_le ?_
  rw [ex_append]
  refine Law.ex_le_const _ fun P => ?_
  have := mix_variance mixer hψ (E.injective P)
  rw [ex_option (Ω := Bits (α ⊕ β ⊕ γ))] at this
  exact this

/-- A complete selection shows the test a syndrome. -/
theorem accurate_complete (complete : Complete σ e) : Accurate (1 / 2 ^ Fintype.card γ) E.fail
    (fun H => rate E mixer ψ σ H (combine e H)) (syndromeRate ψ (e ∘ σ)) := by
  classical
  let ideal (X : α ⊕ J → Bits (α ⊕ β ⊕ γ)) : ℝ := mixer.law.ex fun Λ =>
    (fun C => ψ fun o => o.elim (syn C (e ∘ σ)) C) fun j => mix Λ (E.apply (X ∘ inl) (X (inr j)))
  refine ⟨fun H => ideal (H ∘ σ), le_trans ?_ E.works, ?_⟩
  · rw [Law.pr_eq, ← ex_select (hσ.comp inl_injective)]
    refine Law.ex_mono _ fun H => ?_
    by_cases works : ∀ u, E.apply (H ∘ σ ∘ inl) (combine u (H ∘ σ ∘ inl)) = u ⧺ (0 : Bits (β ⊕ γ))
    · rw [ite_eq_right (not_not_intro works)]
      refine (abs_eq_zero.2 (sub_eq_zero.2 (Law.ex_congr _ fun Λ => congrArg ψ ?_))).le
      have selected : combine e H = combine (e ∘ σ ∘ inl) (H ∘ σ ∘ inl) +
          combine (e ∘ σ ∘ inr) (H ∘ σ ∘ inr) := by
        refine Eq.trans ?_ (combine_sum (e ∘ σ) (H ∘ σ))
        rw [combine, ← sum_subset (subset_univ (univ.map ⟨σ, hσ⟩))
          fun j _ h => ite_eq_right fun one => h (by simpa using complete j one), sum_map]
        rfl
      funext o
      rcases o with _ | j
      · show mix Λ (E.apply (H ∘ σ ∘ inl) (combine e H)) = _
        rw [selected, map_add, map_add, works, mix_units, map_combine, map_combine]
        rfl
      · rfl
    · rw [ite_eq_left works]
      have a : 0 ≤ rate E mixer ψ σ H (combine e H) ∧ rate E mixer ψ σ H (combine e H) ≤ 1 :=
        ex_mem _ fun _ => hψ _
      have b : 0 ≤ ideal (H ∘ σ) ∧ ideal (H ∘ σ) ≤ 1 := ex_mem _ fun _ => hψ _
      exact abs_sub_le_iff.2 ⟨by linarith [a.2, b.1], by linarith [a.1, b.2]⟩
  · refine (ex_select hσ fun X => (ideal X - syndromeRate ψ (e ∘ σ)) ^ 2).trans_le ?_
    rw [ex_append]
    refine Law.ex_le_const _ fun P => ?_
    have := mix_variance mixer (ψ := fun C : J → Bits (α ⊕ β) => ψ fun o => o.elim (syn C (e ∘ σ)) C)
      (fun _ => hψ _) (E.injective P)
    simpa only [ideal, syndromeRate, elim_comp_inl, elim_inr] using this

/-! From here on an instance `ω` is the matrix together with one fresh column. -/

/-- A resampled error is a one-time pad on the syndrome. -/
theorem accurate_resampled_error {j : ν} (error : e j = 1) :
    Accurate (1 / 2 ^ Fintype.card γ) E.fail (fun ω : (ν → Bits (α ⊕ β ⊕ γ)) × Bits (α ⊕ β ⊕ γ) =>
      rate E mixer ψ σ (update ω.1 j ω.2) (combine e ω.1)) ((unif _).ex ψ) := by
  have pad : Injective fun p : (ν → Bits (α ⊕ β ⊕ γ)) × Bits (α ⊕ β ⊕ γ) =>
      (update p.1 j p.2, combine e p.1) := by
    rintro ⟨H, h⟩ ⟨H', h'⟩ eq
    obtain ⟨columns, total⟩ : update H j h = update H' j h' ∧ combine e H = combine e H' :=
      Prod.mk.inj eq
    have others (i : ν) (ne : i ≠ j) : H i = H' i := by simpa [ne] using congrFun columns i
    rw [combine, combine, ← add_sum_erase _ _ (mem_univ j), ← add_sum_erase _ _ (mem_univ j),
      ite_eq_left error, ite_eq_left error, Finset.sum_congr rfl (g := fun i => if e i = 1 then H' i else 0)
        fun i hi => by rw [others i (ne_of_mem_erase hi)]] at total
    refine Prod.ext (funext fun i => ?_) (by simpa using congrFun columns j)
    by_cases same : i = j
    exacts [same ▸ add_right_cancel total, others i same]
  simpa only using (accurate_uniform E mixer hψ hσ).comp _
    (ex_unif_comp (law_bijective (Finite.injective_iff_bijective.1 pad)))

open Classical in
/-- So is an omitted error. Hence only a complete selection changes the rate. -/
theorem accurate_selection (e : Bits ν) : Accurate (1 / 2 ^ Fintype.card γ) E.fail
    (fun ω : (ν → Bits (α ⊕ β ⊕ γ)) × Bits (α ⊕ β ⊕ γ) => rate E mixer ψ σ ω.1 (combine e ω.1))
    (if Complete σ e then syndromeRate ψ (e ∘ σ) else (unif _).ex ψ) := by
  split_ifs with complete
  · exact (accurate_complete E mixer hψ hσ complete).comp Prod.fst fun φ => by
      simp only [ex_unif_pair, Law.ex_const]
  obtain ⟨j, error, omitted⟩ : ∃ j, e j = 1 ∧ ∀ i, σ i ≠ j := by simpa [Complete] using complete
  have unused (H : ν → Bits (α ⊕ β ⊕ γ)) (s h) :
      rate E mixer ψ σ (update H j h) s = rate E mixer ψ σ H s :=
    congrArg (rate E mixer ψ id · s)
      (show update H j h ∘ σ = H ∘ σ from funext fun i => update_of_ne (omitted i) _ _)
  simpa only [unused] using accurate_resampled_error E mixer hψ hσ error

open Classical in
/-- Resampling any other column gives another instance with the same errors. -/
theorem accurate_resampled_other {j : ν} (other : e j ≠ 1) :
    Accurate (1 / 2 ^ Fintype.card γ) E.fail (fun ω : (ν → Bits (α ⊕ β ⊕ γ)) × Bits (α ⊕ β ⊕ γ) =>
      rate E mixer ψ σ (update ω.1 j ω.2) (combine e ω.1))
      (if Complete σ e then syndromeRate ψ (e ∘ σ) else (unif _).ex ψ) := by
  have same (H : ν → Bits (α ⊕ β ⊕ γ)) (h) : combine e (update H j h) = combine e H :=
    Finset.sum_congr rfl fun i _ => by by_cases eq : i = j <;> simp [eq, other]
  simpa only [same] using (accurate_selection E mixer hψ hσ e).comp
    (fun ω : (ν → Bits (α ⊕ β ⊕ γ)) × Bits (α ⊕ β ⊕ γ) => (update ω.1 j ω.2, ω.1 j))
    (ex_unif_comp (law_bijective (Involutive.bijective fun ω => by simp)))

omit hσ in
/-- **All the rates that the solver meets are accurate.** -/
theorem accurate_rates (e : Bits ν) :
    AccurateRates (Ω := (ν → Bits (α ⊕ β ⊕ γ)) × Bits (α ⊕ β ⊕ γ)) (1 / 2 ^ Fintype.card γ) E.fail
      ((unif _).ex ψ) (e · = 1) (idealRate ((unif _).ex ψ) (syndromeRate ψ) e)
      (fun σ ω => rate E mixer ψ σ ω.1 (combine e ω.1))
      fun σ ω j => rate E mixer ψ σ (update ω.1 j ω.2) (combine e ω.1) where
  rate_mem _ _ := ex_mem _ fun _ => hψ _
  resampled_mem _ _ _ := ex_mem _ fun _ => hψ _
  accurate σ := accurate_selection E mixer hψ σ.injective e
  accurate_error σ _ := accurate_resampled_error E mixer hψ σ.injective
  accurate_other σ _ := accurate_resampled_other E mixer hψ σ.injective

end ShannonKEM.KEM.Solver
