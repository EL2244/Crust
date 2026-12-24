import ThreeXors.IndependentFactors.Shifts.Windows.FirstPassRemainders
import ThreeXors.IndependentFactors.Shifts.Windows.RemaindersAtInputs
import ThreeXors.IndependentFactors.Shifts.Windows.RemaindersOfLaterPasses
import ThreeXors.IndependentFactors.Shifts.Windows.RemaindersOfNormalForm
import ThreeXors.IndependentFactors.Shifts.Windows.RemaindersOfPosts
import ThreeXors.IndependentFactors.Shifts.Windows.SymbolsOfRemainders

/-! # Remainders are cancellable

Lemma 26.64, which puts Section 26.11 together. The remainder of a batch is a sum on reduced triples, it reads only
admitted vertices, and it occurs only with next-pass unknowns. So the next pass can cancel it, once it has been
multiplied by the copy of the dropped frame at pass 0 (`remainder_cancellable`). -/

noncomputable section

namespace Pke.IndependentFactors.Shift

open Pke.Keys Noise Finset Classical MvPolynomial

/-- To prove an additive property of a sum on triples that reads only symbols of `A`, it is enough to consider
polynomials on a single triple that read only such symbols. -/
@[elab_as_elim] theorem _root_.Pke.IndependentFactors.Symbols.span_supported_induction {X N Cl : Type} [DecidableEq X]
    {S : Symbols X N Cl} {p : Triples X Cl} {A : Set N} {f : Poly X N} {P : Poly X N → Prop} (hf : f ∈ S.span p)
    (hA : f ∈ supported (Table X) A) (zero : P 0) (add : ∀ f g, P f → P g → P (f + g))
    (mem : ∀ F G t, p F G t → ∀ f ∈ S.Mon F G {t}, f ∈ supported (Table X) A → P f) : P f := by
  have mono (m : N →₀ ℕ) (hm : ∀ ν ∈ m.support, ν ∈ A) : P (monomial m (f.coeff m)) := by
    refine Symbols.span_induction hf (by simpa) (fun _ _ h h' => by simpa using add _ _ h h') fun F G t hp f hf => ?_
    by_cases e : f.coeff m = 0
    · simpa [e]
    · obtain ⟨win, ha, ht⟩ := hf m e
      exact mem F G t hp _ (Symbols.monomial_mem_Mon win ha ht) (monomial_mem_supported hm _)
  exact f.as_sum ▸ sum_induction _ P add zero fun m hm =>
    mono m fun ν hν => mem_supported.1 hA ((mem_vars_iff_mem_support ν).2 ⟨m, hm, hν⟩)

namespace Print
variable {S : Engine} {s : ℕ} {ε : ℝ} (μ : Print S s ε) (κ : μ.SKey) (u : S.Us) {A : S.Ent → S.P}

/-- Lemma 26.62: the remainders of all steps for one bin are sums on preliminary triples. -/
theorem binRemainder_preliminary (y) : μ.tgRest κ u y ∈ S.F.symbols.span (S.Preliminary u.1) :=
  add_mem (add_mem (Engine.restOpen_preliminary y)
      (by split_ifs with h; exacts [μ.inRest_preliminary κ ⟨u, h⟩ y, zero_mem _]))
    (sum_mem fun ty _ => sum_mem fun e _ => μ.rekey_preliminary κ u ty e y)

/-- **Lemma 26.63.** The remainder of a batch is a sum on reduced triples. -/
theorem remainder_reduced (hA : ∀ x, A x ∈ S.Sp x) (π) :
    μ.rest κ u (S.dataOf A u) π ∈ S.F.symbols.span (S.ReducedTriple u.1) :=
  Engine.toLeaves_reduced <| add_mem (add_mem (sum_mem fun d _ => add_mem (add_mem (Engine.restAll_preliminary hA d)
    (Engine.restData_preliminary hA d)) (Engine.restPads_preliminary d))
    (sum_mem fun y _ => μ.binRemainder_preliminary κ u y)) (Engine.cross_preliminary π)

/-- Lemma 26.63: the remainder is zero except at next-pass unknowns. -/
theorem remainder_eq_zero (A : S.Dbt u → S.P) {π} (h : ¬S.NextUnknown u.1 π) : μ.rest κ u A π = 0 := by
  have debt (d : S.Dbt u) : d.1.1.pay ≠ π := fun e => h (e ▸ Engine.nextUnknown_of_term d)
  have target (y : S.Tgs u) : y.1.2 ≠ π := fun e => h (e ▸ Engine.nextUnknown_of_bin y.2)
  simp [rest, debt, target, Engine.cross_eq_zero h]

/-- **Lemma 26.64.** The remainder of a batch, times the copy of the dropped frame at pass 0, is cancellable at the next
pass. -/
theorem remainder_cancellable (hA : ∀ x, A x ∈ S.Sp x) (π) :
    μ.rest κ u (S.dataOf A u) π * S.descent u ∈ S.cancellable (S.nextBin u π) := by
  by_cases hπ : S.NextUnknown u.1 π
  -- It is enough to treat an admitted polynomial on one reduced triple, at pass 0 or at a later pass.
  · refine Symbols.span_supported_induction (μ.remainder_reduced κ u hA π) (μ.remainder_admitted κ u hA π) (by simp)
      (fun _ _ h h' => by rw [add_mul]; exact add_mem h h') fun F G t h f hf adm => ?_
    rw [Engine.descent]
    split_ifs with zero
    exacts [Engine.cancellable_after_pass_zero zero hπ h hf adm,
      (mul_one f).symm ▸ Engine.cancellable_after_later_pass zero hπ h hf adm]
  -- At any other unknown the remainder is zero.
  · rw [μ.remainder_eq_zero κ u _ hπ, zero_mul]
    exact zero_mem _

end Print

end Pke.IndependentFactors.Shift
