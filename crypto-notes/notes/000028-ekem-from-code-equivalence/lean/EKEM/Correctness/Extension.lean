import EKEM.Correctness.Rows
import EKEM.Correctness.Isotropic
import EKEM.Scheme.Graph

/-! # Finding codewords one at a time

Given `d` codewords, a new word is a codeword with probability `37 ^ (d + 1 - R)`, but only if it is isotropic and
orthogonal to the others. Those are `d + 1` conditions. So a coset of a large non-degenerate space `W` is expected to
contain `37 ^ (dim W - R)` new codewords, whatever `d` is. -/

noncomputable section
namespace EKEM
open Module Finset

/-- Given that the random code contains `U`, it has the property `E` with probability at most `ε`. -/
def Given (U : Submodule F Word) (E : Submodule F Word → Prop) (ε : ℝ) : Prop :=
  (uniformMatrix.pr fun T => U ≤ matrixCode T ∧ E (matrixCode T)) ≤ ε * uniformMatrix.pr fun T => U ≤ matrixCode T

/-- A space in which isotropic words can be counted. -/
structure Roomy (W : Submodule F Word) : Prop where
  nondegenerate : W ⊓ W.ortho = ⊥
  le : W ≤ messageWords
  large : 16 ≤ finrank F W

/-- None of the codewords that concern us is orthogonal to `W`. -/
def Detects (W C : Submodule F Word) : Prop := ∀ c ∈ C, c ∈ messageWords → c ∈ W.ortho → c = 0

/-- A bound on the expected number of new codewords in a coset of `W`. -/
def expectedWords (W : Submodule F Word) : ℝ := 1.001 * 37 ^ finrank F W / 37 ^ R

theorem expectedWords_pos (W : Submodule F Word) : 0 < expectedWords W := by unfold expectedWords; positivity

namespace Given
variable {U W : Submodule F Word} {E E' : Submodule F Word → Prop} {ε ε' : ℝ}

theorem one : Given U E 1 := (Law.pr_mono _ fun _ h => h.1).trans (one_mul _).ge

theorem mono (h : Given U E ε) (imp : ∀ C, E' C → E C) (le : ε ≤ ε') : Given U E' ε' :=
  (Law.pr_mono _ fun _ h => ⟨h.1, imp _ h.2⟩).trans (le_trans h (mul_le_mul_of_nonneg_right le (Law.pr_nonneg _ _)))

theorem or (h : Given U E ε) (h' : Given U E' ε') : Given U (fun C => E C ∨ E' C) (ε + ε') :=
  (Law.pr_le_add _ fun _ => and_or_left.1).trans ((add_le_add h h').trans (add_mul ..).ge)

theorem union {ι : Type} [Finite ι] {E : ι → Submodule F Word → Prop} (h : ∀ i, Given U (E i) ε) :
    Given U (fun C => ∃ i, E i C) (Nat.card ι * ε) :=
  (Law.pr_mono _ fun _ => exists_and_left.2).trans ((pr_exists_le_natCard _ h).trans (mul_assoc ..).ge)

/-- One new codeword. -/
theorem extend {E : Word → Submodule F Word → Prop} {c : Word} (hU : U ≤ messageWords) (small : finrank F U ≤ 5)
    (hW : Roomy W) (hc : c ∈ messageWords) (pos : 0 ≤ ε) (h : ∀ v ∈ messageWords, v ∉ U → Given (U ⊔ F ∙ v) (E v) ε) :
    Given U (fun C => Detects W C ∧ ∃ v ∈ C, v ∉ U ∧ v - c ∈ W ∧ E v C) (expectedWords W * ε) := by
  have nonneg := uniformMatrix.pr_nonneg fun T => U ≤ matrixCode T
  have := expectedWords_pos W
  by_cases separate : U ⊓ W.ortho = ⊥
  swap
  · refine (Law.pr_eq_zero _ fun T h => separate ?_).trans_le (by positivity)
    exact (Submodule.eq_bot_iff _).2 fun c hc => h.2.1 c (h.1 hc.1) (hU hc.1) hc.2
  have each (v : {v // v - c ∈ W ∧ v ∈ U.ortho ∧ form v v = 0}) :
      (uniformMatrix.pr fun T => v.1 ∉ U ∧ U ⊔ (F ∙ v.1) ≤ matrixCode T ∧ E v (matrixCode T)) ≤
        ε * (37 ^ (finrank F U + 1) / 37 ^ R * uniformMatrix.pr fun T => U ≤ matrixCode T) := by
    by_cases old : v.1 ∈ U
    · exact (Law.pr_eq_zero _ fun T h => h.1 old).trans_le (by positivity)
    have hv : v.1 ∈ messageWords := sub_add_cancel v.1 c ▸ add_mem (hW.le v.2.1) hc
    exact (Law.pr_mono _ fun _ h => h.2).trans (le_trans (h v hv old) (mul_le_mul_of_nonneg_left
      (pr_mem_le (fun u hu => x_eq_zero_of_mem_messageWords (hU hu)) (x_eq_zero_of_mem_messageWords hv) old) pos))
  refine (Law.pr_mono_support _ fun T hT ⟨le, _, v, hv, new, coset, rest⟩ => ?codeword).trans
    ((pr_exists_le_natCard _ each).trans ((mul_le_mul_of_nonneg_right
      (Isotropic.card_le hW.nondegenerate separate (by have := hW.large; omega) c) (by positivity)).trans
      (le_of_eq ?arithmetic)))
  case codeword =>
    have dual := selfDual_matrixCode (mem_support_uniformMatrix.1 hT).1
    exact ⟨⟨v, coset, fun u hu => dual.form_eq_zero (le hu) hv, dual.form_eq_zero hv hv⟩, new,
      sup_le le ((Submodule.span_singleton_le_iff_mem _ _).2 hv), rest⟩
  case arithmetic =>
    rw [expectedWords]
    generalize (1.001 : ℝ) = x
    field_simp

/-- Several independent codewords. -/
theorem many {k : ℕ} (W : Fin k → Submodule F Word) (c : Fin k → Word) (hU : U ≤ messageWords)
    (small : finrank F U + k ≤ 6) (hW : ∀ j, Roomy (W j)) (hc : ∀ j, c j ∈ messageWords) :
    Given U (fun C => ∃ v : Fin k → Word, (∀ j, Detects (W j) C ∧ v j ∈ C ∧ v j - c j ∈ W j) ∧
      finrank F U + k ≤ finrank F ↥(U ⊔ .span F (Set.range v))) (∏ j, expectedWords (W j)) := by
  induction k generalizing U with
  | zero => exact one.mono (fun _ => id) (by simp)
  | succ k ih =>
    refine (extend hU (by omega) (hW 0) (hc 0) (prod_nonneg fun j _ => (expectedWords_pos _).le) fun v hv new =>
      ih (fun j => W j.succ) (fun j => c j.succ) (sup_le hU ((Submodule.span_singleton_le_iff_mem _ _).2 hv))
        (by rw [Submodule.finrank_sup_span_singleton new]; omega) (fun _ => hW _) fun _ => hc _).mono
      (fun C ⟨v, hv, dim⟩ => ?_) (Fin.prod_univ_succ fun j => expectedWords (W j)).ge
    rw [Fin.range_fin_succ, Submodule.span_insert, ← sup_assoc] at dim
    have new : v 0 ∉ U := fun old => by
      rw [sup_of_le_left ((Submodule.span_singleton_le_iff_mem _ _).2 old)] at dim
      have := Submodule.finrank_add_le_finrank_add_finrank U (.span F (Set.range (Fin.tail v)))
      have : finrank F (Submodule.span F (Set.range (Fin.tail v))) ≤ k :=
        (finrank_range_le_card _).trans (Fintype.card_fin k).le
      omega
    exact ⟨(hv 0).1, v 0, (hv 0).2.1, new, (hv 0).2.2, Fin.tail v, fun j => hv _,
      by rw [Submodule.finrank_sup_span_singleton new]; omega⟩

/-- A codeword that need not be new, in a space of dimension `R`. -/
theorem any {E : Word → Submodule F Word → Prop} (f : ℕ → ℝ) (hU : U ≤ messageWords) (small : finrank F U ≤ 5)
    (hW : Roomy W) (dim : finrank F W = R) (pos : ∀ d, 0 ≤ f d)
    (h : ∀ v, U ⊔ (F ∙ v) ≤ messageWords → finrank F ↥(U ⊔ F ∙ v) ≤ finrank F U + 1 →
      Given (U ⊔ F ∙ v) (E v) (f (finrank F ↥(U ⊔ F ∙ v)))) :
    Given U (fun C => Detects W C ∧ ∃ v ∈ C ⊓ W, E v C)
      (37 ^ finrank F U * f (finrank F U) + 1.001 * f (finrank F U + 1)) := by
  have old (v : U) : Given U (E v) (f (finrank F U)) := by
    have := h v
    rw [sup_of_le_left ((Submodule.span_singleton_le_iff_mem _ _).2 v.2)] at this
    exact this hU (by omega)
  have new := extend (E := E) hU small hW (zero_mem _) (pos (finrank F U + 1)) fun v hv new => by
    have := h v (sup_le hU ((Submodule.span_singleton_le_iff_mem _ _).2 hv))
    rw [Submodule.finrank_sup_span_singleton new] at this
    exact this le_rfl
  refine ((union old).or new).mono (fun C ⟨detects, v, hv, rest⟩ => ?_) ?_
  · exact (em (v ∈ U)).imp (fun mem => ⟨⟨v, mem⟩, rest⟩) fun out =>
      ⟨detects, v, hv.1, out, (sub_zero v).symm ▸ hv.2, rest⟩
  · rw [Isotropic.card_eq, expectedWords, dim, mul_div_cancel_right₀ _ (by positivity)]

end Given
end EKEM
