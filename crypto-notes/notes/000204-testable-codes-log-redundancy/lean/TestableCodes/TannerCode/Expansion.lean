import Shared.Probability.Basic
import Tanner.Twists.Expansion
import TestableCodes.TannerCode.Group

/-!
# Expansion (Section 3.2)

The steps on the right trace out lines, which are the left `U`-cosets. A nonempty set that nearly fills every line that
it meets nearly fills `G`.
-/

noncomputable section

namespace TestableCodes
open Tanner

theorem ncard_eq_pr_mul {Ω : Type} [Fintype Ω] [Nonempty Ω] (X : Set Ω) :
    X.ncard = (unif Ω).pr (· ∈ X) * Fintype.card Ω := by
  rw [pr_unif', Nat.card_eq_fintype_card (α := Ω), div_mul_cancel₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
  exact congrArg _ (Nat.card_coe_set_eq X).symm

variable {F : Type} [Field F] [Fintype F] {ν : ℕ} {θ θ' : ℝ} {O O' : Set (G F ν)}

/-- `O` is **`θ`-saturated** (Definition 3.3) if it misses at most a fraction `θ` of every line that it meets. -/
def Saturated (θ : ℝ) (O : Set (G F ν)) : Prop := ∀ g ∈ O, ∀ i, ((unif F).pr fun x => g * u i x ∉ O) ≤ θ

namespace Saturated

theorem mono (hO : Saturated θ O) (le : θ ≤ θ') : Saturated θ' O := fun g hg i => (hO g hg i).trans le

theorem inter (hO : Saturated θ O) (hO' : Saturated θ' O') : Saturated (θ + θ') (O ∩ O') := fun g hg i =>
  (Law.pr_le_add _ fun _ => not_and_or.1).trans (add_le_add (hO g hg.1 i) (hO' g hg.2 i))

theorem translate (hO : Saturated θ O) (h : G F ν) : Saturated θ {g | h * g ∈ O} := fun g hg i => by
  simpa only [Set.mem_ofPred_eq, mul_assoc] using hO (h * g) hg i

theorem toTanner (hO : Saturated θ O) : Twists.Saturated (F := F) (m := 3 * ν) θ O := fun g hg i => by
  have few := hO g hg i
  rw [Law.pr_not, sub_le_comm] at few
  rw [ncard_eq_pr_mul]
  exact mul_le_mul_of_nonneg_right few (Nat.cast_nonneg _)

private theorem induction_joinedIn {I : Set (ZMod 3)} {P : G F ν → Prop} {g g' : G F ν}
    (joined : Twists.JoinedIn (F := F) (m := 3 * ν) O I g g')
    (step : ∀ g, ∀ i ∈ I, ∀ x, g ∈ O → g * u i x ∈ O → P g → P (g * u i x)) (start : g ∈ O ∧ P g) : g' ∈ O ∧ P g' := by
  induction joined with
  | refl => exact start
  | tail _ last ih =>
    obtain ⟨mem, i, hi, x, rfl⟩ := last
    exact ⟨mem, step _ i hi x ih.1 mem ih.2⟩

variable [Alphabet F] {P : G F ν → Prop} {g g' : G F ν}

/-- **Lemma 3.4 (a).** The part of a saturated set in a left coset of `Hₖ` is connected: a property that spreads along
its lines holds on all of it. -/
theorem induction_coset (hO : Saturated (1 / 100) O) {k : ZMod 3}
    (step : ∀ g, ∀ i ≠ k, ∀ x, g ∈ O → g * u i x ∈ O → P g → P (g * u i x)) (hg : g ∈ O) (start : P g)
    {x : Fin 3 → F} (hx : g * heis k x ∈ O) : P (g * heis k x) := by
  obtain ⟨e, rfl⟩ : ∃ e : F × F × F, ![e.1, e.2.1, e.2.2] = x := ⟨(x 0, x 1, x 2), FinVec.etaExpand_eq x⟩
  have joined := hO.toTanner.joinedIn_coset (k := k) (Alphabet.two_pow_le_card F (k := 8) (by omega)) le_rfl hg hx
  exact (induction_joinedIn joined step ⟨hg, start⟩).2

variable [NeZero ν]

/-- **Corollary 3.5 (a).** A saturated set is connected. -/
theorem induction (hO : Saturated (1 / 100) O) (step : ∀ g i x, g ∈ O → g * u i x ∈ O → P g → P (g * u i x))
    (hg : g ∈ O) (start : P g) (hg' : g' ∈ O) : P g' := by
  have joined := hO.toTanner.connected (by have := NeZero.pos ν; omega)
    (Alphabet.two_pow_le_card F (k := 8) (by omega)) le_rfl hg hg'
  exact (induction_joinedIn joined (fun g i _ => step g i) ⟨hg, start⟩).2

/-- **Corollary 3.5 (a).** A nonempty `θ`-saturated set misses at most a fraction `4 θ` of `G`. -/
theorem large (hO : Saturated θ O) (nonempty : O.Nonempty) : (unif (G F ν)).pr (· ∉ O) ≤ 4 * θ := by
  have many : (1 - 4 * θ) * Fintype.card (G F ν) ≤ O.ncard :=
    hO.toTanner.large (by have := NeZero.pos ν; omega) (Alphabet.two_pow_le_card F (k := 8) (by omega)) nonempty
  rw [ncard_eq_pr_mul] at many
  rw [Law.pr_not, sub_le_comm]
  exact le_of_mul_le_mul_right many (Nat.cast_pos.2 Fintype.card_pos)

end Saturated

/-- **Corollary 3.5 (b).** Unions of left cosets of `Hₖ` and of `Hₖ'` are nearly independent. The paper's `σ` is at most
`2 ^ -21`, because `e ≥ 86`. -/
theorem mixing [Alphabet F] [NeZero ν] {k k' : ZMod 3} (ne : k ≠ k') {X X' : G F ν → Prop}
    (hX : ∀ g x, X g → X (g * heis k x)) (hX' : ∀ g x, X' g → X' (g * heis k' x)) :
    ((unif (G F ν)).pr fun g => X g ∧ X' g) ≤
      (unif (G F ν)).pr X * (unif (G F ν)).pr X' + 1 / 2 ^ 21 * √((unif (G F ν)).pr X * (unif (G F ν)).pr X') := by
  have counted : ({g | X g ∧ X' g}.ncard : ℝ) ≤ {g | X g}.ncard * {g | X' g}.ncard / Fintype.card (G F ν) +
      √(2 / √(Fintype.card F)) * √({g | X g}.ncard * {g | X' g}.ncard) :=
    Twists.mixing (F := F) (m := 3 * ν) (X := {g | X g}) (X' := {g | X' g}) (by have := NeZero.pos ν; omega)
      (Alphabet.two_pow_le_card F (k := 8) (by omega)) ne (fun g hg x => hX g x hg) fun g hg x => hX' g x hg
  have root : 2 ^ 43 ≤ √(Fintype.card F) :=
    Real.le_sqrt_of_sq_le (by rw [← pow_mul]; exact_mod_cast Alphabet.two_pow_le_card F le_rfl)
  have small : √(2 / √(Fintype.card F)) ≤ 1 / 2 ^ 21 :=
    Real.sqrt_le_iff.2 ⟨by positivity, (div_le_div_of_nonneg_left zero_le_two (by positivity) root).trans (by norm_num)⟩
  have size : (0 : ℝ) < Fintype.card (G F ν) := Nat.cast_pos.2 Fintype.card_pos
  simp only [ncard_eq_pr_mul, Set.mem_ofPred_eq] at counted
  rw [mul_mul_mul_comm, Real.sqrt_mul' _ (mul_self_nonneg _), Real.sqrt_mul_self size.le, ← mul_assoc,
    mul_div_cancel_right₀ _ size.ne', ← mul_assoc, ← add_mul] at counted
  exact (le_of_mul_le_mul_right counted size).trans (by gcongr)

end TestableCodes
