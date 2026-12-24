import SixRounds.Six.Hidden
import Shared.Cryptography.Ideal.RandomOracle

/-!
# Hidden expressions are uniform

Let `G` be a set of round functions for all of which a computation looks the same: it reads `F` at distinct points, one for each
call in `C`, and it reveals the same words. Fix one `F₀` in `G`. Every other `F` in `G` is described by a *tape*, which holds
at each point that `F₀` reads the value that `F` has at the corresponding point. Every expression is then an affine function of
the tape, and no tape is more likely than it would be under the uniform law. The rest is linear algebra.
-/

noncomputable section
namespace SixRounds.Six.Coincidences
open Cryptography Complexity

variable {K W : Type} [AddCommGroup W]

/-- Some perturbation changes `e` and nothing that has been revealed. -/
def IsHidden (F : Point K W → W) (R : List (Expr K W)) (e : Expr K W) : Prop := ∃ δ, Keeps F R δ ∧ e.change F δ = 1

/-- Each expression was hidden when it was revealed. -/
def AllHidden (F : Point K W → W) : List (Expr K W) → Prop
  | [] => True
  | e :: R => IsHidden F R e ∧ AllHidden F R

/-- The expression is a sum of words and of calls that are known to repeat calls in `C`. -/
def Over (G : (Point K W → W) → Prop) (C : Finset (Point K (Expr K W))) (R : List (Expr K W)) : Expr K W → Prop
  | .word _ => True
  | .add a b => Over G C R a ∧ Over G C R b
  | .call i k a => ∃ c ∈ C, ∀ F, G F → site F c = (i, k, a.val F) ∧ ¬IsHidden F R (a.add c.input)

/-- Throughout `G`, the calls `C` read distinct points, and the expressions `R` are revealed with the same values. -/
structure Layout (G : (Point K W → W) → Prop) (C : Finset (Point K (Expr K W))) (R : List (Expr K W)) : Prop where
  distinct : ∀ F, G F → Set.InjOn (site F) C
  inputs : ∀ c ∈ C, Over G C R c.input
  revealed : ∀ e ∈ R, Over G C R e ∧ ∃ w, ∀ F, G F → e.val F = w
  hidden : ∀ F, G F → AllHidden F R

variable {G G' : (Point K W → W) → Prop} {C C' : Finset (Point K (Expr K W))} {R R' : List (Expr K W)} {e : Expr K W}
  {F F₀ : Point K W → W}

theorem not_isHidden : ¬IsHidden F R e ↔ ∀ δ, Keeps F R δ → e.change F δ = 0 := by
  simp only [IsHidden, not_exists, not_and, F2.ne_one_iff]

theorem IsHidden.mono (h : IsHidden F R' e) (hR : R ⊆ R') : IsHidden F R e :=
  h.imp fun _ h => ⟨fun r hr => h.1 r (hR hr), h.2⟩

theorem Over.mono (h : Over G C R e) (hG : ∀ F, G' F → G F) (hC : C ⊆ C') (hR : R ⊆ R' := by simp) : Over G' C' R' e := by
  induction e with
  | word => trivial
  | add a b ha hb => exact ⟨ha h.1, hb h.2⟩
  | call i k a _ =>
    obtain ⟨c, hc, h⟩ := h
    exact ⟨c, hC hc, fun F hF => (h F (hG F hF)).imp_right (mt (·.mono hR))⟩

theorem Layout.mono (h : Layout G C R) (hG : ∀ F, G' F → G F) : Layout G' C R where
  distinct F hF := h.distinct F (hG F hF)
  inputs c hc := (h.inputs c hc).mono hG subset_rfl
  revealed e he := (h.revealed e he).imp (·.mono hG subset_rfl) (·.imp fun _ h F hF => h F (hG F hF))
  hidden F hF := h.hidden F (hG F hF)

/-- Revealing one more hidden expression. -/
theorem Layout.reveal (h : Layout G C R) (he : Over G C R e) (w : W) (hG : ∀ F, G' F → G F ∧ IsHidden F R e ∧ e.val F = w) :
    Layout G' C (e :: R) :=
  have sub F hF := (hG F hF).1
  have h := h.mono sub
  { distinct := h.distinct
    inputs := fun c hc => (h.inputs c hc).mono (fun _ => id) subset_rfl
    revealed := List.forall_mem_cons.2 ⟨⟨he.mono sub subset_rfl, w, fun F hF => (hG F hF).2.2⟩,
      fun r hr => (h.revealed r hr).imp_left (·.mono (fun _ => id) subset_rfl)⟩
    hidden := fun F hF => ⟨(hG F hF).2.1, h.hidden F hF⟩ }

/-! ## Tapes -/

/-- The value of an expression when the outputs of its calls are taken from a tape. -/
def onTape (F₀ y : Point K W → W) : Expr K W → W
  | .word w => w
  | .add a b => onTape F₀ y a + onTape F₀ y b
  | .call i k a => y (i, k, a.val F₀)

theorem Over.onTape_eq (h : Over G C R e) (h₀ : G F₀) (hF : G F) {y : Point K W → W}
    (hy : ∀ c ∈ C, y (site F₀ c) = F (site F c)) : onTape F₀ y e = e.val F := by
  induction e with
  | word => rfl
  | add a b ha hb => exact congrArg₂ _ (ha h.1) (hb h.2)
  | call i k a _ =>
    obtain ⟨c, hc, h⟩ := h
    rw [onTape, Expr.val, ← (h F₀ h₀).1, ← (h F hF).1, hy c hc]

theorem Over.change_eq (h : Over G C R e) (h₀ : G F₀) (hF : G F) {δ₀ δ : Point K W → F2}
    (hδ : ∀ c ∈ C, δ₀ (site F₀ c) = δ (site F c)) : e.change F₀ δ₀ = e.change F δ := by
  induction e with
  | word => rfl
  | add a b ha hb => exact congrArg₂ _ (ha h.1) (hb h.2)
  | call i k a _ =>
    obtain ⟨c, hc, h⟩ := h
    rw [Expr.change, Expr.change, ← (h F₀ h₀).1, ← (h F hF).1, hδ c hc]

/-- The calls read distinct points, so a tape can hold anything at them. -/
theorem Layout.exists_tape (h : Layout G C R) (h₀ : G F₀) {V : Type} [Zero V] (f : Point K (Expr K W) → V) :
    ∃ y : Point K W → V, ∀ c ∈ C, y (site F₀ c) = f c :=
  ⟨_, fun c hc => (h.distinct F₀ h₀).injective.extend_apply (f ·) 0 ⟨c, hc⟩⟩

/-- What is hidden is the same throughout `G`. -/
theorem Layout.isHidden (h : Layout G C R) (he : Over G C R e) (h₀ : G F₀) (hF : G F) : IsHidden F R e → IsHidden F₀ R e := by
  rintro ⟨δ, keeps, moves⟩
  obtain ⟨δ₀, hδ⟩ := h.exists_tape h₀ fun c => δ (site F c)
  exact ⟨δ₀, fun r hr => ((h.revealed r hr).1.change_eq h₀ hF hδ).trans (keeps r hr), (he.change_eq h₀ hF hδ).trans moves⟩

variable [Module F2 W]

/-- An expression that is not hidden has the same value throughout `G`. -/
theorem Layout.val_eq (h : Layout G C R) (he : Over G C R e) (h₀ : G F₀) (hF : G F) (known : ¬IsHidden F₀ R e) :
    e.val F = e.val F₀ := by
  by_contra ne
  obtain ⟨y, hy⟩ := h.exists_tape h₀ fun c => F (site F c)
  obtain ⟨χ, hχ⟩ := Module.Projective.exists_dual_eq_one F2 (x := e.val F + e.val F₀) (mt xor_eq_zero.1 ne)
  have change (r : Expr K W) : r.change F₀ (fun p => χ (y p + F₀ p)) = χ (onTape F₀ y r + r.val F₀) := by
    induction r with
    | word w => rw [onTape, Expr.val, ZModModule.add_self, map_zero, Expr.change]
    | add a b ha hb => rw [Expr.change, ha, hb, ← map_add, add_add_add_comm]; rfl
    | call => rfl
  refine known ⟨fun p => χ (y p + F₀ p), fun r hr => ?_, by rw [change, he.onTape_eq h₀ hF hy, hχ]⟩
  obtain ⟨built, w, hw⟩ := h.revealed r hr
  rw [change, built.onTape_eq h₀ hF hy, hw F hF, hw F₀ h₀, ZModModule.add_self, map_zero]

/-- Adding a word to the tape where a perturbation marks it moves just the expressions that the perturbation changes. -/
theorem onTape_shift (y : Point K W → W) (δ : Point K W → F2) (a : W) (e : Expr K W) :
    onTape F₀ (y + fun p => δ p • a) e = onTape F₀ y e + e.change F₀ δ • a := by
  induction e with
  | word w => simp [onTape]
  | add a b ha hb => rw [onTape, ha, hb, Expr.change, add_smul, add_add_add_comm]; rfl
  | call => rfl

variable [Finite K] [Finite W]

/-- On a uniform tape, each hidden expression takes a given value with probability `1 / N`. -/
theorem pr_onTape (h : AllHidden F₀ R) :
    ((unif (Point K W → W)).pr fun y => ∀ r ∈ R, onTape F₀ y r = r.val F₀) = (1 / Nat.card W) ^ R.length := by
  classical
  induction R with
  | nil => simp
  | cons e R ih =>
    obtain ⟨⟨δ, keeps, moves⟩, h⟩ := h
    have shift (a : W) : ((unif (Point K W → W)).pr fun y => ∀ r ∈ e :: R, onTape F₀ y r = r.val F₀) =
        (unif (Point K W → W)).ex fun y => (if ∀ r ∈ R, onTape F₀ y r = r.val F₀ then 1 else 0) *
          if a = e.val F₀ - onTape F₀ y e then 1 else 0 := by
      rw [← pr_unif_comp (law_add_right fun p => δ p • a), Law.pr_eq]
      refine Law.ex_congr _ fun y => ?_
      have same : (∀ r ∈ R, onTape F₀ (y + fun p => δ p • a) r = r.val F₀) ↔ ∀ r ∈ R, onTape F₀ y r = r.val F₀ :=
        forall₂_congr fun r hr => by rw [onTape_shift, keeps r hr, zero_smul, add_zero]
      simp only [List.forall_mem_cons, same]
      simp only [onTape_shift, moves, one_smul, eq_sub_iff_add_eq', ite_and, mul_ite, mul_one, mul_zero]
    rw [← (unif W).ex_const (Law.pr _ _), Law.ex_congr _ shift, Law.ex_comm]
    simp only [Law.ex_const_mul, ← Law.pr_eq, ← Law.mass_def, mass_unif']
    rw [Law.ex_mul_const, ← Law.pr_eq, ih h, List.length_cons, pow_succ]

omit [Module F2 W] in
/-- A random function has given values at `m` distinct points with probability `N⁻ᵐ`. -/
theorem pr_values {ι : Type} (s : Finset ι) {x : ι → Point K W} (hx : Set.InjOn x s) (y : ι → W) :
    ((unif (Point K W → W)).pr fun F => ∀ i ∈ s, F (x i) = y i) = 1 / Nat.card W ^ s.card := by
  have := Fintype.ofFinite W
  rw [Nat.card_eq_fintype_card]
  exact pr_randomOracle_forall_eq s hx y

/-- **Each revealed word costs a factor `1 / N`.** Compare Lemma 16.4(b). -/
theorem Layout.pr_le (h : Layout G C R) : (randomOracle (Point K W) W).pr G ≤ (1 / Nat.card W) ^ R.length := by
  classical
  by_cases ex : ∃ F₀, G F₀
  swap
  · rw [Law.pr_eq_zero _ (not_exists.1 ex)]; positivity
  obtain ⟨F₀, h₀⟩ := ex
  have N : (0 : ℝ) < Nat.card W := by exact_mod_cast Nat.card_pos
  let μ := unif (Point K W → W)
  -- We count in two ways the pairs of an `F` in `G` and a tape that describes it.
  let Describes (F y : Point K W → W) := G F ∧ ∀ c ∈ C, y (site F₀ c) = F (site F c)
  have tapes (F) : μ.pr (Describes F) = (if G F then 1 else 0) * (1 / Nat.card W ^ C.card) := by
    by_cases hF : G F
    · simpa only [Describes, hF, true_and, ite_true, one_mul] using pr_values C (h.distinct F₀ h₀) fun c => F (site F c)
    · simp [Describes, hF]
  have functions (y) : μ.pr (Describes · y) ≤
      (if ∀ r ∈ R, onTape F₀ y r = r.val F₀ then 1 else 0) * (1 / Nat.card W ^ C.card) := by
    by_cases ex : ∃ F, Describes F y
    swap
    · rw [Law.pr_eq_zero _ (not_exists.1 ex)]; split_ifs <;> positivity
    obtain ⟨F₁, h₁, y₁⟩ := ex
    rw [ite_eq_left, one_mul, ← pr_values C (h.distinct F₁ h₁) fun c => y (site F₀ c)]
    · refine Law.pr_mono _ fun F ⟨hF, hy⟩ c hc => ?_
      rw [hy c hc, site, site, ← (h.inputs c hc).onTape_eq h₀ hF hy, ← (h.inputs c hc).onTape_eq h₀ h₁ y₁]
    · intro r hr
      obtain ⟨built, w, hw⟩ := h.revealed r hr
      rw [built.onTape_eq h₀ h₁ y₁, hw F₁ h₁, hw F₀ h₀]
  refine le_of_mul_le_mul_right (a := 1 / (Nat.card W : ℝ) ^ C.card) ?_ (by positivity)
  calc μ.pr G * _ = μ.ex fun F => μ.pr (Describes F) := by rw [Law.ex_congr _ tapes, Law.ex_mul_const, Law.pr_eq]
    _ = μ.ex fun y => μ.pr (Describes · y) := Law.ex_comm ..
    _ ≤ _ := Law.ex_mono _ functions
    _ = _ := by rw [Law.ex_mul_const, ← Law.pr_eq, pr_onTape (h.hidden F₀ h₀)]

end SixRounds.Six.Coincidences
