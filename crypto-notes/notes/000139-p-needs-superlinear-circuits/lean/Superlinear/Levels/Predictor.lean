import Superlinear.Levels.Switches
import Superlinear.Levels.Copies

/-! # Putting a predictor to work (Lemma 18.4)

The predictor whose existence Theorem 16.2 denies is a signed sum that sees sort keys, and it is good on average over
the switches of a butterfly. A layer needs a predictor that sees labels, is good on average over all labels, and has
much longer words. So we find the keys from the labels (`Keys.lean`) and give them to many copies of the predictor, one
for each piece of a word (`Copies.lean`). The keys are found only once, and that is all for which the oracle is needed.

The paper first makes the cells slightly smaller. That step is not needed here, because the cells of each level have
exactly the address length of its predictor. -/

noncomputable section
namespace Superlinear.Recursion
open Complexity Finset
set_option synthInstance.maxSize 4096
open Cells
variable {O : Oracle} {T ω : Type} {N r u c : ℕ}

/-! ## The keys of all lists -/

/-- The graph of the paper's partial function Keys: a butterfly can route the labels `α` in every list, and its layers
turn `keys` into `sorted`. -/
def SortedKeys (keys : SortKeys T r u) (α : Position T r u → Address r u) (sorted : SortKeys T r u) : Prop :=
  ∀ (τ : T) (s : Fin r), Switched s (fun a => α (τ, a)) (fun a => keys s (τ, a)) fun a => sorted s (τ, a)

section
variable {keys sorted sorted' : SortKeys T r u} {α : Position T r u → Address r u}

theorem SortedKeys.unique (h : SortedKeys keys α sorted) (h' : SortedKeys keys α sorted') : sorted = sorted' := by
  refine funext fun s => funext fun ⟨τ, p⟩ => ?_
  obtain ⟨i, rfl⟩ := (h τ s).1.2 p
  exact ((h τ s).2 i).trans ((h' τ s).2 i).symm

/-- Labels that can be routed are valid, since no items collide after the last layer. -/
theorem SortedKeys.valid [Fintype T] (h : SortedKeys keys α sorted) :
    Function.Bijective ((arrays T (Address r u)).goal α) := by
  refine Function.Surjective.bijective_of_finite fun ⟨τ, p⟩ => ?_
  obtain _ | r := r
  · exact ⟨(τ, p), Prod.ext rfl (Subsingleton.elim _ _)⟩
  obtain ⟨i, rfl⟩ := (h τ (Fin.last r)).1.2 p
  exact ⟨(τ, i), Prod.ext rfl (funext fun t => (ite_eq_left t.2).symm)⟩

/-- For the labels of a setting, the keys are those by which the setting is described to a predictor. -/
theorem sortedKeys_labelsOf (σ : Switches T r u) :
    SortedKeys keys (labelsOf σ) sorted ↔ sorted = fun s p => keys s ((σ s).1.symm p) := by
  have expected : SortedKeys keys (labelsOf σ) fun s p => keys s ((σ s).1.symm p) :=
    fun τ s => switched_labelsOf σ (keys s) s τ
  exact ⟨fun h => h.unique expected, fun h => h ▸ expected⟩

end

variable [Fintype T] [DecidableEq T]

/-- The program of Lemma 18.5 is run on each list, with the fixed keys as constants. -/
theorem FindsKeys.runs_sortedKeys [Nonempty T] (finder : FindsKeys O N r u (Word (2 * u)) 0 r c)
    (keys : SortKeys T r u) : Runs O N (fun α sorted => 𝟙[SortedKeys keys α sorted]) (Fintype.card T * c) := by
  obtain ⟨F, runs, value⟩ := finder
  have input :
    HasCirc (fun (α : Position T r u → Address r u) τ => (fun a => α (τ, a), fun s a => keys s (τ, a))) 0 := by gates
  have output : HasCirc (fun (sorted : SortKeys T r u) τ s a => sorted s (τ, a)) 0 := by gates
  have program := (runs.each T (dvd_mul_right N _)).substitute input output
    fun _ _ same => funext₂ fun s p => congrFun (congrFun (congrFun same p.1) s) p.2
  refine program.finish (fun α sorted => ?_) le_rfl
  simp only [tensor, fun β keys sorted => value β β keys sorted (.start β), prod_ind, Nat.zero_add, SortedKeys]

/-! ## A predictor that sees labels -/

variable [Strings ω] [Fintype ω]

/-- Find the keys and ask `e`. The sum has at most one term, and the answer is 0 if the labels cannot be routed. -/
def onLabels (keys : SortKeys T r u) (e : SortKeys T r u → (Position T r u → ω) → (Position T r u → ω) → ℝ)
    (α : Position T r u → Address r u) (Y Z : Position T r u → ω) : ℝ :=
  ∑ sorted, 𝟙[SortedKeys keys α sorted] * e sorted Y Z

/-- Passing from switches to labels costs a factor `4 ^ r` in the mean correlation, for each position. -/
theorem isPredictor_onLabels {keys : SortKeys T r u} {μ : ℕ}
    {e : SortKeys T r u → (Position T r u → ω) → (Position T r u → ω) → ℝ} (bounded : ∀ sorted Y Z, |e sorted Y Z| ≤ 1)
    (mean : 1 / 2 ^ μ ≤
      (unif (Switches T r u)).ex fun σ => |correlation (e fun s p => keys s ((σ s).1.symm p)) σ.perm.symm|) :
    IsPredictor (arrays T (Address r u)) (onLabels keys e) (μ + 2 * r * Fintype.card (Position T r u)) where
  bounded α Y Z :=
    calc |onLabels keys e α Y Z| ≤ ∑ sorted, |𝟙[SortedKeys keys α sorted] * e sorted Y Z| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ sorted, |𝟙[SortedKeys keys α sorted]| :=
        sum_le_sum fun sorted _ => (abs_mul _ _).trans_le (mul_le_of_le_one_right (abs_nonneg _) (bounded sorted Y Z))
      _ ≤ 1 := NormLE.of_unique (fun _ _ _ => SortedKeys.unique) α univ
  invalid α Y Z invalid := sum_eq_zero fun _ _ => mul_eq_zero_of_left (ind_neg (mt SortedKeys.valid invalid)) _
  mean := by
    refine le_ex_labels (fun _ => abs_nonneg _) (mean.trans_eq (Law.ex_congr _ fun σ => ?_))
    have sameGuess : onLabels keys e (labelsOf σ) = e fun s p => keys s ((σ s).1.symm p) := by
      funext Y Z
      simp only [onLabels, sortedKeys_labelsOf, sum_ind_eq]
    have sameOrigin : origin σ.perm = σ.perm.symm :=
      Equiv.ext fun p => σ.perm.eq_symm_apply.2 (apply_origin σ.perm.bijective p)
    rw [sameGuess, goal_labelsOf, sameOrigin]

/-- The mean correlation of Definition 16.1, in the terms of this folder. -/
theorem butterflyCorrelation_eq {w : ℕ} (keys : SortKeys T r u) (e : PredictorInput T r u w → ℝ) :
    butterflyCorrelation keys e = (unif (Switches T r u)).ex fun σ =>
      |correlation (fun Y Z => e (fun s p => keys s ((σ s).1.symm p), Y, Z)) σ.perm.symm| := by
  refine Law.ex_congr _ fun σ => congrArg abs ?_
  simp only [correlation, score, character_pi (ι := Position T r u), character_word, ← bitSign_sum, ex_unif_pair]
  refine Law.ex_congr _ fun Y => Law.ex_congr _ fun Z => ?_
  rw [Fintype.sum_equiv σ.perm (fun p => Y p ⬝ᵥ Z (σ.perm p)) (fun p => Y (σ.perm.symm p) ⬝ᵥ Z p) (by simp)]

/-- **Lemma 18.4.** Let the bounded signed sum `e` have a correlation of 1/4 for each word of `w` bits, and let a
program of cost `c` find the keys of one list. Then a program predicts from the labels, for words that are `2 ^ y` times
as long. -/
theorem predicts_of_keys [Nonempty T] {w size : ℕ} (finder : FindsKeys O N r u (Word (2 * u)) 0 r c)
    (keys : SortKeys T r u) {e : PredictorInput T r u w → ℝ} (cheap : IsSignedSum e size) (bounded : ∀ x, |e x| ≤ 1)
    (correlated : 1 / 4 ^ Fintype.card (Position T r u) ≤ butterflyCorrelation keys e) (y : ℕ) :
    Predicts O N (arrays T (Address r u)) (Fin (2 ^ y) → Word w) (Fintype.card T * c + 2 ^ y * (size + 2) + 2)
      (2 * Fintype.card (Position T r u) * 2 ^ y + 2 * r * Fintype.card (Position T r u)) := by
  -- Multiply `2 ^ y` copies of `e` that see the same keys.
  let copies (sorted : SortKeys T r u) := longerWords (Fin (2 ^ y)) fun Y Z => e (sorted, Y, Z)
  have small (sorted Y Z) : |copies sorted Y Z| ≤ 1 := abs_prod_le_one fun _ => bounded _
  -- This raises each correlation to the power `2 ^ y`. By convexity their mean does no worse.
  have mean : 1 / 2 ^ (2 * Fintype.card (Position T r u) * 2 ^ y) ≤
      (unif (Switches T r u)).ex fun σ => |correlation (copies fun s p => keys s ((σ s).1.symm p)) σ.perm.symm| := by
    simp only [copies, correlation_longerWords, Fintype.card_fin, abs_pow]
    refine le_ex_pow ?_ y
    rwa [← butterflyCorrelation_eq, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
  refine ⟨onLabels keys copies, ?_, isPredictor_onLabels small mean⟩
  -- The program finds the keys and then evaluates the copies. Here `z` is `((α, Y, Z), sorted)`.
  have evaluate : IsSignedSum (fun z : ((Position T r u → Address r u) × (Position T r u → Fin (2 ^ y) → Word w) ×
      (Position T r u → Fin (2 ^ y) → Word w)) × SortKeys T r u => copies z.2 z.1.2.1 z.1.2.2) _ :=
    IsSignedSum.prod univ fun _ _ => cheap.comp (t := 0) (by gates)
  have program := ((finder.runs_sortedKeys keys).pre (s := 0) Prod.fst).bind
    (Runs.of_bounded (M := 0) evaluate fun _ => by simpa using small _ _ _)
  exact program.le (by lengths; omega)

end Superlinear.Recursion
