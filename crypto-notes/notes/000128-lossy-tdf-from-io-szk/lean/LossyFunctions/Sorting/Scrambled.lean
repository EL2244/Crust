import LossyFunctions.Sorting.Involutions
import LossyFunctions.Sorting.Recoding
import LossyFunctions.Sorting.Renaming

/-!
# A table between two permutations

Construction 6.6, as an observer sees it. A swap of two entries can be moved into the input permutation, and a swap of
two values into the output permutation, so both go unnoticed (Lemma 7.2). Given a spare output bit, so does any renaming
of the values (Lemma 8.1).
-/

noncomputable section
namespace LossyFunctions
open Complexity Cryptography Filter Function Regime

variable [Regime] [Attackers] {s t : Scale} {K K' X Y : Index → Type} [∀ i, Bits (K i)] [∀ i, Bits (K' i)]
  [∀ i, Bits (X i)] [∀ i, Bits (Y i)] [∀ i, Coins (K i)] [∀ i, Coins (K' i)] {n m N : Index → ℕ}

/-! ## The input permutation -/

/-- The mean of `F` over a permutation of the inputs. -/
def permuteInputs (π : ∀ i, K i → Equiv.Perm (Str (n i))) (F : ∀ i, (Str (n i) → Y i) → ℝ) (i : Index)
    (g : Str (n i) → Y i) : ℝ :=
  (unif (K i)).ex fun k => F i fun x => g (π i k x)

/-- The mean of `F` over independent permutations of the two halves. -/
def permuteHalves (π : ∀ i, K i → Equiv.Perm (Str (n i))) (F : ∀ i, (Bool × Str (n i) → Y i) → ℝ) (i : Index)
    (g : Bool × Str (n i) → Y i) : ℝ :=
  (unif (K i × K i)).ex fun k => F i fun x => g (x.1, π i (if x.1 then k.2 else k.1) x.2)

variable {π : ∀ i, K i → Equiv.Perm (Str (n i))} {σ : ∀ i, K' i → Equiv.Perm (Str (N i))}

theorem IsPermutable.observer_inputs (hπ : IsPermutable s t π) {F : ∀ i, (Str (n i) → Y i) → ℝ} (hF : Observer t F) :
    Observer t (permuteInputs π F) := fun g hg =>
  Estimable.average (φ := fun i j k => F i fun x => g i j (π i k x)) (hF _ (by small [hπ.forward]))

theorem IsPermutable.observer_halves (hπ : IsPermutable s t π) {F : ∀ i, (Bool × Str (n i) → Y i) → ℝ}
    (hF : Observer t F) : Observer t (permuteHalves π F) := fun g hg =>
  Estimable.average (φ := fun i j (k : K i × K i) => F i fun x => g i j (x.1, π i (if x.1 then k.2 else k.1) x.2))
    (hF _ (by small [hπ.forward]))

/-- **A swap of two entries goes unnoticed.** -/
theorem IsPermutable.blindToSwaps (hπ : IsPermutable s t π) (le : s ≤ t) {F : ∀ i, (Str (n i) → Y i) → ℝ}
    (hF : Observer t F) : BlindToSwaps s (permuteInputs π F) := fun g hg a b =>
  hπ.involution hg.dom.length (F := fun i h => F i fun x => g i (h x).1) (fun h hh => hF _ (by small))
    (fun i => Equiv.swap (a i) (b i)) (by small) (by simp)

theorem IsPermutable.blindToSwapsInHalves (hπ : IsPermutable s t π) (le : s ≤ t) {F : ∀ i, (Bool × Str (n i) → Y i) → ℝ}
    (hF : Observer t F) : BlindToSwapsInHalves s (permuteHalves π F) := by
  intro g hg half a b
  -- Fix the key of the other half.
  have fix (i) (g : Bool × Str (n i) → Y i) : permuteHalves π F i g =
      (unif (K i)).ex fun other => (unif (K i)).ex fun k =>
        F i fun x => if x.1 = half then g (half, π i k x.2) else g (!half, π i other x.2) := by
    rw [permuteHalves, ex_unif_pair]
    cases half
    case' false => rw [Law.ex_comm]
    all_goals
      exact Law.ex_congr _ fun _ => Law.ex_congr _ fun _ => congrArg (F i) (funext fun ⟨c, _⟩ => by cases c <;> rfl)
  simp only [fix]
  refine .ex _ fun other => ?_
  have blind := hπ.blindToSwaps le
    (F := fun i h => F i fun x => if x.1 = half then h x.2 else g i (!half, π i (other i) x.2))
    fun h hh => hF _ (by small [hπ.forward])
  refine (blind (fun i x => g i (half, x)) (by small) a b).congr (fun _ => rfl) fun i => ?_
  refine Law.ex_congr _ fun k => congrArg (F i) (funext fun x => ?_)
  simp [Equiv.swap_apply_def, apply_ite (Prod.mk half)]

/-! ## The output permutation -/

/-- The mean of `F` when the values are padded with zeros and then permuted. -/
def permuteOutputs (σ : ∀ i, K' i → Equiv.Perm (Str (N i))) (F : ∀ i, (X i → Str (N i)) → ℝ) (m : Index → ℕ) (i : Index)
    (g : X i → Str (m i)) : ℝ :=
  (unif (K' i)).ex fun k => F i fun x => (σ i k).symm (fit (N i) (g x))

theorem IsPermutable.observer_outputs (hσ : IsPermutable s t σ) {F : ∀ i, (X i → Str (N i)) → ℝ} (hF : Observer t F) :
    Observer t (permuteOutputs σ F m) := fun g hg =>
  Estimable.average (φ := fun i j k => F i fun x => (σ i k).symm (fit (N i) (g i j x))) (hF _ (by small [hσ.backward]))

/-- **A swap of two values goes unnoticed.** -/
theorem IsPermutable.swap_values (hσ : IsPermutable s t σ) (le : s ≤ t) {F : ∀ i, (X i → Str (N i)) → ℝ}
    (hF : Observer t F) (g : ∀ i, X i → Str (N i)) (hg : Small s g) (y y' : ∀ i, Str (N i)) :
    (fun i => (unif (K' i)).ex fun k => F i fun x => (σ i k).symm (g i x)) ~[s]
      fun i => (unif (K' i)).ex fun k => F i fun x => (σ i k).symm (Equiv.swap (y i) (y' i) (g i x)) :=
  hσ.involution hg.cod.length (F := fun i h => F i fun x => (h (g i x)).2) (fun h hh => hF _ (by small))
    (fun i => Equiv.swap (y i) (y' i)) (by small) (by simp)

/-- **A renaming of the values goes unnoticed.** The spare bit marks a set of names that neither table uses. -/
theorem IsPermutable.blindToNames (hσ : IsPermutable s t σ) (le : s ≤ t) (hN : Poly s N) (spare : ∀* i, m i < N i)
    {F : ∀ i, (X i → Str (N i)) → ℝ} (hF : Observer t F) : BlindToNames s (permuteOutputs σ F m) := by
  have marked {g g' : ∀ i, X i → Str (m i)} (hg : Small s g) (hg' : Small s g') (same : ∀* i, SameFibers (g i) (g' i)) :
      (fun i => permuteOutputs σ F m i (g i)) ~[s]
        fun i => (unif (K' i)).ex fun k => F i fun x => (σ i k).symm (fit (N i) (g' i x) + 1) := by
    refine near_of_fresh_names (G := fun i g => (unif (K' i)).ex fun k => F i fun x => (σ i k).symm (g x))
      (hσ.swap_values le hF) (fun i x => fit (N i) (g i x)) (fun i x => fit (N i) (g' i x) + 1)
      (by small) (by small) ?_
    filter_upwards [same, spare] with i same spare
    exact ⟨fun x x' => by simpa [(fit_injective spare.le).eq_iff] using same x x',
      fun x x' e => by simpa [fit] using congrFun e ⟨m i, spare⟩⟩
  exact fun g g' hg hg' same => (marked hg hg' same).trans (marked hg' hg' (.of_forall fun _ _ _ => Iff.rfl)).symm

/-! ## Both permutations -/

/-- **Lemmas 7.2 and 8.1.** Between the two permutations, neither swaps nor names can be seen. -/
theorem blind_scrambled (hπ : IsPermutable s t π) (hσ : IsPermutable s t σ) (le : s ≤ t) (hN : Poly s N)
    (spare : ∀* i, m i < N i) {F : ∀ i, (Str (n i) → Str (N i)) → ℝ} (hF : Observer t F) :
    Blind s (permuteInputs π (permuteOutputs σ F m)) where
  observer := Observer.mono (hπ.observer_inputs (hσ.observer_outputs hF)) le
  swaps := hπ.blindToSwaps le (hσ.observer_outputs hF)
  names g g' hg hg' same := (hσ.blindToNames le hN spare (hπ.observer_inputs hF) g g' hg hg' same).congr
    (fun _ => Law.ex_comm _ _ _) fun _ => Law.ex_comm _ _ _

/-- The same for a table in two halves, each with an input permutation of its own. -/
theorem blind_scrambled_halves (hπ : IsPermutable s t π) (hσ : IsPermutable s t σ) (le : s ≤ t) (hN : Poly s N)
    (spare : ∀* i, m i < N i) {F : ∀ i, (Bool × Str (n i) → Str (N i)) → ℝ} (hF : Observer t F) :
    Observer s (permuteHalves π (permuteOutputs σ F m)) ∧
      BlindToSwapsInHalves s (permuteHalves π (permuteOutputs σ F m)) ∧
      BlindToNames s (permuteHalves π (permuteOutputs σ F m)) :=
  ⟨Observer.mono (hπ.observer_halves (hσ.observer_outputs hF)) le, hπ.blindToSwapsInHalves le (hσ.observer_outputs hF),
    fun g g' hg hg' same => (hσ.blindToNames le hN spare (hπ.observer_halves hF) g g' hg hg' same).congr
      (fun _ => Law.ex_comm _ _ _) fun _ => Law.ex_comm _ _ _⟩

end LossyFunctions
