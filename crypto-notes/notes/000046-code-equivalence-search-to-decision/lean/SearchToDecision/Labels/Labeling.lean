import SearchToDecision.Labels.Subtraction
import SearchToDecision.Short.Subcodes

/-!
# Labels of columns (Section 3.1)

A *labeling* attaches a number to each nonzero multiple of each column, in such a way that the secret map carries the labels along
with the columns. An invariant gives a labeling: put the column in a marked position, and evaluate. If the labels of two columns
differ with constant probability, then repeating the labeling inside a constant number of subcodes tells nearly all pairs apart.
-/

noncomputable section
namespace SearchToDecision
open Complexity Matrix
open Fintype (card)

variable {F E ρ ι τ : Type} [Field F]

/-- The monomial map that puts `c` times the column `i` in the position `b`. -/
def MonomialMap.place [DecidableEq ι] (b i : ι) (c : Fˣ) : MonomialMap F ι := ⟨Equiv.swap b i, fun j => if j = b then c else 1⟩

/-- Some multiples of the columns `i` and `i'` have nearly the same label in all the labelings `ℓ t`. -/
def CloseLabels (ℓ : τ → ι → Fˣ → Matrix ρ ι F → ℝ) (θ : ℝ) (Y : Matrix ρ ι F) (i i' : ι) : Prop :=
  ∃ c c', ∀ t, (ℓ t i c Y - ℓ t i' c' Y) ^ 2 < θ

variable [Fintype F] [Fintype ρ] [Fintype ι] [Fintype E] [DecidableEq E]

/-- The labels of any two unmarked columns differ noticeably on a fraction `p` of the codes. -/
def Separates (ℓ : ι → Fˣ → Matrix ρ ι F → ℝ) (B : Finset ι) (θ p : ℝ) : Prop :=
  ∀ i ∉ B, ∀ i' ∉ B, i ≠ i' → ∀ c c', p ≤ ℙ[Y, θ ≤ (ℓ i c Y - ℓ i' c' Y) ^ 2]

variable {ℓ : ι → Fˣ → Matrix ρ ι F → ℝ} {B : Finset ι} {s θ p : ℝ}

theorem Separates.mono {θ' : ℝ} (separates : Separates ℓ B θ p) (le : θ' ≤ θ) : Separates ℓ B θ' p :=
  fun i hi i' hi' ne c c' => (separates i hi i' hi' ne c c').trans (Law.pr_mono _ fun _ => le.trans)

/-- Few pairs of columns are equal or include a marked column. -/
theorem pr_special_pair_le [Nonempty ι] (B : Finset ι) :
    ℙ[x : ι × ι, x.1 ∈ B ∨ x.2 ∈ B ∨ x.2 = x.1] ≤ (2 * B.card + 1) / card ι := by
  grw [Law.pr_or_le, Law.pr_or_le, pr_unif_fst (· ∈ B), pr_unif_snd (· ∈ B), pr_unif_mem, pr_unif_prod]
  simp only [pr_unif_eq, Law.ex_const]
  exact le_of_eq (by ring)

variable [DecidableEq ρ]

/-- The labeling `ℓ`, applied to the subcode for `Δ` of a longer code. -/
def labelOnSubcode (ℓ : ι → Fˣ → Matrix ρ ι F → ℝ) (Δ : Matrix E E F) : (E ⊕ E) ⊕ ι → Fˣ → Matrix (E ⊕ ρ) ((E ⊕ E) ⊕ ι) F → ℝ
  | .inl _, _ => fun _ => 0
  | .inr i, c => onSubcode Δ (ℓ i c)

/-! ## Subcodes lengthen the labels -/

variable (F ρ) in
/-- A bound on the chance that the subcodes for `e` pairs of columns all miss a set of measure `p`. -/
def missProbability (e : ℕ) (p : ℝ) : ℝ :=
  (card F : ℝ) ^ e / (card F : ℝ) ^ card ρ + (1 / (card F : ℝ) ^ e + 1 / (card F : ℝ) ^ e) / (4 * p ^ 2)

/-- Two functions that differ on a fraction `p` of the codes differ on some subcode of nearly every longer code. -/
theorem pr_close_on_subcodes_le {y z : Matrix ρ ι F → ℝ} (hy : RowInvariant y) (hz : RowInvariant z) (pos : 0 < p)
    (differ : p ≤ ℙ[Y, θ ≤ (y Y - z Y) ^ 2]) :
    ℙ[W, ∀ Δ : Matrix E E F, (onSubcode Δ y W - onSubcode Δ z W) ^ 2 < θ] ≤ missProbability F ρ (card E) p := by
  let φ (Y : Matrix ρ ι F) : ℝ := if θ ≤ (y Y - z Y) ^ 2 then 1 else 0
  have invariant : RowInvariant φ := fun S Y unit => by simp only [φ, hy S Y unit, hz S Y unit]
  have bounded (Y) : 0 ≤ φ Y ∧ φ Y ≤ 1 := by simp only [φ]; split_ifs <;> norm_num
  have missed (P : Matrix (E ⊕ ρ) E F) (Z) : (shortened y P Z - shortened z P Z) ^ 2 < θ → shortened φ P Z = 0 := by
    unfold shortened reduced
    split_ifs
    exacts [fun close => ite_eq_right close.not_ge, fun _ => rfl]
  refine le_trans ?_ (subcodeMean_concentrates E E invariant bounded pos)
  rw [Law.pr, mean_fromCols, mean_fromCols, Law.ex_comm]
  refine Law.ex_mono _ fun b => Law.ex_mono _ fun a => Law.pr_mono _ fun Z close => ?_
  have zero : subcodeMean φ b a Z = 0 := (Law.ex_congr _ fun Δ => missed _ _ (close Δ)).trans (Law.ex_const _ _)
  rw [zero, zero_sub, abs_neg]
  exact (differ.trans_eq (Law.pr_eq _ _)).trans (le_abs_self _)

/-- With the labels from all the subcodes, few pairs of columns are close. -/
theorem Separates.pr_close_le [Nonempty ι] (separates : Separates ℓ B θ p) (rows : ∀ i c, RowInvariant (ℓ i c)) (pos : 0 < p) :
    𝔼 x : ((E ⊕ E) ⊕ ι) × ((E ⊕ E) ⊕ ι), ℙ[W, CloseLabels (labelOnSubcode ℓ) θ W x.1 x.2] ≤
      Nat.card Fˣ ^ 2 * missProbability F ρ (card E) p + (2 * (withExtra (E ⊕ E) B).card + 1) / card ((E ⊕ E) ⊕ ι) := by
  grw [← pr_special_pair_le]
  refine Law.ex_le_add_pr _ (by unfold missProbability; positivity) (fun _ => Law.pr_le_one _ _) ?_
  rintro ⟨e | i, e' | i'⟩ ordinary
  iterate 3 simp [withExtra] at ordinary
  obtain ⟨hi, hi', ne⟩ : i ∉ B ∧ i' ∉ B ∧ i' ≠ i := by simpa [withExtra] using ordinary
  have differ := separates i hi i' hi' ne.symm
  have := Fintype.ofFinite Fˣ
  rw [Nat.card_eq_fintype_card, sq, mul_assoc]
  exact Law.pr_exists_le_card_mul_const _ fun c => Law.pr_exists_le_card_mul_const _ fun c' =>
    pr_close_on_subcodes_le (rows i c) (rows i' c') pos (differ c c')

/-! ## Labelings that a circuit can estimate -/

variable [DecidableEq ι] [Bits F] {M : Machine F}

/-- Labels that a circuit of cost `s` estimates, that depend only on the code, and that the monomial maps fixing `B` carry
along. -/
structure Machine.Labeling (M : Machine F) (ℓ : ι → Fˣ → Matrix ρ ι F → ℝ) (B : Finset ι) (s : ℝ) : Prop where
  estimates : ∀ i c, M.Estimates (ℓ i c) s
  rows : ∀ i c, RowInvariant (ℓ i c)
  transported : ∀ g ∈ MonomialMap.fixing F B, ∀ j c Y, ℓ j c (Y * g.matrix) = ℓ (g.perm j) (g.scalar j * c) Y

theorem Machine.Labeling.mono {t : ℝ} (hℓ : M.Labeling ℓ B s) (le : s ≤ t) : M.Labeling ℓ B t :=
  ⟨fun i c => (hℓ.estimates i c).mono le, hℓ.rows, hℓ.transported⟩

/-- An invariant labels a column by its value when that column is in the marked position `b`. -/
theorem Machine.Invariant.labeling [M.Fits ρ] [M.Fits ι] {u : Matrix ρ ι F → ℝ} (hu : M.Invariant u B s) {b : ι} (hb : b ∈ B) :
    M.Labeling (fun i c Y => u (Y * (MonomialMap.place b i c).matrix)) B (s + 1) := by
  refine ⟨fun i c => (hu.monomial _).estimates, fun i c => (hu.monomial _).rows, fun g hg j c Y => ?_⟩
  rw [MonomialMap.mul_matrix_mul]
  refine hu.marked.eq_of_agree (fun x hx => ⟨?_, ?_⟩) Y
  · change g.perm (Equiv.swap b j x) = Equiv.swap b (g.perm j) x
    rw [g.perm.injective.map_swap, (hg b hb).1, (hg x hx).1]
  · change g.scalar (Equiv.swap b j x) * (if x = b then c else 1) = if x = b then g.scalar j * c else 1
    rw [Equiv.swap_apply_def]
    split_ifs
    exacts [rfl, by rw [(hg b hb).2, mul_one], by rw [(hg x hx).2, mul_one]]

theorem Machine.Labeling.onSubcode [M.Fits (E ⊕ ρ)] [M.Fits E] [M.Fits ι] (hℓ : M.Labeling ℓ B s) (nonneg : 0 ≤ s)
    (Δ : Matrix E E F) : M.Labeling (labelOnSubcode ℓ Δ) (withExtra (E ⊕ E) B) (s + 12) where
  estimates
    | .inl _, _ => (Estimates.const (c := 0) (by norm_num)).mono (by linarith)
    | .inr i, c => (hℓ.estimates i c).onSubcode (hℓ.rows i c) Δ
  rows
    | .inl _, _ => fun _ _ _ => rfl
    | .inr i, c => (hℓ.rows i c).onSubcode Δ
  transported g hg j c W := by
    obtain ⟨g, fixes, rfl⟩ := exists_eq_pad_of_mem hg
    rcases j with e | j
    · rfl
    · exact (onSubcode_pad Δ (ℓ j c) g W).trans
        (congrArg (SearchToDecision.onSubcode Δ · W) (funext (hℓ.transported g fixes j c)))

end SearchToDecision
