import SearchToDecision.Uniformity.Separating
import SearchToDecision.Labels.Solver

/-!
# Separating frequencies give a shortlist

The circuit runs the algorithm of Goldreich and Levin `r` times on each code. With noticeable probability it finds the separating
frequencies of the first code and the corresponding ones of the second. It then lists the pairs of columns whose labels agree. The
paper estimates real-valued labels instead of decoding the frequencies, but the idea is the same.
-/

noncomputable section
namespace SearchToDecision
open Complexity Matrix
open Fintype (card)
open Cancellation (Step)

variable {F ρ ι : Type} [Field F] [Fintype ρ] {r : ℕ}

/-- A frequency from the list of its coordinates. -/
def ofCoordinates (v : ρ ⊕ ι → F) : Step F ρ ι := (fun a => v (.inl a), fun i => v (.inr i))

/-- For some scalar, all the labels of the column `j` of the second code are those of a multiple of the column `i` of the
first. -/
def LabelsMatch (Y : Matrix ρ ι F × Matrix ρ ι F) (found : (Fin r → ρ ⊕ ι → F) × (Fin r → ρ ⊕ ι → F)) (i j : ι) : Prop :=
  ∃ c, ∀ t, columnLabel Y.2 (ofCoordinates (found.2 t)) j = rescaleLabel c (columnLabel Y.1 (ofCoordinates (found.1 t)) i)

variable [Fintype F] [DecidableEq F] [Fintype ι]

instance (Y : Matrix ρ ι F × Matrix ρ ι F) (found) (i j : ι) : Decidable (LabelsMatch (r := r) Y found i j) :=
  inferInstanceAs (Decidable (∃ _, _))

theorem Machine.computes_labelsMatch [Bits F] {M : Machine F} [M.Fits ρ] [M.Fits ι] [M.Fits (Fin r)] [M.Fits Fˣ] :
    M.Computes (fun (x : (Matrix ρ ι F × Matrix ρ ι F) × _) i j => decide (LabelsMatch (r := r) x.1 x.2 i j)) 1 := by
  have input : M.Poly (fun x : (Matrix ρ ι F × Matrix ρ ι F) × (Fin r → ρ ⊕ ι → F) × (Fin r → ρ ⊕ ι → F) => x) 0 := .id
  have word₁ (t i) := Poly.sum fun a => .op (· * ·) ((input.snd.fst.apply t).apply (.inl a)) (input.fst.fst.entry a i)
  have word₂ (t j) := Poly.sum fun a => .op (· * ·) ((input.snd.snd.apply t).apply (.inl a)) (input.fst.snd.entry a j)
  have test (i j : ι) := Decides.any fun c : Fˣ => .all fun t => ((word₂ t j).eq (.op (· * ·) (.const (c : F)) (word₁ t i))).and
    (((input.snd.snd.apply t).apply (.inr j)).eq (.op (· * ·) (.const ((c⁻¹ : Fˣ) : F)) ((input.snd.fst.apply t).apply (.inr i))))
  exact (Poly.pi fun i => Poly.pi fun j => ((test i j).congr (q := fun x => LabelsMatch x.1 x.2 i j) fun x =>
    exists_congr fun c => forall_congr' fun t => Prod.ext_iff).poly).computes

variable [DecidableEq ι] [Nonempty ι]

/-- If the frequencies found in the two codes both correspond to `b`, the table of matching labels is a shortlist. -/
theorem isShortlist_labelsMatch {Y : Matrix ρ ι F} {b : Fin r → Step F ρ ι} {δ : ℝ} (rare : ℙ[x, ∀ t, Agree Y (b t) x] ≤ δ)
    {S S' : Matrix ρ ρ F} {g : MonomialMap F ι} {found : (Fin r → ρ ⊕ ι → F) × (Fin r → ρ ⊕ ι → F)}
    (first : ∀ t, pullBack S 1 (ofCoordinates (found.1 t)) = b t)
    (second : ∀ t, pullBack S' g (ofCoordinates (found.2 t)) = b t) :
    IsShortlist (card Fˣ * δ) g.perm fun i j => LabelsMatch (S * Y, S' * Y * g.matrix) found i j := by
  have label₁ (t i) : columnLabel (S * Y) (ofCoordinates (found.1 t)) i = columnLabel Y (b t) i := by
    simpa [first] using columnLabel_monomial S 1 Y (ofCoordinates (found.1 t)) i
  have matching (i j) : LabelsMatch (S * Y, S' * Y * g.matrix) found i j ↔
      ∃ c, ∀ t, columnLabel Y (b t) (g.perm j) = rescaleLabel ((g.scalar j)⁻¹ * c) (columnLabel Y (b t) i) := by
    simp only [LabelsMatch, label₁, columnLabel_monomial, second, rescaleLabel_eq_iff (g.scalar j), rescaleLabel_mul]
  refine .of_relation (fun i i' => ∃ c, ∀ t, Agree Y (b t) ((i, i'), c)) ?_
    (fun j => decide_eq_true ((matching _ j).2 ⟨g.scalar j, by simp⟩)) fun i j j' listed listed' => ?_
  · refine (Law.pr_exists_le _ _).trans ((sum_eq_card_mul_ex_unif _).trans_le (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
    exact ((Law.ex_comm ..).trans (pr_unif_prod fun x => ∀ t, Agree Y (b t) x).symm).trans_le rare
  · obtain ⟨c, same⟩ := (matching i j).1 (of_decide_eq_true listed)
    obtain ⟨c', same'⟩ := (matching i j').1 (of_decide_eq_true listed')
    refine ⟨(g.scalar j')⁻¹ * c' * ((g.scalar j)⁻¹ * c)⁻¹, fun t => ?_⟩
    simp only [Agree, same, same', ← rescaleLabel_mul, inv_mul_cancel_right]

variable [DecidableEq ρ] [Bits F] {M : Machine F} [M.Fits ρ] [M.Fits ι] [M.Fits (ρ ⊕ ι)] [M.Fits (Fin r)] [M.Fits F] [M.Fits Fˣ]

theorem Machine.Correlogram.shortlists {Φ : Matrix ρ ι F → Step F ρ ι → ℝ} {s κ δ : ℝ} (hΦ : M.Correlogram Φ s) (hs : 1 ≤ s)
    (pos : 0 < κ) (small : κ ≤ 1) (many : 1 / 4 ≤ ℙ[Y, ∃ b : Fin r → Step F ρ ι, SeparatingFrequencies (Φ Y) κ δ Y b]) :
    M.Shortlists ρ ι (card Fˣ * δ) (2 * r * (300 * card ((ρ ⊕ ι) × F) ^ 2 / (κ / 8) ^ 2 * (4 * s) + 1) + 1)
      (((κ / (16 * card F ^ 2)) ^ r) ^ 2) := by
  have values (x) : M.Estimates (fun Y => Φ Y x) s := (hΦ.estimates x 0).congr fun Y => by
    rw [mulVec_zero, Prod.mk_zero_zero, add_zero]
  obtain ⟨out, samples, finds⟩ := Estimates.goldreich_levin values hs
    (Sum.elim (fun a => (Pi.single a 1, 0)) fun i => (0, Pi.single i 1) : ρ ⊕ ι → Step F ρ ι) pos small
  have repeated : M.Samples (fun Y => (out Y).iid (Fin r)) _ := .pi fun _ => samples
  have input : M.Computes (fun x : Matrix ρ ι F × Matrix ρ ι F => x) 0 := .id
  refine ⟨_, (((repeated.comp input.fst).prod (repeated.comp input.snd)).map (fun Y found i j => decide (LabelsMatch Y found i j))
    computes_labelsMatch).mono (le_of_eq (by rw [Fintype.card_fin]; ring)), many.trans (Law.pr_mono _ ?_)⟩
  rintro Y ⟨b, heavy, rare⟩ g S S' unit unit'
  have lucky {S : Matrix ρ ρ F} (unit : IsUnit S) (g : MonomialMap F ι) : (κ / (16 * card F ^ 2)) ^ r ≤
      ((out (S * Y * g.matrix)).iid (Fin r)).pr fun found => ∀ t, pullBack S g (ofCoordinates (found t)) = b t := by
    rw [Law.pr_pi_forall _ fun t v => pullBack S g (ofCoordinates v) = b t, ← Fin.prod_const]
    gcongr with t
    obtain ⟨b', image⟩ := (pullBack_bijective unit g).2 (b t)
    refine (finds _ b' (fun zero => (heavy t).1 ?_) ?_).trans (Law.pr_mono _ ?_)
    · rw [← image, zero, pullBack_zero]
    · rw [hΦ.weight_monomial unit, image]
      exact (heavy t).2
    · rintro _ rfl
      simpa [ofCoordinates, pair_prod, pair_vector] using image
  have both := mul_le_mul (lucky unit 1) (lucky unit' g) (by positivity) (Law.pr_nonneg _ _)
  rw [← sq, ← Law.pr_prod_and, MonomialMap.matrix_one, Matrix.mul_one] at both
  rw [Law.pr_map]
  exact both.trans (Law.pr_mono _ fun found right => isShortlist_labelsMatch rare right.1 right.2)

end SearchToDecision
