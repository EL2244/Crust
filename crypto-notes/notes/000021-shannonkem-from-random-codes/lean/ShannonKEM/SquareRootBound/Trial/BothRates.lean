import ShannonKEM.SquareRootBound.Trial.ResampledColumns
import ShannonKEM.Background.CloseRates
/-!
# A trial behaves well for most matrices

Over a uniform matrix, a trial gives the test a syndrome if no error is resampled, and a uniform string
otherwise. The solver has only one matrix. But the trial adds random combinations of the additional checks
`γ` to the other rows, so for most matrices its acceptance probability is close to the mean `p`. The mean
square deviation is at most `v p` and at most `v (1 - p)`, with `v = 2 ^ (-|γ|)`. This leaves out the runs
in which elimination fails, whose probability `η` is counted apart.
-/
noncomputable section
namespace ShannonKEM.Search
open Classical Sum
variable {ι κ μ α α' β γ ρ : Type} {t : ℕ} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype α] [Fintype α']
  [Fintype β] [Fintype γ] [Fintype ρ]

/-- For most matrices, `g` accepts a uniform string with a probability close to `p₀`, and the syndrome of
any fixed vector of weight `t` with a probability close to `p₁`. -/
structure TwoSidedConcentrated (t : ℕ) (g : Augmented ρ κ → ℚ) (p₀ p₁ v η : ℚ) : Prop where
  uniform : Close g p₀ v η
  syndrome : ∀ e : OfWeight κ t, Close (fun H : Table ρ κ => g (view e.1 id H)) p₁ v η

/-- The lemma on additional checks, applied to the probability of rejection. -/
theorem deviation_le_mul_one_sub (ψ : Table ι κ → ℚ) (hψ : ∀ A, 0 ≤ ψ A ∧ ψ A ≤ 1) :
    meanSquareDeviation (fun M : Table (ι ⊕ γ) κ => avg fun R => ψ (recombine (M ∘ inl) R (M ∘ inr)))
      (avg ψ) ≤ (1 / 2) ^ Nat.card γ * (1 - avg ψ) := by
  have rejection := conc (γ := γ) (fun A => 1 - ψ A) fun A => ⟨sub_nonneg.2 (hψ A).2, sub_le_self _ (hψ A).1⟩
  simp only [avg_sub, avg_const] at rejection
  exact (avg_congr fun M => by ring).trans_le rejection

section
variable (row : α ⊕ α' ⊕ γ ↪ ρ) (g : Augmented (α ⊕ α') β → ℚ)

/-- Elimination turns the columns `P` into the identity matrix, with zeros below. -/
def PivotsEliminate (P : α → α ⊕ α' ⊕ γ → Bit) : Prop :=
  ∀ a ∈ elements α, sys.G P (elements α) (P a) = unit (inl a)

/-- The test on the matrix `C` and the syndrome of `w`. -/
def onSyndromeOf (w : α ⊕ β → Bit) (C : Table (α ⊕ α') β) : ℚ :=
  g (plant (Sum.elim (w ∘ inl) fun _ => 0) (w ∘ inr) C)

/-- The same after the rows have been recombined. This is the paper's modified trial. -/
def modifiedTrial (w : α ⊕ β → Bit) (C : Table ((α ⊕ α') ⊕ γ) β) : ℚ :=
  avg fun R => onSyndromeOf g w (recombine (C ∘ inl) R (C ∘ inr))

section
variable (e : α ⊕ β → Bit) {H : Table ρ (α ⊕ β)} {π : α ⊕ β ↪ α ⊕ β}
  (eliminates : PivotsEliminate fun a i => H (row.1 i) (π.1 (inl a)))
include eliminates

/-- Elimination turns `H e` into `(u, 0) + C v`, for the permuted errors `(u, v)` and the reduced
matrix `C`. -/
theorem reduced_syndrome (i) :
    red row ((optInj π).1 ∘ inl) ((optInj π).1 ∘ inr) (view e id H) i none =
      Sum.elim (Sum.elim ((e ∘ π.1) ∘ inl) fun _ => 0) (fun _ => 0) i +
        red row (π.1 ∘ inl) (π.1 ∘ inr) H i ⬝ᵥ ((e ∘ π.1) ∘ inr) := by
  have sumOfColumns : (fun i => H (row.1 i) ⬝ᵥ e) = comb (e ∘ π.1) fun j i => H (row.1 i) (π.1 j) :=
    funext fun i => (dot_comp π (clean_perm _ _) _).trans (dotProduct_comm _ _)
  show sys.G (fun a i => H (row.1 i) (π.1 (inl a))) _ (fun i => H (row.1 i) ⬝ᵥ e) _ = _
  rw [sumOfColumns, Step.G_comb, comb, dot_sum]
  refine congr (congrArg _ ?_) (dotProduct_comm _ _)
  -- The first columns have become unit vectors.
  rw [show (fun j => sys.G _ (elements α) (fun i => H (row.1 i) (π.1 j)) (asc i)) ∘ inl =
    fun a => unit (inl a) (asc i) from funext fun a => congrFun (eliminates a (enum_spec.2 a)) _]
  rcases i with (a | a) | a
  · rw [dotProduct_comm]
    exact (congrArg (· ⬝ᵥ _) (funext fun b => by simp [unit, asc, eq_comm])).trans (dot_unit a _)
  · exact dot_zero fun _ => ite_eq_right nofun
  · exact dot_zero fun _ => ite_eq_right nofun

/-- So the trial is the modified one, unless elimination fails. -/
theorem modifiedTrial_eq : modifiedTrial g (e ∘ π.1) (red row (π.1 ∘ inl) (π.1 ∘ inr) H) =
    stir g (red row ((optInj π).1 ∘ inl) ((optInj π).1 ∘ inr) (view e id H)) := by
  refine avg_congr fun R => congrArg g (funext₂ fun i o => ?_)
  cases o with
  | some _ => rfl
  | none =>
    show _ + recombine _ _ _ i ⬝ᵥ _ = recombine _ _ _ i none
    unfold recombine
    simp only [Function.comp_apply, reduced_syndrome row e eliminates, dot_add, dot_swap, Sum.elim_inl,
      Sum.elim_inr, zero_add]
    exact (add_assoc ..).symm

end

variable (hg : ∀ M, 0 ≤ g M ∧ g M ≤ 1)
include hg

/-- On a uniform string, permuting and eliminating only give another uniform input. -/
theorem trial_close_uniform {η : ℚ} (hη : 0 ≤ η) : Close (trial row g) (avg g) ((1 / 2) ^ Nat.card γ) η := by
  have reduced : meanSquareDeviation (trial row g) (avg g) ≤
      meanSquareDeviation (stir (γ := γ) g) (avg g) := by
    have jensen := dev_avg (fun M (π : α ⊕ β ↪ α ⊕ β) =>
      stir g (red row ((optInj π).1 ∘ inl) ((optInj π).1 ∘ inr) M)) fun _ => avg g
    rw [avg_const] at jensen
    exact jensen.trans (avg_le_const fun π =>
      (unif_red row (optInj π) fun M => (stir g M - avg g) * (stir g M - avg g)).le)
  exact ⟨trial row g, fun _ => 0, fun M => ⟨by simp, avg_01 fun _ => avg_01 fun _ => hg _⟩,
    reduced.trans (conc g hg), reduced.trans (deviation_le_mul_one_sub g hg), avg_le_const fun _ => hη⟩

/-- On a syndrome, the modified trial is concentrated, and elimination rarely fails. -/
theorem trial_close_syndrome (e : OfWeight (α ⊕ β) t) :
    Close (fun H : Table ρ (α ⊕ β) => trial row g (view e.1 id H)) (acceptsSyndrome t g)
      ((1 / 2) ^ Nat.card γ) (Nat.card α * (1 / 2) ^ (Nat.card α' + Nat.card γ)) := by
  let modified (H) (π : α ⊕ β ↪ α ⊕ β) := modifiedTrial g (e.1 ∘ π.1) (red row (π.1 ∘ inl) (π.1 ∘ inr) H)
  let fails (H : Table ρ (α ⊕ β)) (π : α ⊕ β ↪ α ⊕ β) :=
    ind (¬ PivotsEliminate fun a i => H (row.1 i) (π.1 (inl a)))
  have differ (H π) : |stir g (red row ((optInj π).1 ∘ inl) ((optInj π).1 ∘ inr) (view e.1 id H)) -
      modified H π| ≤ fails H π := by
    by_cases eliminates : PivotsEliminate fun a i => H (row.1 i) (π.1 (inl a))
    · rw [← modifiedTrial_eq row g e.1 eliminates, sub_self, abs_zero]
      exact ind_nonneg _
    · exact (abs_sub_le_of_nonneg_of_le (avg_01 fun _ => hg _).1 (avg_01 fun _ => hg _).2
        (avg_01 fun _ => hg _).1 (avg_01 fun _ => hg _).2).trans_eq (ind_pos eliminates).symm
  have mean : acceptsSyndrome t g = avg fun π : α ⊕ β ↪ α ⊕ β => avg (onSyndromeOf g (e.1 ∘ π.1)) :=
    (avg_perm (fun w => avg (onSyndromeOf g w)) e).symm
  -- For each permutation, the reduced matrix is uniform.
  have deviation : meanSquareDeviation (fun H => avg (modified H)) (acceptsSyndrome t g) ≤
      avg fun π : α ⊕ β ↪ α ⊕ β => meanSquareDeviation (modifiedTrial (γ := γ) g (e.1 ∘ π.1))
        (avg (onSyndromeOf g (e.1 ∘ π.1))) := by
    rw [mean]
    exact (dev_avg _ _).trans (avg_le fun π =>
      (unif_red row π fun C => (modifiedTrial g _ C - _) * (modifiedTrial g _ C - _)).le)
  refine ⟨fun H => avg (modified H), fun H => avg (fails H),
    fun H => ⟨⟨?_, ?_⟩, avg_01 fun _ => avg_01 fun _ => hg _⟩, deviation.trans ?_, deviation.trans ?_, ?_⟩
  · rw [← avg_sub]
    exact avg_le fun π => sub_le_of_abs_sub_le_left (differ H π)
  · rw [← avg_add]
    exact avg_le fun π => sub_le_iff_le_add'.1 (le_of_abs_le (differ H π))
  · exact (avg_le fun π => conc (onSyndromeOf g _) fun _ => hg _).trans_eq (by rw [avg_mul, mean])
  · exact (avg_le fun π => deviation_le_mul_one_sub (onSyndromeOf g _) fun _ => hg _).trans_eq
      (by rw [avg_mul, avg_sub, avg_const, mean])
  · rw [avg_comm]
    refine avg_le_const fun π =>
      (unif_cols row (Function.Embedding.inl.trans π) fun P => ind (¬ PivotsEliminate P)).trans_le ?_
    rw [← Nat.card_sum, ← length_elements (α := α)]
    exact sys_ok _ enum_spec.1

/-- **A trial is concentrated**, on uniform strings and on syndromes. -/
theorem trial_concentrated : TwoSidedConcentrated t (trial row g) (avg g) (acceptsSyndrome t g)
    ((1 / 2) ^ Nat.card γ) (Nat.card α * (1 / 2) ^ (Nat.card α' + Nat.card γ)) :=
  ⟨trial_close_uniform row g hg (by positivity), trial_close_syndrome row g hg⟩

end

/-- A mean over fresh columns is at least as concentrated. -/
theorem close_avg_join {Y : Type} {g : Y → ℚ} {p v η : ℚ} (close : Close g p v η)
    (φ : Table ι (μ ⊕ κ) → Y) (uniform : Unif φ) : Close (fun H => avg fun K => g (φ (join H K))) p v η := by
  obtain ⟨h, error, approx, variance₁, variance₀, small⟩ := close
  refine ⟨fun H => avg fun K => h (φ (join H K)), fun H => avg fun K => error (φ (join H K)),
    fun H => ⟨⟨?_, ?_⟩, avg_01 fun _ => (approx _).2⟩, (dev_join φ uniform h p).trans variance₁,
    (dev_join φ uniform h p).trans variance₀, ?_⟩
  · rw [← avg_sub]
    exact avg_le fun K => (approx _).1.1
  · rw [← avg_add]
    exact avg_le fun K => (approx _).1.2
  · rwa [avg_comm, avg_join fun M => error (φ M), uniform error]

/-- With some columns resampled, the acceptance probability is close to `p₁` if the columns `τ` in use
still cover the errors, and close to `p₀` if they do not. -/
theorem TwoSidedConcentrated.close {g : Augmented ρ κ → ℚ} {p₀ p₁ v η : ℚ}
    (concentrated : TwoSidedConcentrated t g p₀ p₁ v η) (e : OfWeight (μ ⊕ κ) t) (τ : κ ↪ μ ⊕ κ) :
    Close (rate g e.1 τ.1) (if Covers e.1 τ.1 then p₁ else p₀) v η := by
  split_ifs with covers
  · have same : rate g e.1 τ.1 =
        fun H => avg fun K => g (view (e.pull τ covers).1 id fun i j => join H K i (τ.1 j)) := by
      refine funext fun H => avg_congr fun K => congrArg g (funext₂ fun i o => ?_)
      cases o
      exacts [dot_comp τ covers _, rfl]
    rw [same]
    exact close_avg_join (concentrated.syndrome (e.pull τ covers))
      (fun (M : Table ρ (μ ⊕ κ)) i j => M i (τ.1 j)) (unif_restrict τ.2).pi
  · exact close_avg_join concentrated.uniform _ (unif_view τ covers)

end ShannonKEM.Search
