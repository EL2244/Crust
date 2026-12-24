import ShiftConjugacy.PolynomialGraphs.Presentations
/-!
The safe zone, as the rest of the proof sees it. A letter on the satellites is *safe* if the matrices before and after
it have only a few long negative edges. The condition is open, and it holds between any two graphs whose paths have
finite norm, even if they have infinitely many edges. `class_kept` will show that safe letters act by conjugacies.
-/
namespace ShiftConjugacy
open PowerSeries Matrix Finset Filter
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable [Radius] {c : ℝ} {W W' W'' : SeriesMatrix ι} {z : Series} {i j : ι}

/-- The inverse is bounded by `B`, and the coefficients of the wrong sign, weighted by r^k, are bounded by ω_i ω_j. -/
structure NearlyNonneg (B : ℝ) (ω : ι → ℝ) (W : SeriesMatrix ι) : Prop where
  acyclic : Acyclic W
  inv : ∀ i j, NormLE (W⁻¹ i j) B
  positivePart : ∀ i j, PositivePartLE ((W - 1) i j) (ω i * ω j)

/-- A letter with entry `z` between `W` and `W'` is safe for the constant `c`: the coefficients of the wrong sign are
small compared with the size of the letter and of the inverses. -/
def Safe (c : ℝ) (W W' : SeriesMatrix ι) (z : Series) : Prop :=
  ∃ (B : ℝ) (ω : ι → ℝ), 1 ≤ B ∧ (∀ i, 0 ≤ ω i) ∧ B ^ 2 * ∑ i, ω i < c ∧ NormLE z B ∧ NearlyNonneg B ω W ∧
    NearlyNonneg B ω W'

/-- A graph that may have infinitely many edges: I - W is a non-negative matrix over 𝒪 with no cycle of length 0, and
its paths have finite norm. -/
structure Frame (W : SeriesMatrix ι) : Prop where
  mem : MatrixIn 𝒪 W
  nonneg : EntriesNonneg (1 - W)
  acyclic : Acyclic W
  inv : MatrixIn 𝒪 W⁻¹

theorem MatrixIn.eventually_normLE (h : MatrixIn 𝒪 W) : ∀ᶠ B in atTop, ∀ i j, NormLE (W i j) B :=
  eventually_all.2 fun i => eventually_all.2 fun j => ShiftConjugacy.eventually_normLE (h i j)

theorem EntriesNonneg.positivePart (h : EntriesNonneg (1 - W)) (i j : ι) {a : ℝ} (ha : 0 ≤ a) :
    PositivePartLE ((W - 1) i j) a :=
  positivePart_of_nonpos (sub_nonpos.2 (sub_nonneg.1 (h i j))) ha

/-- Every letter between two frames is safe. -/
theorem Frame.safe (h : Frame W) (h' : Frame W') (hz : z ∈ 𝒪) (hc : 0 < c) : Safe c W W' z := by
  obtain ⟨B, one_le, letter, paths, paths'⟩ := ((eventually_ge_atTop 1).and <| (eventually_normLE hz).and <|
    h.inv.eventually_normLE.and h'.inv.eventually_normLE).exists
  exact ⟨B, 0, one_le, fun _ => le_rfl, by simpa using hc, letter,
    ⟨h.acyclic, paths, fun i j => h.nonneg.positivePart i j (by simp)⟩,
    ⟨h'.acyclic, paths', fun i j => h'.nonneg.positivePart i j (by simp)⟩⟩

/-- The strict inequality in `Safe` leaves room. -/
theorem safe_room {B : ℝ} {ω : ι → ℝ} (h : B ^ 2 * ∑ i, ω i < c) : ∃ η, 0 < η ∧ (B + η) ^ 2 * ∑ i, (ω i + η) < c :=
  have continuous : ContinuousAt (fun η => (B + η) ^ 2 * ∑ i, (ω i + η)) 0 := by fun_prop
  (continuous.eventually_lt continuousAt_const (by simpa using h)).exists_gt

/-- A safe row operation. -/
structure SafeStep (c : ℝ) (i j : ι) (z : Series) (W W' : SeriesMatrix ι) : Prop where
  ne : i ≠ j
  eq : W' = 𝐞 i j z * W
  safe : Safe c W W' z

theorem SafeStep.mem (h : SafeStep c i j z W W') : z ∈ 𝒪 := by
  obtain ⟨B, _, _, _, _, hz, _⟩ := h.safe
  exact hz.mem

theorem SafeStep.symm (h : SafeStep c i j z W W') : SafeStep c i j (-z) W' W := by
  obtain ⟨B, ω, h1, h2, h3, h4, h5, h6⟩ := h.safe
  exact ⟨h.ne, by simp [h.eq, ← mul_assoc, transvection_mul_transvection_same _ _ h.ne],
    B, ω, h1, h2, h3, h4.neg, h6, h5⟩

/-- A sequence of safe row operations. -/
def SafeWalk (c : ℝ) : SeriesMatrix ι → SeriesMatrix ι → Prop :=
  Relation.ReflTransGen fun W W' => ∃ i j z, SafeStep c i j z W W'

theorem SafeWalk.refl : SafeWalk c W W := Relation.ReflTransGen.refl

theorem SafeWalk.step (h : SafeWalk c W W') (hs : SafeStep c i j z W' W'') : SafeWalk c W W'' := h.tail ⟨i, j, z, hs⟩

theorem SafeWalk.trans : SafeWalk c W W' → SafeWalk c W' W'' → SafeWalk c W W'' := Relation.ReflTransGen.trans

theorem SafeWalk.symm (h : SafeWalk c W W') : SafeWalk c W' W :=
  Relation.ReflTransGen.mono (fun _ _ ⟨i, j, z, hs⟩ => ⟨i, j, -z, hs.symm⟩) _ _ (Relation.reflTransGen_swap.2 h)

/-- `Y P Q` is a property of the matrix P W Q together with the words that lead to it. It is kept by safe letters on
either side, and by the pairs (I + WT, (I + TW)⁻¹), which fix W. -/
structure KeptBySafeSteps (c : ℝ) (W : SeriesMatrix ι) (Y : SeriesMatrix ι → SeriesMatrix ι → Prop) : Prop where
  row : ∀ P Q i j x, Word polys P → Word polys Q → i ≠ j → x ∈ polys →
    Safe c (P * W * Q) (𝐞 i j x * (P * W * Q)) x → (Y (𝐞 i j x * P) Q ↔ Y P Q)
  col : ∀ P Q i j x, Word polys P → Word polys Q → i ≠ j → x ∈ polys →
    Safe c (P * W * Q) (P * W * Q * 𝐞 i j x) x → (Y P (Q * 𝐞 i j x) ↔ Y P Q)
  fix : ∀ P Q T Q₀, Word polys P → Word polys Q → MatrixIn polys T → MatrixIn polys Q₀ → Q₀ * (1 + T * W) = 1 →
    (Y (P * (1 + W * T)) (Q₀ * Q) ↔ Y P Q)

end
end ShiftConjugacy
