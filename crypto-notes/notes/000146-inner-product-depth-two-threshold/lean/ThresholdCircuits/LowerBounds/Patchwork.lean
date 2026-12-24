import ThresholdCircuits.LowerBounds.Certificate
import ThresholdCircuits.LowerBounds.Division
import ThresholdCircuits.LowerBounds.Rounding

/-!
# Patchworks

A patchwork is a matrix that is made of different matrices of low rank on different sets of entries. The certificate
still vanishes to high order at a patchwork, provided that the set of an entry can be found by a few questions, each of
which is nearly a quotient of matrices of low rank. The proof allows one more question at a time, and removes the error
after each.
-/

noncomputable section

namespace ThresholdCircuits.LowerBounds

open Finset Matrix

variable {n k g N : ℕ} {α : Type} {Z : Bits n → Bits n → Prop}

/-- On the entries of `Z` that have a given label, `M` is a matrix of rank `R` plus blocks of rank `r`. -/
def IsPatchwork (Z : Bits n → Bits n → Prop) (label : Bits n → Bits n → α) (R r : ℕ) (M : Blocks n k) : Prop :=
  ∃ L : α → Blocks n k, (∀ v, LowRank ℂ (L v) R) ∧ ∀ x y, Z x y → (M x y - L (label x y) x y).rank ≤ r

/-- The new label is found from the old one by a question whose answer is nearly a quotient of matrices of low rank. -/
def IsQuestion (Z : Bits n → Bits n → Prop) (old new : Bits n → Bits n → α) (e : ℕ) (ε : ℝ) : Prop :=
  ∀ v, ∃ (answer : Bits n → Bits n → Bool) (next : Bool → α), (∀ x y, old x y = v → new x y = next (answer x y)) ∧
    IsNearRatio (fun x y => Z x y ∧ old x y = v) (fun x y => if answer x y then 1 else 0) e ε

theorem IsQuestion.mono {old new : Bits n → Bits n → α} {e : ℕ} {ε ε' : ℝ} (h : IsQuestion Z old new e ε)
    (le : ε ≤ ε') : IsQuestion Z old new e ε' := fun v =>
  let ⟨answer, next, decides, near⟩ := h v
  ⟨answer, next, decides, near.mono le⟩

/-- The patchworks are the values of integer polynomials, whose variables are the factors in all the decompositions.
When the variables are small, so are the patchwork and its matrices of low rank. -/
theorem exists_parametrization (k : ℕ) (Z : Bits n → Bits n → Prop) (label : Bits n → Bits n → α) (R r : ℕ) :
    ∃ (ζ : Type) (_ : Fintype ζ) (M : (ζ → ℂ) → Entry n k → ℂ), (∀ i, IsIntPoly (M · i)) ∧
      (∀ M₀, IsPatchwork Z label R r M₀ → ∃ z, M z = entries M₀) ∧
      ∀ z : ζ → ℂ, (∀ i, ‖z i‖ ≤ 1) → (∀ i, ‖M z i‖ ≤ R + r + 1) ∧ ∃ L : α → Blocks n k, (∀ v, LowRank ℂ (L v) R) ∧
        (∀ v x y i j, ‖L v x y i j‖ ≤ R) ∧ ∀ x y, Z x y → (blocks (M z) x y - L (label x y) x y).rank ≤ r := by
  classical
  -- The factors for a label are stored at one entry that has this label, so there are finitely many variables.
  obtain ⟨pick, same⟩ :
      ∃ pick : α → Bits n × Bits n, ∀ x y, label (pick (label x y)).1 (pick (label x y)).2 = label x y :=
    ⟨_, fun x y => Function.invFun_eq (f := fun p : Bits n × Bits n => label p.1 p.2) ⟨(x, y), rfl⟩⟩
  let ζ := Entry n k × Option (Fin R × Bool × Bits n ⊕ Fin r × Bool)
  let L (z : ζ → ℂ) (v : α) : Blocks n k := fun x y => .of fun i j =>
    ∑ s, z ((pick v, default, default), some (.inl (s, true, y))) * z ((pick v, i, j), some (.inl (s, false, x)))
  let E (z : ζ → ℂ) (p : Entry n k) : ℂ :=
    ∑ s, z ((p.1, p.2.1, default), some (.inr (s, true))) * z ((p.1, default, p.2.2), some (.inr (s, false)))
  have bilinear {c : ℕ} (f f' : Fin c → ζ) : IsIntPoly fun z => ∑ s, z (f s) * z (f' s) :=
    .sum _ fun _ => .mul (.var _) (.var _)
  refine ⟨ζ, Fintype.ofFinite _, fun z p =>
    if Z p.1.1 p.1.2 then L z (label p.1.1 p.1.2) p.1.1 p.1.2 p.2.1 p.2.2 + E z p else z (p, none),
    fun p => .ite _ (.add (bilinear _ _) (bilinear _ _)) (.var _), ?_, fun z hz => ?_⟩
  · rintro M₀ ⟨L₀, rank, close⟩
    choose a b eq using fun v => (rank v).exists_fin
    choose! u w eq' using fun x y h => rank_le_iff_exists_sum.1 (close x y h)
    refine ⟨fun
      | (p, none) => entries M₀ p
      | (p, some (.inl (s, c, x))) => if c then b (label p.1.1 p.1.2) s x else a (label p.1.1 p.1.2) s x p.2.1 p.2.2
      | (p, some (.inr (s, c))) => if c then u p.1.1 p.1.2 s p.2.1 else w p.1.1 p.1.2 s p.2.2, funext fun p => ?_⟩
    refine ite_eq_right_iff.2 fun h => ?_
    simp [L, E, same, ← eq' _ _ h, eq, Matrix.sum_apply, entries]
  have bound {c : ℕ} (f f' : Fin c → ζ) : ‖∑ s, z (f s) * z (f' s)‖ ≤ c :=
    (norm_sum_le _ _).trans ((sum_le_sum fun _ _ => (norm_mul _ _).trans_le
      (mul_le_one₀ (hz _) (norm_nonneg _) (hz _))).trans (by simp))
  have low (v : α) : LowRank ℂ (L z v) R :=
    ⟨Fin R, inferInstance, fun s x => .of fun i j => z ((pick v, i, j), some (.inl (s, false, x))),
      fun s y => z ((pick v, default, default), some (.inl (s, true, y))), by simp,
      fun x y => by ext; simp [L, Matrix.sum_apply]⟩
  refine ⟨fun p => ?_, L z, low, fun _ _ _ _ _ => bound _ _, fun x y h => rank_le_iff_exists_sum.2
    ⟨fun s i => z (((x, y), i, default), some (.inr (s, true))),
      fun s j => z (((x, y), default, j), some (.inr (s, false))), fun i j => by simp [blocks, h, E]⟩⟩
  dsimp only
  split_ifs
  · exact ((norm_add_le _ _).trans (add_le_add (bound _ _) (bound _ _))).trans (lt_add_one _).le
  · exact (hz _).trans (le_add_of_nonneg_left (by positivity))

/-- **One more question.** The patchwork that is `L₁` where the answer is yes and `L₀` where it is no is close to
`L₀ + (L₁ - L₀) f`, where `f` approximates the answer. This can be formed without knowing the answer. -/
theorem vanishes_after_question {G} (hG : IsCertificate n k g N G) {old new : Bits n → Bits n → α} {e h m κ R r : ℕ}
    (question : IsQuestion Z old new e ((1 / 2) ^ (h + g + 2))) (size : 2 ^ k * (R + r + 1 + 2) ≤ 2 ^ g) (hh : 0 < h)
    (accurate : g * N + (6 + g * 3) * N + (m + κ) ≤ h * κ)
    (before : ∀ M, IsPatchwork Z old (R + (R + R) * 2 ^ divisionCost k e) (r + 1) M →
      G.VanishesToOrder (entries M) (m + κ))
    (M₀ : Blocks n k) (patchwork : IsPatchwork Z new R r M₀) : G.VanishesToOrder (entries M₀) m := by
  classical
  have size : (2 : ℝ) ^ k * (R + r + 1 + 2) ≤ 2 ^ g := by exact_mod_cast size
  obtain ⟨ζ, _, M, integral, onto, small⟩ := exists_parametrization k Z new R r
  obtain ⟨z₀, eq⟩ := onto M₀ patchwork
  choose answer next decides near using question
  choose f rank near using fun v => (near v).divide (by positivity) k
  choose! E one near using fun x y (hZ : Z x y) => near (old x y) x y ⟨hZ, rfl⟩
  refine eq ▸ vanishes_of_nearly_vanishes (B := R + r + 1) hG.integral (fun w hw => ?_) integral hh accurate
    (fun z hz => ?_) z₀
  · refine (hG.bounded w (2 ^ g) (by positivity) fun x y =>
      (opNorm_le_of_entries fun _ _ => hw _).trans size).trans_eq ?_
    rw [pow_mul, pow_add, pow_mul]; norm_num
  obtain ⟨bounded, L, low, entry, close⟩ := small z hz
  -- Using the approximate answer gives a patchwork for the old labels.
  let Δ (v : α) (x y : Bits n) := L (next v true) x y - L (next v false) x y
  let error (x y : Bits n) := f (old x y) x y + E x y - ((if answer (old x y) x y then 1 else 0 : ℝ) : ℂ) • 1
  refine ⟨bounded, _, before (fun x y => blocks (M z) x y + if Z x y then Δ (old x y) x y * error x y else 0)
    ⟨fun v x y => L (next v false) x y + Δ v x y * f v x y,
      fun v => (low _).add (((low _).sub (low _)).mul (rank v)), fun x y hZ => ?_⟩, fun ⟨⟨x, y⟩, i, j⟩ => ?_⟩
  · refine le_of_eq_of_le (congrArg Matrix.rank ?_) ((rank_add_le _ _).trans
      (Nat.add_le_add (close x y hZ) ((rank_mul_le_right (Δ (old x y) x y) _).trans (one x y hZ))))
    simp only [ite_eq_left hZ, decides _ x y rfl, error, mul_sub, mul_add]
    cases answer (old x y) x y <;> simp [Δ] <;> abel
  -- It is close to the given one, because `Δ` is small when `z` is.
  show ‖M z ((x, y), i, j) + (if Z x y then Δ (old x y) x y * error x y else 0) i j - _‖ ≤ _
  rw [add_sub_cancel_left]
  split_ifs with hZ
  swap; · simp
  calc _ ≤ ∑ _l : Bits k, (R + R) * (2 * (1 / 2 : ℝ) ^ (h + g + 2)) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun l _ => (norm_mul _ _).trans_le ?_)
        exact mul_le_mul ((norm_sub_le _ _).trans (add_le_add (entry _ _ _ _ _) (entry _ _ _ _ _)))
          ((norm_apply_le_opNorm (error x y) _ _).trans (near x y hZ)) (norm_nonneg _) (by positivity)
    _ = 2 ^ k * R * (1 / 2 : ℝ) ^ g * (1 / 2) ^ h := by
        rw [sum_const, show #(univ : Finset (Bits k)) = 2 ^ k by simp, nsmul_eq_mul]; push_cast; ring
    _ ≤ 2 ^ g * (1 / 2 : ℝ) ^ g * (1 / 2) ^ h := by
        gcongr ?_ * _ * _
        exact le_trans (by gcongr; linarith [r.cast_nonneg (α := ℝ)]) size
    _ = _ := by rw [← mul_pow]; norm_num

end ThresholdCircuits.LowerBounds
