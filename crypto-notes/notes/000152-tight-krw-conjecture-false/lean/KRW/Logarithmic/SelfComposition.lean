import KRW.Logarithmic.Implications
import KRW.Outer.Balanced
import KRW.Formulas.HardInputs
import KRW.Encryption.Validity
import KRW.Certificates.Attacker

/-!
# A function composed with itself (Section 13)

Merge a balanced outer function `F` with the puzzles: an input is a string `x` together with a puzzle that encrypts `F(x)`.
The merged function is as costly as either part. In its composition with itself we treat the outer copy as `F` and the inner
copies as puzzles, which costs hardly more.

The same function refutes (Minimum), so the paper's separate argument for that hypothesis is not needed.
-/

noncomputable section

namespace KRW

open Complexity Filter Measure

variable {M : Measure} {V : Version} {k : ℕ} {d : ℝ}

namespace Balanced

variable (B : Balanced M k d)

/-- An input of the merged function. -/
abbrev Merged : Type := (B.ι → Bool) × Puzzle (2 ^ B.u) B.t

/-- The two halves have the same value. -/
def Agree (s : B.Merged) : Prop := s.2.Holds (B.F s.1)

def Value (s : B.Merged) : Prop := B.F s.1 = true

include B in
theorem one_le : (1 : ℝ) ≤ k := (one_le_lg B.two_le).trans B.lg_le

theorem lg_len_merged : lg (len B.Merged) ≤ 5 * k := by
  rw [len_prod, len_fun, len_bool, mul_one]
  exact (lg_add_le (d := 4 * k) (by linarith [lg_mono B.card_le, B.lg_le, B.one_le])
    (by linarith [lg_len_puzzle B.two_le B.pow_le, B.lg_le])).trans (by linarith [B.one_le])

theorem certifiable_agree : Certifiable (13 * k) B.Agree := by
  have s := IsProj.id (α := B.Merged)
  have both (b : Bool) := (((B.certifiable b).comp_proj _ s.fst).mono (d' := 11 * k) (by linarith [B.one_le])).and
    (((certifiable_holds B.two_le B.pow_le b).comp_proj _ s.snd).mono (by linarith [B.lg_le]))
  exact (((both false).or (both true)).mono (by linarith [B.one_le])).congr fun s => by cases h : B.F s.1 <;> simp [Agree, h]

/-- Having both halves does not make the value easier to find: replace first one half and then the other. -/
theorem hardOnAverage : ∃ C : ℕ, ∀ {M : Measure} {k : ℕ} {d : ℝ} (B : Balanced M k d), C * k ≤ d →
    M.HardOnAverage (d - C * k) (1 / 2) B.Agree B.Value := by
  obtain ⟨C₁, strings⟩ := exists_hard_inputs
  obtain ⟨C₂, puzzles⟩ := puzzles_hardOnAverage
  refine ⟨C₁ + C₂, fun {M k d} B large => ?_⟩
  push_cast at large ⊢
  have k0 := k.cast_nonneg (α := ℝ)
  obtain ⟨_, unpredictable⟩ := strings M B.ι B.F k (d - (C₁ + C₂) * k) B.one_le
    (by simpa using (lg_mono B.card_le).trans B.lg_le) (by linarith [B.le_of, mul_nonneg C₂.cast_nonneg k0])
  obtain ⟨μ, hμ, indistμ⟩ := hardOnAverage_of_unpredictable (sub_nonneg.2 large) unpredictable
  obtain ⟨ν, hν, indistν⟩ := (puzzles M B.u B.t B.two_le B.pow_le).mono (d' := d - (C₁ + C₂) * k)
    (by linarith [B.le_Δ, mul_nonneg C₁.cast_nonneg k0, mul_le_mul_of_nonneg_left B.lg_le C₂.cast_nonneg]) le_rfl
  refine ⟨fun b => (μ b).prod (ν b), fun b s hs => ?_, (indistμ.prod indistν).mono le_rfl (by norm_num)⟩
  obtain ⟨left, right⟩ := Law.mem_support_prod.1 hs
  obtain ⟨⟨b', holds⟩, value⟩ := hν b _ right
  have same : B.F s.1 = b' :=
    Bool.eq_iff_iff.2 ((hμ b _ left).2.trans (value.symm.trans (holds.true_iff (two_pos.trans_le B.two_le))))
  exact ⟨by rwa [Agree, same], (hμ b _ left).2⟩

/-- The merged partial function. -/
def merged : PartialFn (Fin (len B.Merged)) := asPartial B.Agree B.Value

/-- The total function that looks only at the first half. -/
def outer : BoolFn (Fin (len B.Merged)) := fun y => B.F (read y : B.Merged).1

theorem outer_extends : B.outer.Extends B.merged := fun _ _ hb => Bool.eq_iff_iff.2 (mem_asPartial.1 hb).2

/-- In a composition, the outer copy need not even keep the promise. -/
theorem ofPartial_comp_merged_le : M.ofPartial (B.outer.toPartial ⋄ₚ B.merged) ≤ d + 2 * k :=
  have parts := isProj_read (α := B.Merged) .id
  ((B.evaluates.comp_proj _ parts.fst).ofPartial_comp_le (g := B.merged) (.proj parts.snd)
    fun y b hb => B.outer_extends y b hb ▸ (mem_asPartial.1 hb).1).trans_eq (add_zero _)

/-- **Lemma 13.6.** The total function that first checks a proof of the promise. -/
theorem of_checked_comp_self_le {n : ℕ} {accepts : B.Merged × (Fin n → Bool) → Prop} {c : ℝ} (check : M.Decides c accepts)
    (sound : ∀ x, accepts x → B.Agree x.1) :
    M.of ((asFn fun x => accepts x ∧ B.Value x.1) ⋄ asFn fun x => accepts x ∧ B.Value x.1) ≤ d + 2 * k + 2 * c + 3 := by
  set H := asFn fun x => accepts x ∧ B.Value x.1
  have x := IsProj.id (α := B.Merged × (Fin n → Bool))
  have value := (of_le_iff.1 B.evaluates.of_le).comp_proj _ x.fst.fst
  have c0 := check.nonneg
  have whole : M.of H ≤ d + 2 * k + c + 1 :=
    of_asFn_le_iff.2 ((check.mono (by linarith [value.nonneg])).and (value.mono (by linarith)))
  have outerCheck : M.of (asFn accepts ⋄ H) ≤ d + 2 * k + 2 * c + 2 := by
    linarith [of_comp_le (M := M) (asFn accepts) H, of_asFn_le_iff.2 check]
  have outerValue := (B.evaluates.comp_proj _ (isProj_read (α := B.Merged × (Fin n → Bool)) .id).fst.fst).of_comp_checked_le
    (value := fun x => B.Value x.1) check x.fst.snd fun x ok => ⟨_, sound x ok, Iff.rfl⟩
  have both := (of_le_iff.1 outerCheck).and ((of_le_iff.1 outerValue).mono (by linarith))
  exact of_le_iff.2 ((both.mono (by linarith)).congr fun y =>
    (and_congr_left' asFn_eq_true).trans (asFn_eq_true (p := fun x => accepts x ∧ B.Value x.1)).symm)

end Balanced

/-- For any `ε` and `c`, the merged function falls short of `(1 + ε) M(H) - c log n` in its composition with itself. -/
theorem SelfComposition.exists_merged (hyp : SelfComposition M V) {ε : ℝ} (hε : 0 < ε) (c : ℝ) :
    ∃ (n : ℕ) (H : PartialFn (Fin n)) (G : BoolFn (Fin n)), G.Extends H ∧ 0 < M.ofPartial H ∧
      M.ofPartial (G.toPartial ⋄ₚ H) < (1 + ε) * M.ofPartial H - c * lg n := by
  obtain ⟨C, hard⟩ := Balanced.hardOnAverage
  obtain ⟨K, hK, gain⟩ : ∃ K ≥ (0 : ℝ), ε * K = C + 5 * |c| + 2 := ⟨(C + 5 * |c| + 2) / ε, by positivity, by field_simp⟩
  obtain ⟨_, balanced⟩ := hyp.balanced (K := K + C) (by positivity)
  obtain ⟨k, d, large, -, ⟨B⟩⟩ := balanced.exists
  have Kk := mul_nonneg hK k.cast_nonneg
  have costly : d - C * k < M.ofPartial B.merged := (hard B (by linarith)).lt_ofPartial (by norm_num)
  refine ⟨_, B.merged, B.outer, B.outer_extends, by linarith, B.ofPartial_comp_merged_le.trans_lt ?_⟩
  linarith [mul_le_mul (le_abs_self c) B.lg_len_merged (lg_nonneg _) (abs_nonneg c), congrArg (· * (k : ℝ)) gain,
    mul_le_mul_of_nonneg_left (show K * k ≤ M.ofPartial B.merged by linarith) hε.le]

/-- **Theorem 11.3(b).** -/
theorem not_selfComposition : ¬ SelfComposition M .mayBePartial := fun hyp => by
  have ⟨ε, hε, c, gains⟩ := hyp
  obtain ⟨n, H, G, hG, pos, short⟩ := hyp.exists_merged hε c
  exact short.not_ge ((gains n H (allows_of_pos pos)).trans (ofPartial_comp_le_of_extends hG))

/-- **Theorem 11.2**, for (Minimum). The outer function is a total function that extends the merged one. -/
theorem not_minimum : ¬ Minimum M .mayBePartial := fun hyp => by
  have ⟨ε, hε, c, gains⟩ := hyp
  obtain ⟨n, H, G, hG, pos, short⟩ := hyp.selfComposition.exists_merged hε (c * 2)
  have le : M.ofPartial H ≤ M.of G := ofPartial_le_of hG
  have := gains n n G H (nonConstant_of_pos (pos.trans_le le)) (allows_of_pos pos)
  rw [min_eq_right le, ← sq, lg_pow, Nat.cast_ofNat, ← mul_assoc] at this
  exact short.not_ge this

/-- **Theorem 11.3(a)**, in terms of certificates. -/
theorem SelfComposition.complementable (hyp : SelfComposition M .total) :
    ∃ K : ℝ, ∀ᶠ k : ℕ in atTop, Complementable k (K * k) := by
  have ⟨ε, hε, c, gains⟩ := hyp
  obtain ⟨C, certificate⟩ := complementable_of_shallow
  obtain ⟨C', hard⟩ := Balanced.hardOnAverage
  -- With `M(H) ≥ Kk`, the promised gain of `ε M(H)` exceeds all the errors together.
  obtain ⟨K, hK, gain⟩ : ∃ K ≥ (0 : ℝ), ε * K = 13 * C * (|c| + 3) + C' + 5 :=
    ⟨(13 * C * (|c| + 3) + C' + 5) / ε, by positivity, by field_simp⟩
  obtain ⟨K', balanced⟩ := hyp.balanced (K := K + 13 * C + C') (by positivity)
  refine ⟨C * (K' + 13), balanced.mono fun k ⟨d, large, small, ⟨B⟩⟩ => ?_⟩
  have one := B.one_le
  have Kk := mul_nonneg hK k.cast_nonneg
  have Ck : (0 : ℝ) ≤ C * k := by positivity
  have C'k : (0 : ℝ) ≤ C' * k := by positivity
  refine (certificate M B.Merged B.Agree B.Value B.u (13 * k) (d - (13 * C + C') * k) (by linarith)
    (by linarith [lg_mono B.pow_le, lg_two_pow B.u, B.lg_le]) (by linarith [B.lg_len_merged]) B.certifiable_agree
    (by linarith [B.le_Δ])
    ((hard B (by linarith)).mono (by linarith) le_rfl) fun n accepts size check sound => ?_).mono (by linarith)
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) C.cast_nonneg)
  refine of_asFn_le_iff.1 (not_lt.1 fun costly => ?_)
  have deep := lt_of_le_of_lt (show K * k ≤ _ by linarith) costly
  have := gains _ _ ((nonConstant_of_pos (Kk.trans_lt deep)).allowed _)
  simp only [toPartial_comp, ofPartial_toPartial] at this
  linarith [B.of_checked_comp_self_le check sound, mul_le_mul (le_abs_self c) size (lg_nonneg _) (abs_nonneg c),
    congrArg (· * (k : ℝ)) gain, mul_le_mul_of_nonneg_left deep.le hε.le]

end KRW
