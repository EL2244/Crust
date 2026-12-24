import ShortCollisions.Deletion.Branching
import ShortCollisions.Deletion.Excursions
import ShortCollisions.Deletion.NoFunnels

/-!
# The budget is not used up

Each merge makes a tree rarer by a factor `χ`, so we let it multiply the weight by `1 / χ`. The accepted trees are either clean, and
then light by the branching argument, or they meet one of few exceptional edges. Together they stay within the budget, so the
greedy rule saturates few edges and leaves a narrow graph.
-/

noncomputable section
namespace ShortCollisions.Deletion
open MD Fintype

/-- A tree that is joined from two others by an edge weighs at most `1 / (w χ)` times the product of their weights. -/
theorem geometric_joins {w χ : ℝ} (hw : 0 < w) (hw₁ : w ≤ 1) (hχ : 0 < χ) (hχ₁ : χ ≤ 1) (a b : ℕ) :
    min 1 (w / χ ^ (a + b + 1)) ≤ 1 / (w * χ) * (min 1 (w / χ ^ a) * min 1 (w / χ ^ b)) := by
  have large (i : ℕ) : 1 ≤ 1 / (w * χ) * min 1 (w / χ ^ i) := by
    rw [one_div_mul_eq_div, one_le_div (by positivity)]
    exact (mul_le_of_le_one_right hw.le hχ₁).trans
      (le_min hw₁ ((le_div_iff₀ (by positivity)).2 (mul_le_of_le_one_right hw.le (pow_le_one₀ hχ.le hχ₁))))
  rcases min_choice 1 (w / χ ^ a) with ha | ha
  · rw [ha, one_mul]; exact (min_le_left _ _).trans (large b)
  rcases min_choice 1 (w / χ ^ b) with hb | hb
  · rw [hb, mul_one]; exact (min_le_left _ _).trans (large a)
  rw [ha, hb]
  exact (min_le_right _ _).trans (le_of_eq (by rw [pow_succ, pow_add]; field_simp))

variable {V Block α : Type} [Fintype V] [Nonempty V] [Fintype Block] {S T h : ℕ}

/-- **Few deletions leave a narrow graph**, however many runs are old, if only old vertices are shared by more than `ν` runs. -/
theorem Setting.usually_narrow (s : Setting V Block α S T) (hS : 1 ≤ S) (hT : 1 ≤ T) (hh : 1 ≤ h) (birthday : T ^ 2 ≤ card V)
    {ν z χ m : ℝ} (hν : 1 ≤ ν) (large : S ≤ z) (hχ : χ = 2 ^ 14 * h ^ 2 * (s.depth + 1) * (S * T) / card V)
    (hm : m = 4 * (h * ν) * z + S * T * χ ^ h) :
    Usually z (2 ^ S + 5) fun H => s.Sparse H ν → ∃ X : V × Block → Prop,
      Narrow H (fun x => edges s.runs T H x ∧ ¬X x) s.depth h ∧ count X ≤ 8 * s.old * (S * T ^ 2 / card V) + z + 256 * h ^ 2 * m := by
  have oneS : (1 : ℝ) ≤ S := Nat.one_le_cast.2 hS
  have posT : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have oneH : (1 : ℝ) ≤ h := Nat.one_le_cast.2 hh
  have posN : (0 : ℝ) < card V := Nat.cast_pos.2 card_pos
  have posP : (0 : ℝ) < S * T := mul_pos (by linarith) posT
  have posH : (0 : ℝ) < h := by linarith
  have posχ : 0 < χ := hχ ▸ div_pos (mul_pos (by positivity) posP) posN
  have oneU : 1 ≤ 4 * (h * ν) * z := one_le_mul_of_one_le_of_one_le (by nlinarith) (oneS.trans large)
  have tail : 0 < S * T * χ ^ h := mul_pos posP (pow_pos posχ h)
  have oneM : 1 ≤ m := by linarith
  have leM : m ≤ h * m := le_mul_of_one_le_left (by linarith) oneH
  rcases le_or_gt ((S : ℝ) * T) m with everything | some
  · -- We can afford to delete every edge.
    refine (Law.pr_eq_zero _ fun H fails => fails fun _ => ⟨edges s.runs T H, ?_, ?_⟩).le.trans (by positivity)
    · exact fun _ => ⟨fun _ => False, by simp, fun _ hx => (hx.1.2 hx.1.1).elim⟩
    · have : (0 : ℝ) ≤ 8 * s.old * (S * T ^ 2 / card V) := by positivity
      linarith [count_edges_le s.runs T H, mul_le_mul_of_nonneg_left leM posH.le]
  -- A bare probe weighs `w = m / (S T)`, so that a tree of `h` edges has full weight. The budget is `256 h m`.
  obtain ⟨w, hw⟩ : ∃ w, S * T * w = m := ⟨m / (S * T), mul_div_cancel₀ _ posP.ne'⟩
  have full : χ ^ h ≤ w := le_of_mul_le_mul_left (by linarith) posP
  have posW : 0 < w := (pow_pos posχ h).trans_le full
  have leW : w ≤ 1 := le_of_mul_le_mul_left (by linarith) posP
  have leχ : χ ≤ 1 := (pow_le_one_iff_of_nonneg posχ.le (by omega)).1 (full.trans leW)
  let W : Scale :=
    { h, ν, z, weight := fun i => min 1 (w / χ ^ i), budget := 256 * (h * m), h_pos := hh, one_le_ν := hν
      nonneg := fun i => le_min zero_le_one (by positivity), le_one := fun _ => min_le_left _ _
      full := min_eq_left ((one_le_div (pow_pos posχ h)).2 full), one_le_budget := by linarith, z_nonneg := by linarith }
  -- With this `χ` the shadows are thin and the branching process is subcritical.
  have stems : 2 ^ 13 * h * (S * T * ((h + 1) * (s.depth + 1))) ≤ χ * card V :=
    calc _ ≤ 2 ^ 13 * (h : ℝ) * (S * T * ((h + h) * (s.depth + 1))) := by gcongr
      _ = _ := by rw [hχ, div_mul_cancel₀ _ posN.ne']; ring
  have thin : 32 * (S * T) * ((h + 1) * (s.depth + 1)) ≤ (card V : ℝ) := by
    have : (0 : ℝ) ≤ S * T * ((h + 1) * (s.depth + 1)) := by positivity
    linarith [mul_le_mul_of_nonneg_right oneH this, mul_le_mul_of_nonneg_right leχ posN.le]
  have subcritical : 32 * (1 / (w * χ)) * (256 * (h * m)) * ((h + 1) * (s.depth + 1)) ≤ card V :=
    le_of_mul_le_mul_left (le_trans (le_of_eq (by rw [← hw]; field_simp; ring)) stems) posχ
  rw [show (2 : ℝ) ^ S + 5 = 1 + 1 + (1 + 1 + (2 ^ S + 1)) by ring]
  refine (((s.few_oldAccidents z).and (s.clean_light (W := W) (by positivity) (geometric_joins posW leW posχ leχ) subcritical)).and
    (s.few_exceptional W hT birthday thin large)).mono ?_
  rintro H ⟨⟨old, clean⟩, exceptional⟩ sparse
  -- An accepted tree is clean or meets an exceptional edge, and both kinds are light.
  have left : W.total (s.Accepted W H) < 256 * (h * m) := by
    have capped : W.Capped (s.Accepted W H) := W.greedy_capped _ _
    have bare : S * T * W.weight 0 = m := by simp only [W, pow_zero, div_one, min_eq_right leW, hw]
    have unit : W.unit ≤ m := by rw [hm]; exact le_add_of_nonneg_right tail.le
    calc W.total (s.Accepted W H) ≤ 40 * h * (S * T * W.weight 0 + W.unit) + 2 * count (s.Exceptional W H) :=
          (W.total_le_add fun σ accepted => (Accepted.clean_or_exceptional (W := W) thin accepted).imp (⟨accepted, ·⟩)
            (⟨accepted, ·⟩)).trans (add_le_add (clean sparse) (capped.total_meeting _))
      _ < _ := by rw [bare]; linarith [exceptional sparse, mul_le_mul_of_nonneg_left unit posH.le]
  refine ⟨s.Deleted W H, narrow_kept left, count_deleted.trans (add_le_add old ?_)⟩
  exact (mul_le_mul_of_nonneg_left left.le posH.le).trans (le_of_eq (by ring))

end ShortCollisions.Deletion
