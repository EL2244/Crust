import Vrf.Hash.Walk.Proof.Entry
noncomputable section
namespace Vrf.Hash.Walk
open Classical Common Finset Quantum.Textbook
open scoped ENNReal
open Check
/-- The numbers V bound φ up to the points G. -/
def Good (φ : ℕ → ℝ≥0∞) (G V : List ℕ) : Prop := List.Forall₂ (fun g v => ∀ z ≤ g, φ z * one ≤ (v : ℕ)) G V
def stairs (z : ℕ) : List ℕ → List ℕ → ℝ≥0∞
  | g :: G, d :: D => ind (g + 1 ≤ z) * d + stairs z G D
  | _, _ => 0
theorem steps {φ : ℕ → ℝ≥0∞} {z g v : ℕ} {G V : List ℕ} (h : Good φ (g :: G) (v :: V)) (hz : z ≤ (g :: G).getLastD 0) :
    φ z * one ≤ v + stairs z (g :: G) (rises (v :: V)) := by
  induction G generalizing g v V with
  | nil => cases h with | cons a _ => exact (a z hz).trans le_self_add
  | cons g' G ih =>
    cases h with | cons a h =>
    cases h with | @cons _ v' _ V a' h =>
    by_cases k : z ≤ g
    · exact (a z k).trans le_self_add
    refine (ih (.cons a' h) hz).trans ?_
    rw [rises, stairs, ind_pos (by omega), one_mul, ← add_assoc]
    gcongr; exact_mod_cast (by omega)
theorem slope_sound {φ : ℕ → ℝ≥0∞} {z g v : ℕ} {G V : List ℕ} (h : Good φ (g :: G) (v :: V)) (hg : g < z)
    (hz : z ≤ (g :: G).getLastD 0) : φ z * one ≤ (Check.slope (g :: G) (v :: V) * z : ℕ) := by
  induction G generalizing g v V with
  | nil => exact absurd hz (by simpa using hg)
  | cons g' G ih =>
    cases h with | cons a h =>
    cases h with | @cons _ v' _ V a' h =>
    rw [Check.slope]
    by_cases k : z ≤ g'
    · refine (a' z k).trans (Nat.cast_le.2 (le_trans ?_ (Nat.mul_le_mul (le_max_left _ _) hg)))
      rw [add_mul, one_mul]; exact (Nat.lt_div_mul_add g.succ_pos).le
    · exact (ih (.cons a' h) (by omega) hz).trans (Nat.cast_le.2 (Nat.mul_le_mul_right _ (le_max_right _ _)))
theorem grid_cons (n x : ℕ) : ∃ l, grid n x = x :: l := by cases n <;> exact ⟨_, rfl⟩
theorem grid_le (n x : ℕ) : ∀ g ∈ grid n x, g ≤ (grid n x).getLastD 0 := by
  induction n generalizing x with
  | zero => simp [grid]
  | succ n ih =>
    obtain ⟨l, e⟩ := grid_cons n (x + max 1 (x / 5))
    have := ih (x + max 1 (x / 5))
    rw [grid, e] at *
    intro g hg
    rcases List.mem_cons.1 hg with rfl | hg
    · exact (Nat.le_add_right _ _).trans (this _ List.mem_cons_self)
    · exact this g hg
theorem le_floor {x : ℝ≥0∞} {N D : ℕ} (hD : 0 < D) (h : x * D ≤ N) : x ≤ (N / D + 1 : ℕ) := by
  refine (ENNReal.mul_le_mul_iff_left (c := D) (by simpa using hD.ne') (by simp)).1 (h.trans ?_)
  exact_mod_cast (by rw [add_mul, one_mul]; exact (Nat.lt_div_mul_add hD).le)
theorem of_real {x : ℝ≥0∞} (hx : x ≠ ⊤) {N D : ℕ} (hD : 0 < D) (h : x.toReal ≤ N / D) : x * D ≤ N := by
  rw [le_div_iff₀ (Nat.cast_pos.2 hD)] at h
  rw [← ENNReal.toReal_le_toReal (ENNReal.mul_ne_top hx (by simp)) (by simp)]; simpa using h

variable {Q e : ℕ} [NeZero (2 ^ e * Q)]
theorem mean_stairs {m g' : ℕ} (h : m ≤ g') (G D : List ℕ) :
    mean (table (2 ^ e * Q) Q m) (fun z => stairs z G D) * one ≤ (dot (G.map fun g => entry Q e g' (g + 1)) D : ℕ) := by
  induction G generalizing D with
  | nil => simp [stairs]
  | cons g G ih =>
    cases D with
    | nil => simp [stairs]
    | cons d D =>
      simp only [stairs, List.map_cons, dot, mean_add, mean_mul_const, add_mul, Nat.cast_add, Nat.cast_mul]
      refine add_le_add ?_ (ih D)
      rw [mul_right_comm]; gcongr
      exact of_real (mean_ind_ne_top _ _) one_pos (by
        rw [← pr_mean]; exact (tail_mono h _).trans (entry_sound _ _ g.succ_pos))
theorem good_next {φ : ℕ → ℝ≥0∞} (h1 : ∀ z, φ z ≤ 1) {n : ℕ} {V : List ℕ} (h : Good φ (grid n 0) V) :
    Good (fun m => mean (table (2 ^ e * Q) Q m) φ) (grid n 0)
      (next ((grid n 0).map fun m => (grid n 0).map fun g => entry Q e m (g + 1)) V) := by
  rw [next, forceL_eq, List.map_map, Good, List.forall₂_map_right_iff, List.forall₂_same]
  intro g' hg' m hm
  have top := grid_le n 0 g' hg'
  obtain ⟨l, e'⟩ := grid_cons n 0
  rw [e'] at h top ⊢
  obtain ⟨v, V, rfl⟩ : ∃ v V', V = v :: V' := by cases h; exact ⟨_, _, rfl⟩
  simp only [Function.comp, List.headD_cons]
  rw [(Nat.mono_cast (α := ℝ≥0∞)).map_min]
  refine le_min (mul_le_of_le_one_left' (mean_le_one _ h1)) ?_
  rw [← mean_mul_const]
  refine (mean_mono _ fun z hz => steps h ((table_le hz).trans (hm.trans top))).trans ?_
  rw [mean_add, mean_const, add_assoc, Nat.cast_add]
  exact add_le_add le_rfl (le_floor one_pos (mean_stairs hm _ _))
theorem above_sound {φ : ℕ → ℝ≥0∞} {c d M m : ℕ} (hd : 0 < d) (h : ∀ z, φ z * one ≤ (c * z : ℕ))
    (hf : (choices Q e + 14 * unit) * (2 ^ e * (d * (2 * d + 1))) ≤ M * unit) (hm : M ≤ m) :
    mean (table (2 ^ e * Q) Q m) φ * one ≤ (above e d c * m : ℕ) := by
  have D0 : 0 < d * 2 ^ e := by positivity
  set z₀ := (d + 1) * m / (d * 2 ^ e) + 1 with hz
  have tail : mean (table (2 ^ e * Q) Q m) (fun z => ind (z₀ ≤ z)) * (2 ^ 20 : ℕ) ≤ (1 : ℕ) :=
    of_real (mean_ind_ne_top _ _) (by positivity) (by
      rw [← pr_mean]
      refine (far_sound hd hf hm (le_trans (le_of_eq ?_) (lt_floor _ _ D0))).trans (by norm_num)
      have : (d : ℝ) ≠ 0 := by positivity
      push_cast; field_simp)
  have each (z) (hz' : z ∈ (table (2 ^ e * Q) Q m).support) : φ z * one * (d * 2 ^ e : ℕ) ≤
      (c * ((d + 1) * m) : ℕ) + ind (z₀ ≤ z) * (c * m * (d * 2 ^ e) : ℕ) := by
    refine (mul_le_mul_left (h z) _).trans ?_
    by_cases k : z₀ ≤ z
    · rw [ind_pos k, one_mul]
      refine le_add_left ?_
      exact_mod_cast Nat.mul_le_mul_right _ (Nat.mul_le_mul_left c (table_le hz'))
    · refine le_add_right ?_
      have : z * (d * 2 ^ e) ≤ (d + 1) * m := (Nat.le_div_iff_mul_le D0).1 (by omega)
      exact_mod_cast (by rw [mul_assoc]; exact Nat.mul_le_mul_left c this)
  have sum := mean_mono _ each
  rw [mean_mul_const, mean_mul_const, mean_add, mean_const, mean_mul_const] at sum
  refine (ENNReal.mul_le_mul_iff_left (c := (d * 2 ^ e * 2 ^ 20 : ℕ)) (by positivity) (by simp only [ne_eq, ENNReal.natCast_ne_top, not_false_eq_true])).1 ?_
  rw [Nat.cast_mul (d * 2 ^ e), ← mul_assoc]
  refine (mul_le_mul_left sum _).trans ?_
  rw [add_mul, mul_right_comm (mean _ _)]
  refine (add_le_add le_rfl (mul_le_mul_left tail _)).trans ?_
  have : c * ((d + 1) * 2 ^ 20 + d * 2 ^ e) ≤ above e d c * (d * 2 ^ e * 2 ^ 20) := by
    rw [above, add_mul (_ / _), one_mul]; exact (Nat.lt_div_mul_add (by positivity)).le
  have := Nat.mul_le_mul_right m this
  generalize 2 ^ 20 = T at this ⊢
  exact_mod_cast (by nlinarith)
/-- `survives` in ℝ≥0∞. -/
def sv (t Q : ℕ) [NeZero t] (k m : ℕ) : ℝ≥0∞ := mean (tables t Q k m) fun g => ind (1 ≤ g)
theorem sv_succ (t Q : ℕ) [NeZero t] (k : ℕ) : sv t Q (k + 1) = fun m => mean (table t Q m) (sv t Q k) :=
  funext fun _ => mean_bind _ _ _
theorem sv_zero (t Q : ℕ) [NeZero t] (k : ℕ) : sv t Q k 0 = 0 := by
  induction k with
  | zero => simp [sv, tables, ind]
  | succ k ih => rw [sv_succ]; exact le_zero_iff.1 (mean_le _ fun z hz => by rw [Nat.le_zero.1 (table_le hz), ih])
theorem loop_sound {d n : ℕ} (hd : 0 < d) (hf : far Q e d n) (k : ℕ) {j c : ℕ} {V : List ℕ}
    (h : Good (sv (2 ^ e * Q) Q j) (grid n 0) V) (hc : ∀ z, sv (2 ^ e * Q) Q j z * one ≤ (c * z : ℕ)) (z : ℕ) :
    sv (2 ^ e * Q) Q (j + k) z * one ≤
      (loop e d (grid n 0) ((grid n 0).map fun m => (grid n 0).map fun g => entry Q e m (g + 1)) k V c * z : ℕ) := by
  induction k generalizing j c V with
  | zero => exact hc z
  | succ k ih =>
    have g := good_next (Q := Q) (e := e) (φ := sv (2 ^ e * Q) Q j) (fun _ => mean_ind_le_one _ _) h
    rw [← sv_succ] at g
    rw [loop, forceL_eq, force_eq, add_comm k, ← add_assoc]
    refine ih g fun z => ?_
    rcases z.eq_zero_or_pos with rfl | z0
    · simp [sv_zero]
    by_cases far : (grid n 0).getLastD 0 ≤ z
    · rw [sv_succ]
      exact (above_sound hd hc hf far).trans (Nat.cast_le.2 (Nat.mul_le_mul_right _ (le_max_left _ _)))
    · refine le_trans ?_ (Nat.cast_le.2 (Nat.mul_le_mul_right _ (le_max_right _ _)))
      generalize next _ V = V' at g
      obtain ⟨l, e'⟩ := grid_cons n 0
      rw [e'] at g far ⊢
      obtain ⟨v, V', rfl⟩ : ∃ v V, V' = v :: V := by cases g; exact ⟨_, _, rfl⟩
      exact slope_sound g z0 (by omega)
theorem bound_sound {d n : ℕ} (hd : 0 < d) (hf : far Q e d n) (k m : ℕ) :
    survives (2 ^ e * Q) Q k m ≤ bound Q e d n k * m / one := by
  have s0 (z : ℕ) : sv (2 ^ e * Q) Q 0 z = ind (1 ≤ z) := mean_pure _ _
  have := loop_sound hd hf k (j := 0) (c := one) (V := (grid n 0).map fun g => if g = 0 then 0 else one) (by
    rw [Good, List.forall₂_map_right_iff, List.forall₂_same]
    intro g _ z hz
    rw [s0]; split
    · rw [ind_neg (by omega)]; simp
    · exact mul_le_of_le_one_left' (ind_le_one _)) (fun z => by
    rw [s0]; by_cases k : 1 ≤ z
    · rw [ind_pos k, one_mul]; exact Nat.cast_le.2 (Nat.le_mul_of_pos_right _ k)
    · rw [ind_neg k]; simp) m
  rw [zero_add] at this
  rw [bound, forceL_eq, forceM_eq, survives, pr_mean, le_div_iff₀ (Nat.cast_pos.2 one_pos)]
  simpa [sv] using ENNReal.toReal_mono (ENNReal.natCast_ne_top _) this
end Vrf.Hash.Walk
