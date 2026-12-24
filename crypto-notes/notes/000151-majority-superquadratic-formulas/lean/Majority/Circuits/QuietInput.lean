import Majority.Circuits.Histories
import Majority.Circuits.RandomInput

/-!
# Many variables are quiet at one input

Section 16.3. A variable is quiet at an input if adding it changes at most c gates of its neighbourhood. From any
starting set, a trial is often quiet unless it changes a NOT gate (Lemma 16.3). We choose the starting set so that this
is rare, and then gather many quiet trials at one input just below the threshold (Lemma 16.4).

No circuit appears in this file. All that matters about a gate is its value, and the neighbourhoods that contain it.
-/

namespace Majority.Circuits
open Finset

/-- The bound h = D^q on the size of a history, where m = 2^(c+1), ε = 1/(10c), D = c m²/ε and q = m/ε. In (16.1) the
paper takes D^(q+1). -/
def historyBound (c : ℕ) : ℕ := (2 ^ (c + 1) * (2 ^ (c + 1) * c * (10 * c))) ^ (2 ^ (c + 1) * (10 * c))

/-- η(c), which is doubly exponential in `c`. -/
def η (c : ℕ) : ℕ := 48 * historyBound c ^ 3 * (10 * c) ^ 3

theorem historyBound_pos {c : ℕ} (hc : 0 < c) : 0 < historyBound c := by unfold historyBound; positivity

theorem η_pos {c : ℕ} (hc : 0 < c) : 0 < η c := by have := historyBound_pos hc; unfold η; positivity

variable {ι γ : Type} [LinearOrder ι] [DecidableEq γ]

/-- Adding `y` to `X` changes at most `c` gates of its neighbourhood. -/
def Quiet (V : ι → Finset γ) (val : γ → Finset ι → Bool) (c : ℕ) (X : Finset ι) (y : ι) : Prop :=
  #{w ∈ V y | val w X ≠ val w (insert y X)} ≤ c

/-- A chain passes through at most μ + 1 stages, and within a stage the gate `w` changes at most `α w` times, as counted
by a monotone function. In a monotone circuit there is one stage and α = 1. -/
structure FewChanges (G : Finset γ) (val : γ → Finset ι → Bool) (μ : ℕ) (α : γ → ℕ) (stage : Finset ι → ℕ) : Prop where
  mono : Monotone stage
  le : ∀ S, stage S ≤ μ
  counter : ∀ s, ∀ w ∈ G, ∃ φ : Finset ι → ℕ, Monotone φ ∧ (∀ S, φ S ≤ α w) ∧
    ∀ S T, S ⊆ T → stage S = s → stage T = s → val w S ≠ val w T → φ S < φ T

variable {G : Finset γ} {V : ι → Finset γ} {val : γ → Finset ι → Bool} {α : γ → ℕ} {stage : Finset ι → ℕ} {c m μ : ℕ}

section
variable (inside : ∀ y, V y ⊆ G) (few : ∀ w (U : Finset ι), #{y ∈ U | w ∈ V y} ≤ m)
include inside few

/-- Equation (16.3): most variables have small neighbourhoods, and so are adjacent to few others. -/
theorem exists_sparse (hm : 0 < m) (U : Finset ι) (d : ℕ) :
    ∃ Λ ⊆ U, d * #(U \ Λ) ≤ m * #G ∧ ∀ y ∈ Λ, #(earlier V Λ y) < m * d := by
  refine ⟨{y ∈ U | #(V y) < d}, filter_subset _ _, ?_, fun y hy => ?_⟩
  · rw [mul_comm d, mul_comm m]
    refine card_mul_le_card_mul (fun y w => w ∈ V y) (fun y hy => ?_) fun w _ => few w _
    rw [bipartiteAbove, filter_mem_eq_inter, inter_eq_right.2 (inside y)]
    grind
  · calc _ ≤ #((V y).biUnion fun w => {z ∈ U | w ∈ V z}) := card_le_card fun z hz => by
            obtain ⟨mem, -, w, wy, wz⟩ := mem_filter.1 hz
            exact mem_biUnion.2 ⟨w, wy, mem_filter.2 ⟨(mem_filter.1 mem).1, wz⟩⟩
      _ ≤ m * #(V y) := (card_biUnion_le_card_mul _ _ m fun w _ => few w U).trans_eq (mul_comm _ _)
      _ < m * d := Nat.mul_lt_mul_of_pos_left (mem_filter.1 hy).2 hm

open Classical in
/-- **Lemma 16.3.** Few trials stay in one stage and are not quiet, since each of them changes c + 1 gates. -/
theorem sum_loud_le (changes : FewChanges G val μ α stage) (Λ S : Finset ι) (q : ℕ) :
    (c + 1) * ∑ t ∈ range q, ∑ y ∈ Λ, (if ¬Quiet V val c (S ∪ history V Λ (t + 1) y) y ∧
      stage (insert y (S ∪ history V Λ (t + 1) y)) = stage S then 1 else 0) ≤ (q + m) * ∑ w ∈ G, α w := by
  choose! φ mono bound rises using changes.counter (stage S)
  rw [mul_sum G]
  refine le_trans ?_ (sum_le_sum fun w hw => sum_rises_le (mono w hw) (bound w hw) w (few w Λ) S q)
  rw [sum_comm (s := G), mul_sum]
  refine sum_le_sum fun t _ => ?_
  simp only [sum_filter]
  rw [sum_comm (s := G), mul_sum]
  refine sum_le_sum fun y _ => ?_
  split_ifs with loud
  · have same := le_antisymm ((changes.mono (subset_insert y _)).trans loud.2.le) (changes.mono subset_union_left)
    rw [mul_one, ← sum_filter, filter_mem_eq_inter, inter_eq_right.2 (inside y), ← card_filter]
    refine (not_le.1 loud.1).trans_le (card_le_card fun w hw => ?_)
    rw [mem_filter] at hw ⊢
    exact ⟨hw.1, rises w (inside y hw.1) _ _ (subset_insert _ _) same loud.2 hw.2⟩
  · exact Nat.zero_le _

/-- From every starting set, a random trial is quiet with probability 3ε, less the mean rise of the stage. -/
theorem exists_trials (changes : FewChanges G val μ α stage) (hc : 0 < c) (hm : 0 < m) {Λ : Finset ι} {D : ℕ} (hΛ : Λ.Nonempty)
    (sparse : ∀ y ∈ Λ, #(earlier V Λ y) < D) (budget : (10 * c - 1 : ℝ) * (∑ w ∈ G, α w : ℕ) ≤ 10 * c ^ 2 * #Λ) :
    ∃ T : Trials ι (Fin (m * (10 * c)) × Λ) Λ (D ^ (m * (10 * c))), (∀ π, earlier V Λ (T.var π) ⊆ T.history π) ∧
      ∀ S, 3 / (10 * c : ℕ) + stage S ≤
        (T.law.pr fun π => Quiet V val c (S ∪ T.history π) (T.var π)) + T.law.ex fun π => stage (S ∪ T.added π) := by
  classical
  have : Nonempty Λ := hΛ.to_subtype
  have : Nonempty (Fin (m * (10 * c))) := ⟨⟨0, by positivity⟩⟩
  refine ⟨{ law := unif _, var := fun π => π.2, history := fun π => history V Λ (π.1 + 1) π.2
            var_mem := fun π => π.2.2
            var_notMem := fun π h => lt_irrefl _ (of_mem_history h).2
            history_subset := fun π _ h => (of_mem_history h).1
            card_history := fun π => (card_history_lt sparse _ π.2.2).trans_le
              (Nat.pow_le_pow_right (Nat.zero_lt_of_lt (sparse _ π.2.2)) π.1.2)
            spread := fun B => ?_ }, fun π z hz => mem_biUnion.2 ⟨z, hz, mem_insert_self _ _⟩, fun S => ?_⟩
  · rw [pr_unif_snd fun y : Λ => y.1 ∈ B, pr_unif, Fintype.card_coe]
    exact div_le_div_of_nonneg_right (Nat.cast_le.2 <|
      card_le_card_of_injOn Subtype.val (fun y hy => (mem_filter.1 hy).2) fun _ _ _ _ => Subtype.ext) (Nat.cast_nonneg _)
  let loud (t : ℕ) (y : ι) : ℕ := if ¬Quiet V val c (S ∪ history V Λ (t + 1) y) y ∧
    stage (insert y (S ∪ history V Λ (t + 1) y)) = stage S then 1 else 0
  have rare : ((unif (Fin (m * (10 * c)) × Λ)).ex fun π => loud π.1 π.2) ≤ 1 - 3 / (10 * c : ℕ) := by
    have count : (c + 1) * ∑ π : Fin (m * (10 * c)) × Λ, loud π.1 π.2 ≤ (m * (10 * c) + m) * ∑ w ∈ G, α w := by
      refine le_of_eq_of_le (congrArg _ ?_) (sum_loud_le (c := c) inside few changes Λ S _)
      rw [Fintype.sum_prod_type, sum_range]
      exact sum_congr rfl fun t _ => sum_coe_sort Λ (loud t)
    rw [ex_unif, ← Nat.cast_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
    generalize ∑ π : Fin (m * (10 * c)) × Λ, loud π.1 π.2 = N, ∑ w ∈ G, α w = A at count budget
    have c1 : (1 : ℝ) ≤ c := Nat.one_le_cast.2 hc
    have Λ0 := hΛ.card_pos
    replace count : ((c + 1) * N : ℝ) ≤ (m * (10 * c) + m) * A := by exact_mod_cast count
    push_cast
    rw [div_le_iff₀ (by positivity), show (1 - 3 / (10 * c)) * (m * (10 * c) * #Λ : ℝ) = (10 * c - 3) * m * #Λ by field_simp]
    refine le_of_mul_le_mul_left ?_ (show 0 < ((c + 1) * (10 * c - 1) : ℝ) by nlinarith)
    linarith [mul_le_mul_of_nonneg_left count (by linarith : (0 : ℝ) ≤ 10 * c - 1),
      mul_le_mul_of_nonneg_left budget (by positivity : (0 : ℝ) ≤ m * (10 * c) + m),
      mul_nonneg (by nlinarith : (0 : ℝ) ≤ 50 * c ^ 2 - 37 * c + 3) (by positivity : (0 : ℝ) ≤ m * #Λ)]
  refine le_trans (b := (unif (Fin (m * (10 * c)) × Λ)).ex fun π => 1 + stage S - loud π.1 π.2) ?_ ?_
  · rw [Law.ex_sub, Law.ex_const]; linarith
  · rw [Law.pr_eq, ← Law.ex_add]
    refine Law.ex_mono _ fun π => ?_
    have later := changes.mono ((subset_union_left (s₁ := S) (s₂ := history V Λ (π.1 + 1) π.2)).trans (subset_insert π.2.1 _))
    simp only [Trials.added, union_insert, loud, sub_le_iff_le_add]
    norm_cast
    split_ifs <;> grind

end

/-- If trials are often quiet or raise the stage, then many variables are quiet at an input with just under `k` ones. -/
theorem Trials.exists_many_quiet {P : Type} {Λ Pad : Finset ι} {h e k : ℕ} (T : Trials ι P Λ h) (quiet : Finset ι → ι → Prop)
    (stages : ∀ S, stage S ≤ μ) (hμ : 0 < μ) (hh : 0 < h) (he : 2 ≤ e)
    (often : ∀ S, 3 / e + stage S ≤
      (T.law.pr fun π => quiet (S ∪ T.history π) (T.var π)) + T.law.ex fun π => stage (S ∪ T.added π))
    (apart : Disjoint Λ Pad) (hPad : k ≤ #Pad) (hΛ : k ≤ 4 * #Λ) (room : 48 * h ^ 3 * e ^ 3 * μ ≤ k) :
    ∃ X ⊆ Λ ∪ Pad, ∃ Y : Finset ι, #X + μ ≤ k ∧ k + 2 * μ ≤ #X + #Y ∧
      ∀ y ∈ Y, y ∉ X ∧ quiet X y ∧ ∃ π, T.var π = y ∧ T.history π ⊆ X := by
  obtain ⟨a, ha⟩ : ∃ a, a = μ * e * h := ⟨_, rfl⟩
  have small : μ + h ≤ a := by nlinarith [Nat.mul_le_mul_right h (Nat.mul_le_mul_left μ he)]
  have a0 : 0 < a := by omega
  -- The starting set gains at most a variables, so we pad it to k - 2a. There are M = 6hae trials.
  replace room : 8 * (6 * h * a * e * h * e) ≤ k := le_of_eq_of_le (by rw [ha]; ring) room
  have spare := Nat.mul_le_mul_left (6 * h * a * e * h) he
  have large : 2 * a ≤ 6 * h * a * e * h := calc
    _ ≤ 6 * 1 * a * 2 * 1 := by omega
    _ ≤ _ := by gcongr <;> omega
  obtain ⟨R, hR⟩ := T.exists_random_start quiet (M := 6 * h * a * e) (k := k - 2 * a) apart (by omega) (by omega) (by positivity)
  obtain ⟨A, hA, cardA, settled⟩ := T.exists_settled (f := fun A => R.ex fun S => stage (S ∪ A)) (ε := 1 / e) (N := μ * e)
    (by positivity) (Law.ex_nonneg _ _ fun _ => Nat.cast_nonneg _)
    fun A => Law.ex_le_const _ fun S => (Nat.cast_le.2 (stages _)).trans_eq (by push_cast; field_simp)
  obtain ⟨X, Y, gathered, many⟩ := hR A hA
  have mean := R.ex_mono fun S => often (S ∪ A)
  rw [Law.ex_add, Law.ex_add, Law.ex_const, Law.ex_comm R T.law] at mean
  simp only [← union_assoc] at settled
  have collisions : ((#A + 6 * h * a * e * h : ℕ) / #Λ : ℝ) ≤ 1 / e := by
    rw [div_le_div_iff₀ (Nat.cast_pos.2 (by omega)) (by positivity), one_mul, ← Nat.cast_mul, Nat.cast_le, add_mul]
    have := Nat.mul_le_mul_right e (show #A ≤ 6 * h * a * e * h by omega)
    omega
  have count : h * (6 * a) ≤ h * #Y := by
    refine Nat.cast_le.1 (le_trans ?_ many)
    refine le_of_eq_of_le (b := ((6 * h * a * e : ℕ) * (1 / e) : ℝ)) (by push_cast; field_simp) ?_
    exact mul_le_mul_of_nonneg_left (by linarith [show (3 / e : ℝ) = 3 * (1 / e) by ring]) (Nat.cast_nonneg _)
  have := Nat.le_of_mul_le_mul_left count hh
  have := gathered.card_ge
  have := gathered.card_le
  exact ⟨X, gathered.subset, Y, by omega, by omega, gathered.quiet⟩

/-- **Many quiet variables.** Let there be k + n' variables, and let the gates change at most c n' times in each of
μ + 1 stages. Then at some input with at most k - μ ones, enough variables with disjoint neighbourhoods are quiet to
take it to k + 2μ ones. -/
theorem exists_quiet_input (inside : ∀ y, V y ⊆ G) (few : ∀ w (U : Finset ι), #{y ∈ U | w ∈ V y} ≤ 2 ^ (c + 1))
    (changes : FewChanges G val μ α stage) (hc : 0 < c) (hμ : 0 < μ) {U : Finset ι} {k n' : ℕ} (hU : #U = k + n')
    (gates : #G ≤ c * n') (budget : ∑ w ∈ G, α w ≤ c * n') (room : η c * μ ≤ k) (low : k ≤ 2 * n') :
    ∃ X ⊆ U, ∃ Y ⊆ U, Disjoint X Y ∧ #X + μ ≤ k ∧ k + 2 * μ ≤ #X + #Y ∧ (∀ y ∈ Y, Quiet V val c X y) ∧
      (Y : Set ι).PairwiseDisjoint V := by
  have k0 := (Nat.mul_pos (η_pos hc) hμ).trans_le room
  -- Hold back k variables as padding, and of the rest keep those that are adjacent to few others.
  obtain ⟨Pad, hPad, cardPad⟩ := exists_subset_card_eq (s := U) (n := k) (by omega)
  obtain ⟨Λ, hΛ, lost, sparse⟩ := exists_sparse inside few (by positivity) (U \ Pad) (2 ^ (c + 1) * c * (10 * c))
  have total : #((U \ Pad) \ Λ) + #Λ = n' := by
    have := card_sdiff_add_card_eq_card hΛ; have := card_sdiff_add_card_eq_card hPad; omega
  generalize #((U \ Pad) \ Λ) = crowded at lost total
  replace lost : 10 * c * crowded ≤ n' := Nat.le_of_mul_le_mul_left (c := 2 ^ (c + 1) * c)
    (by linarith [Nat.mul_le_mul_left (2 ^ (c + 1)) gates]) (by positivity)
  have most : k ≤ 4 * #Λ := by nlinarith
  obtain ⟨T, adjacent, often⟩ := exists_trials inside few changes hc (by positivity) (card_pos.1 (by omega)) sparse (by
    have c1 : (1 : ℝ) ≤ c := Nat.one_le_cast.2 hc
    refine (mul_le_mul_of_nonneg_left (Nat.cast_le.2 budget) (by linarith)).trans ?_
    have h := (Nat.cast_le (α := ℝ)).2 (Nat.mul_le_mul_left c lost)
    subst total
    push_cast at h ⊢
    linarith)
  obtain ⟨X, hX, Y, below, above, quiet⟩ := T.exists_many_quiet (Quiet V val c) changes.le hμ (historyBound_pos hc) (by omega)
    often (sdiff_disjoint.mono_left hΛ) cardPad.ge most room
  have YΛ : Y ⊆ Λ := fun y hy => let ⟨_, _, π, e, _⟩ := quiet y hy; e ▸ T.var_mem π
  -- Of two adjacent variables, the earlier would be in the history of the later one, and so in X.
  have apart {y z} (hy : y ∈ Y) (hz : z ∈ Y) (lt : z < y) : Disjoint (V y) (V z) := disjoint_left.2 fun w wy wz => by
    obtain ⟨-, -, π, rfl, added⟩ := quiet y hy
    exact (quiet z hz).1 (added (adjacent π (mem_filter.2 ⟨YΛ hz, lt, w, wy, wz⟩)))
  exact ⟨X, hX.trans (union_subset (hΛ.trans sdiff_subset) hPad), Y, YΛ.trans (hΛ.trans sdiff_subset),
    disjoint_right.2 fun y hy => (quiet y hy).1, below, above, fun y hy => (quiet y hy).2.1,
    fun y hy z hz ne => (lt_or_gt_of_ne ne).elim (fun lt => (apart hz hy lt).symm) (apart hy hz)⟩

end Majority.Circuits
