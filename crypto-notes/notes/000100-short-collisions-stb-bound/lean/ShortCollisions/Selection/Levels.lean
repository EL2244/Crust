import ShortCollisions.Selection.Compression

/-!
# Edges of all weights

Execute the selector on `S` sample tuples before the offline runs. An edge of weight `w` is seen within about `1 / w` executions, so an
edge that first appears after about `n` of them has weight at most about `1 / n`. There are only `n T` such edges, and the compression
lemma depends on the product of the two numbers. So every power of two `n` contributes the same amount, about `T` for each hole.
-/

noncomputable section
namespace ShortCollisions.Selection
open Real Fintype

variable {Ω Q R V X ι : Type} [Finite Ω] [Nonempty Ω] {S T : ℕ} {L : ℝ}

/-- From a tail bound to an exponential moment. -/
theorem expTail_of_tail {Y : Ω → ℝ} {a : ℝ} (nonneg : 0 ≤ a) (tail : ∀ m, a ≤ m → ((unif Ω).pr fun F => m ≤ Y F) ≤ exp (-m)) :
    ExpTail fun F => (Y F - a) / 2 - 3 := by
  -- Round the exponent down to an integer `n`. Each value of `n` adds at most `2⁻ⁿ` to the moment.
  let level (F : Ω) : ℕ := ⌊(Y F - a) / 2⌋₊
  have rare (n : ℕ) : (unif Ω).pr (level · = n) * exp n ≤ (1 / 2) ^ n := by
    rcases eq_or_ne n 0 with rfl | pos
    · simpa using Law.pr_le_one _ _
    have large (F : Ω) (h : level F = n) : a + 2 * n ≤ Y F := by linarith [(Nat.le_floor_iff' pos).1 h.ge]
    calc _ ≤ exp (-(a + 2 * n)) * exp n := by
          gcongr; exact (Law.pr_mono _ large).trans (tail _ (le_add_of_nonneg_right (by positivity)))
      _ ≤ exp (-1) ^ n := by rw [← exp_add, ← exp_nat_mul, exp_le_exp]; linarith
      _ ≤ _ := by gcongr; exact exp_neg_one_lt_half.le
  obtain ⟨top, largest⟩ := Finite.exists_le level
  calc ((unif Ω).ex fun F => exp ((Y F - a) / 2 - 3))
      ≤ (unif Ω).ex fun F => (∑ n ∈ Finset.range (top + 1), ind (level F = n) * exp n) / exp 2 := Law.ex_mono _ fun F => by
        simp only [ind_eq_ite, boole_mul, Finset.sum_ite_eq, Finset.mem_range_succ_iff, largest F, ite_true, ← exp_sub, exp_le_exp]
        linarith [Nat.lt_floor_add_one ((Y F - a) / 2)]
    _ ≤ 1 := by
        simp only [Law.ex_div_const, Law.ex_sum, Law.ex_mul_const, ex_ind, div_le_one (exp_pos 2)]
        exact (Finset.sum_le_sum fun n _ => rare n).trans ((sum_geometric_two_le _).trans (by linarith [add_one_le_exp 2]))

/-- How many sample executions are complete at a position of the extended sequence. -/
def stage : Fin S × Fin T ⊕ Fin S × Fin T → ℕ := Sum.elim (·.1) fun _ => S

theorem count_stage_lt (n : ℕ) : (count fun i : Fin S × Fin T ⊕ Fin S × Fin T => stage i < n) ≤ 2 * n * T := by
  rcases le_total n S with le | ge
  · refine (count_le_card_of_surj (fun p : Fin n × Fin T => .inl (Fin.castLE le p.1, p.2)) ?_).trans ?_
    · rintro (p | p) early
      exacts [⟨(⟨p.1, early⟩, p.2), rfl⟩, absurd le (Nat.not_le.2 early)]
    · simp only [card_prod, card_fin]; exact_mod_cast (by nlinarith [Nat.zero_le (n * T)] : n * T ≤ 2 * n * T)
  · refine (count_le_card _).trans ?_
    simp only [card_sum, card_prod, card_fin]
    exact_mod_cast (by linarith [Nat.mul_le_mul_right T ge] : S * T + S * T ≤ 2 * n * T)

variable [Fintype R] [Nonempty R] [Fintype V] [Nonempty V] [Fintype ι] {M : Model Ω Q R V} (tb : Table M X) (sel : Selector Q R ι)

/-- The extended sequence: the sample executions on the tuples `ys`, and then the offline queries. -/
abbrev extended (ys : Fin S → ι → R) (offline : Exploration M (Fin S × Fin T)) : Exploration M (Fin S × Fin T ⊕ Fin S × Fin T) :=
  (Exploration.ofRuns M (fun ρ => sel (ys ρ)) T).append offline

/-- Some entry is missed by the first `a` sample executions, although its weight is at least `3 L / a`. -/
def Table.Late (T : ℕ) (L : ℝ) (ys : Fin S → ι → R) (F : Ω) : Prop :=
  ∃ (x : X) (a : Fin (S + 1)), 3 * L ≤ (a : ℕ) * tb.weight sel T F x ∧ ∀ ρ : Fin S, (ρ : ℕ) < a → ¬tb.Reads (sel (ys ρ)) T F x

/-- Heavy entries are found early. -/
theorem pr_late_le [Fintype X] (entries : card X ≤ exp L) (runs : S + 1 ≤ exp L) (F : Ω) :
    (((unif (ι → R)).iid (Fin S)).pr fun ys => tb.Late sel T L ys F) ≤ exp (-L) := by
  refine (Law.pr_exists_le_card_mul_const _ fun x => Law.pr_exists_le_card_mul_const _ (p := exp (-(3 * L))) fun a => ?_).trans ?_
  · by_cases heavy : 3 * L ≤ (a : ℕ) * tb.weight sel T F x
    · have le : (a : ℕ) ≤ S := Nat.le_of_lt_succ a.2
      have missed := Law.pr_pi_forall_mem (fun _ : Fin S => unif (ι → R)) (Finset.univ.image (Fin.castLE le))
        fun _ y => ¬tb.Reads (sel y) T F x
      rw [Finset.prod_const, Finset.card_image_of_injective _ (Fin.castLE_injective le), Law.pr_not, Finset.card_univ,
        card_fin] at missed
      refine le_trans (Law.pr_mono _ fun ys h => ?_)
        (missed.le.trans ((one_sub_pow_le_exp_neg_mul (Law.pr_le_one _ _) _).trans (exp_le_exp.2 (neg_le_neg heavy))))
      exact Finset.forall_mem_image.2 fun j _ => h.2 _ j.2
    · exact (Law.pr_eq_zero _ fun _ h => heavy h.1).le.trans (exp_pos _).le
  · calc card X * (card (Fin (S + 1)) * exp (-(3 * L))) ≤ exp L * (exp L * exp (-(3 * L))) := by
          rw [card_fin]; push_cast; gcongr
      _ = exp (-L) := by rw [← exp_add, ← exp_add]; congr 1; ring

/-- If no entry is late, every edge of the extended sequence belongs to the level of some power of two. -/
theorem sum_le_levels (hL : 1 ≤ L) {ys : Fin S → ι → R} (offline : Exploration M (Fin S × Fin T)) {F : Ω}
    (timely : ¬tb.Late sel T L ys F) :
    ∑ i, ind ((extended sel ys offline).New F i) * M.preference sel T F (M.vertex ((extended sel ys offline).answer F i)) ≤
      ∑ j ∈ Finset.range (Nat.log 2 (2 * S + 1) + 1),
        tb.favour (extended sel ys offline) sel T (stage · < 2 ^ j) (8 * L / (2 ^ j : ℕ)) F := by
  unfold Table.favour
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => (ind_mul_le_ind_mul fun new => ?_).trans (Finset.mul_sum _ _ _).le
  let x := tb.entry F ((extended sel ys offline).query F i)
  have le : stage i ≤ S := by rcases i with p | p; exacts [p.1.2.le, le_rfl]
  -- The edge is new, so the sample executions before it have missed it, and so it is light.
  have missed (ρ : Fin S) (lt : (ρ : ℕ) < stage i) : ¬tb.Reads (sel (ys ρ)) T F x := by
    rintro ⟨t, ht, e⟩
    refine new (.inl (ρ, ⟨t, ht⟩)) ?_ ((tb.entry_eq_iff _ _ _).1 e)
    rcases i with p | p
    · exact (Exploration.position_lt_iff (a := ρ) (b := p.1) ⟨t, ht⟩ p.2).2 (.inl lt)
    · exact Exploration.append_lt _ _ _ _
  have light : stage i * tb.weight sel T F x < 3 * L :=
    not_le.1 fun heavy => timely ⟨x, ⟨stage i, Nat.lt_succ_of_le le⟩, heavy, missed⟩
  -- It belongs to the level of the first power of two above its stage.
  have below := Nat.pow_log_le_self 2 (x := 2 * stage i + 1) (by omega)
  have above := Nat.lt_pow_succ_log_self (b := 2) (by omega) (2 * stage i + 1)
  rw [Nat.pow_succ] at above
  refine le_trans ?_ (Finset.single_le_sum (a := Nat.log 2 (2 * stage i + 1))
    (f := fun j => tb.merit (extended sel ys offline) F sel T (stage · < 2 ^ j) (8 * L / (2 ^ j : ℕ)) i)
    (fun _ _ => mul_nonneg (ind_nonneg _) (M.preference_nonneg _ _ _ _))
    (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.log_mono_right (by omega)))))
  refine le_mul_of_one_le_left (M.preference_nonneg _ _ _ _) (ind_of ⟨show stage i < _ by omega, ?_⟩).ge
  have h0 : 0 ≤ tb.weight sel T F x := Law.pr_nonneg _ _
  have h1 : tb.weight sel T F x ≤ 1 := Law.pr_le_one _ _
  rw [le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le.2 below) h0).trans ?_
  push_cast
  linarith

variable [Fintype X] {tb} (setting : Setting tb ι (Fin S × Fin T ⊕ Fin S × Fin T) T L) (hS : 1 ≤ S)
  (sparse : 2 ^ 10 * (S * T) ≤ card V)
include setting hS sparse

/-- **One level**, for a dense oracle and a selector that a hint chooses. -/
theorem ex_level_le {H : Type} [Fintype H] (small : card H ≤ exp L) {μ : Law Ω} {s : ℝ} (dense : Dense μ s)
    (sel : (H → Prop) → Selector Q R ι) (E : (H → Prop) → Exploration M (Fin S × Fin T ⊕ Fin S × Fin T)) (hint : Ω → H → Prop)
    {n : ℕ} (pos : 0 < n) (le : n ≤ 3 * S) :
    (μ.ex fun F => tb.favour (E (hint F)) (sel (hint F)) T (stage · < n) (8 * L / n) F) ≤
      2 ^ 48 * L ^ 2 * T * (6 * S + card ι + 2 * (s + L * (μ.ex fun F => count (hint F)) + 4)) := by
  have hL := setting.one_le
  have hT : (1 : ℝ) ≤ T := Nat.one_le_cast.2 setting.time_pos
  have hS' : (1 : ℝ) ≤ S := Nat.one_le_cast.2 hS
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 pos
  have hD : (0 : ℝ) ≤ card ι := Nat.cast_nonneg _
  have positions : (n * T : ℝ) ≤ 3 * S * T := by exact_mod_cast Nat.mul_le_mul_right T le
  have sparse' : (2 ^ 10 * (S * T) : ℝ) ≤ card V := by exact_mod_cast sparse
  have unit : 0 < 2 ^ 48 * L ^ 2 * T := by positivity
  have product : 8 * L / n * (2 * n * T) = 16 * L * T := by field_simp; ring
  have tail (τ : H → Prop) := expTail_of_tail (a := 6 * S + card ι)
    (Y := fun F => tb.favour (E τ) (sel τ) T (stage · < n) (8 * L / n) F / (2 ^ 48 * L ^ 2 * T)) (by positivity) fun m hm =>
      (Law.pr_mono _ fun F h => by rw [le_div_iff₀ unit] at h; rw [product]; linarith).trans
        (compression (θ := 8 * L / n) (m := m) setting (sel τ) (E τ) (by positivity) (count_stage_lt n) (by nlinarith)
          (by rw [product]; nlinarith) (by linarith) (by linarith) (by nlinarith))
  have := dense.ex_le (ExpTail.hint tail small hint)
  simp only [Law.ex_sub, Law.ex_div_const, Law.ex_const_mul, Law.ex_const] at this
  exact (div_le_iff₀' unit).1 (by linarith)

end ShortCollisions.Selection
