import ShortCollisions.Sponge.Roots
import Shared.Probability.Concentration.SubGaussian

/-!
# What the online run has seen, and its bad events

Each online answer brings its own label and vertex, and if the vertex is good, the labels and vertices below it. On average that
is a constant number, so the run sees about `T` of them in all. A later answer repeats one only with the birthday probability.
-/

noncomputable section
namespace ShortCollisions.Sponge
open Real Cryptography Fintype

variable {G V I α : Type} [Fintype G] [Fintype V]

/-- The labels and vertices that come with the answer `r`. -/
def Brings (D : Edge G V → Prop) (d : ℕ) (n : ℝ) (r : G × V) (m : G ⊕ V) : Prop :=
  m = .inl r.1 ∨ m = .inr r.2 ∨ (Good D d n r.2 ∧ Shows D d r.2 m)

/-- An answer brings its own label and vertex, and two more for each edge of its tree. -/
theorem count_brings_le (D : Edge G V → Prop) (d : ℕ) (n : ℝ) (r : G × V) : count (Brings D d n r) ≤ 2 + size D d n r.2 * 2 := by
  have two (s : G × V) : (count fun m : G ⊕ V => m = .inl s.1 ∨ m = .inr s.2) ≤ 2 :=
    (count_or_le_add (count_eq _).le (count_eq _).le).trans (by norm_num)
  have edges : size D d n r.2 = count fun e => Good D d n r.2 ∧ Below D d r.2 e := by
    simp only [size, count, ind_and, Finset.mul_sum]
  rw [edges]
  refine le_trans (count_mono ?_) (count_or_le_add (two r) (count_le_mul (fun _ h => h) fun e _ => two e.2))
  rintro m (own | own | ⟨good, shows⟩)
  · exact .inl (.inl own)
  · exact .inl (.inr own)
  · rcases m with label | v
    · obtain ⟨e, below, rfl⟩ := shows
      exact .inr ⟨e, ⟨good, below⟩, .inl rfl⟩
    · obtain rfl | ⟨e, inner, rfl⟩ := Reaches.last shows
      exacts [.inl (.inr rfl), .inr ⟨e, ⟨good, inner.below⟩, .inr rfl⟩]

variable [Nonempty G] [Nonempty V]

section
variable (E : Exploration (randomPermutation G V) I) (d : ℕ) (n : ℝ) (A : Strategy (Bool × (G × V)) (G × V) α) (a : V)
  (F : Equiv.Perm (G × V))

/-- The labels and vertices that the run on the salt `a` has seen before its answer at time `t`. They take the place of the
paper's `Zₜ` and `Uₜ`. -/
def Seen (t : ℕ) (m : G ⊕ V) : Prop := m = .inr a ∨ (∃ i ≤ t, m = .inr (A.query (bothWays F) i).2.2) ∨
  ∃ i < t, E.Online A F i ∧ Brings (graph E F) d n (bothWays F (A.query (bothWays F) i)) m

/-- The total size of the trees that the run has hit before time `t`. -/
def load (t : ℕ) : ℝ := ∑ i ∈ Finset.range t, ind (E.Online A F i) * size (graph E F) d n (bothWays F (A.query (bothWays F) i)).2

/-- The answer `r` has a label or a vertex that has been seen, or a label that occurs again below it. -/
def Repeats (t : ℕ) (r : G × V) : Prop := Seen E d n A a F t (.inl r.1) ∨ Seen E d n A a F t (.inr r.2) ∨
  (Good (graph E F) d n r.2 ∧ Shows (graph E F) d r.2 (.inl r.1))

/-- No bad event occurs: no offline edge leaves the salt, the run sees at most `z` labels and vertices, and no online answer repeats
one. -/
structure Uneventful (T : ℕ) (z : ℝ) : Prop where
  salt : ¬∃ e, graph E F e ∧ a = e.1.2
  few : ∀ t < T, count (Seen E d n A a F t) ≤ z
  fresh : ∀ t < T, E.Online A F t → ¬Repeats E d n A a F t (bothWays F (A.query (bothWays F) t))

/-- So what the run has seen is bounded by the time and the load. -/
theorem count_seen_le (t : ℕ) : count (Seen E d n A a F t) ≤ 2 + 3 * t + 2 * load E d n A F t := by
  induction t with
  | zero =>
    refine (count_mono ?_).trans ((count_or_le_add (count_eq (.inr a : G ⊕ V)).le
      (count_eq (.inr (A.query (bothWays F) 0).2.2)).le).trans (by norm_num [load]))
    simp [Seen]
  | succ t ih =>
    have brought : (count fun m => E.Online A F t ∧ Brings (graph E F) d n (bothWays F (A.query (bothWays F) t)) m) ≤
        2 + ind (E.Online A F t) * size (graph E F) d n (bothWays F (A.query (bothWays F) t)).2 * 2 := by
      by_cases online : E.Online A F t
      · simpa [online] using count_brings_le _ d n _
      · simp [online]
    refine (count_mono ?_).trans ((count_or_le_add ih
      (count_or_le_add (count_eq (.inr (A.query (bothWays F) (t + 1)).2.2)).le brought)).trans ?_)
    · rintro m (salt | ⟨i, le, h⟩ | ⟨i, lt, h⟩)
      · exact .inl (.inl salt)
      · obtain le | rfl := Nat.le_succ_iff.1 le
        exacts [.inl (.inr (.inl ⟨i, le, h⟩)), .inr (.inl h)]
      · obtain lt | rfl := Nat.lt_succ_iff_lt_or_eq.1 lt
        exacts [.inl (.inr (.inr ⟨i, lt, h⟩)), .inr (.inr h)]
    · simp only [load, Finset.sum_range_succ, Nat.cast_succ]
      linarith

variable {E A F} {F' : Equiv.Perm (G × V)} {t : ℕ}

theorem seen_congr (same : E.Same F F') (view : A.view (bothWays F') t = A.view (bothWays F) t) :
    Seen E d n A a F' t = Seen E d n A a F t :=
  funext fun _ => propext <| or_congr_right <| or_congr
    (exists_congr fun _ => and_congr_right fun le => by rw [Strategy.query_eq view le])
    (exists_congr fun _ => and_congr_right fun lt => by
      rw [same.online_iff view lt.le, Strategy.answer_eq view lt, determines_graph E F F' same])

theorem load_congr (same : E.Same F F') (view : A.view (bothWays F') t = A.view (bothWays F) t) :
    load E d n A F' t = load E d n A F t :=
  Finset.sum_congr rfl fun i hi => by
    have lt := Finset.mem_range.1 hi
    rw [same.online_iff view lt.le, Strategy.answer_eq view lt, determines_graph E F F' same]

end

/-! ## The bad events are unlikely -/

variable {S T : ℕ} {L : ℝ} (off : Offline (randomPermutation G V) S T L) {d : ℕ} {n : ℝ}
  (A : Strategy (Bool × (G × V)) (G × V) α) (a : V) (room : 2 * (S * T + T) ≤ card (G × V))
  (mean : ∀ F, (unif V).ex (size (graph off.runs F) d n) ≤ 2)
include room mean

/-- The exponential moment of the load. Each online answer adds at most `T` to it, and a constant on average. -/
theorem ex_exp_load_le (hn : 0 < n) (le : n ≤ T) {t : ℕ} (ht : t ≤ T) :
    (off.law.ex fun F => exp (load off.runs d n A F t / T)) ≤ exp (8 * t / T) := by
  have hT : (0 : ℝ) < T := hn.trans_le le
  induction t with
  | zero => simp [load]
  | succ t ih =>
    let capital (F) : ℝ := exp (load off.runs d n A F t / T)
    let gain (F) (r : G × V) : ℝ := size (graph off.runs F) d n r.2 / T
    have nonneg (F r) : 0 ≤ gain F r := div_nonneg (size_nonneg _ _ _) hT.le
    have lazy := off.ex_online_le (t := t) (by change 2 * (1 * _) ≤ _; omega) A (fun F r => capital F * gain F r)
      (fun F r => mul_nonneg (exp_pos _).le (nonneg F r))
      fun F F' same view => by simp only [capital, gain, load_congr d n same view, determines_graph _ F F' same]
    have fair : (off.law.ex fun F => (unif (G × V)).ex fun r => capital F * gain F r) ≤ off.law.ex capital * (2 / T) := by
      rw [← Law.ex_mul_const]
      refine Law.ex_mono _ fun F => ?_
      rw [Law.ex_const_mul, Law.ex_div_const]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (((randomPermutation G V).ex_vertex _).le.trans (mean F)) hT.le) (exp_pos _).le
    calc (off.law.ex fun F => exp (load off.runs d n A F (t + 1) / T))
        ≤ off.law.ex fun F =>
            capital F + 2 * (ind (off.runs.Online A F t) * (capital F * gain F (bothWays F (A.query (bothWays F) t)))) :=
          Law.ex_mono _ fun F => by
            have h := exp_le_one_add_two_mul
              (mul_nonneg (ind_nonneg (off.runs.Online A F t)) (nonneg F (bothWays F (A.query (bothWays F) t))))
              ((ind_mul_le _ (nonneg _ _)).trans ((div_le_one hT).2 ((size_le _ _ hn.le _).trans le)))
            rw [load, Finset.sum_range_succ, add_div, exp_add, mul_div_assoc]
            exact (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans (le_of_eq (by simp only [capital, load]; ring))
      _ ≤ off.law.ex capital * (8 / T + 1) := by
          rw [Law.ex_add, Law.ex_const_mul]
          linear_combination 2 * lazy + 4 * fair
      _ ≤ exp (8 * t / T) * exp (8 / T) := mul_le_mul (ih (by omega)) (add_one_le_exp _) (by positivity) (exp_pos _).le
      _ = _ := by rw [← exp_add, Nat.cast_succ]; congr 1; ring

/-- The run is unlikely to see many more than `T` labels and vertices. -/
theorem pr_crowded_le (hn : 0 < n) (le : n ≤ T) (hL : 1 ≤ L) :
    (off.law.pr fun F => ∃ t < T, 32 * L * T < count (Seen off.runs d n A a F t)) ≤ exp (-L) := by
  have hT : (0 : ℝ) < T := hn.trans_le le
  have chernoff := Law.pr_ge_le_of_ex_exp_le (μ := off.law) (X := fun F => load off.runs d n A F T / T) (c := 8) zero_le_one
    (by simpa only [one_mul, mul_div_cancel_right₀ _ hT.ne'] using ex_exp_load_le off A room mean hn le le_rfl) (L + 8)
  refine (Law.pr_mono _ fun F ⟨t, lt, many⟩ => ?_).trans (chernoff.trans_eq (by congr 1; ring))
  have grows : load off.runs d n A F t ≤ load off.runs d n A F T :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono lt.le) fun _ _ _ => mul_nonneg (ind_nonneg _) (size_nonneg _ _ _)
  have early : (t : ℝ) + 1 ≤ T := by exact_mod_cast lt
  rw [le_div_iff₀ hT]
  linarith [count_seen_le off.runs d n A a F t, le_mul_of_one_le_left hT.le hL]

/-- The birthday bound for one answer: while the run has seen at most `z` labels and vertices, it is unlikely to repeat one. -/
theorem pr_repeats_le {z : ℝ} (hz : 0 ≤ z) (t : Fin T) :
    (off.law.pr fun F => off.runs.Online A F t ∧ count (Seen off.runs d n A a F t) ≤ z ∧
      Repeats off.runs d n A a F t (bothWays F (A.query (bothWays F) t))) ≤ 2 * (z / card G + (z / card V + 2 / card G)) := by
  refine (off.pr_online_le (t := t) (by have := t.2; change 2 * (1 * _) ≤ _; omega) A
    (fun F r => count (Seen off.runs d n A a F t) ≤ z ∧ Repeats off.runs d n A a F t r)
    fun F F' same view => by simp only [Repeats, seen_congr d n a same view, determines_graph _ F F' same]).trans
    (mul_le_mul_of_nonneg_left (Law.ex_le_const _ fun F => ?_) zero_le_two)
  by_cases few : count (Seen off.runs d n A a F t) ≤ z
  · refine (Law.pr_le_add _ fun _ h => h.2).trans (add_le_add ?_ ((Law.pr_or_le _ _ _).trans (add_le_add ?_ ?_)))
    · exact (pr_label fun g => Seen off.runs d n A a F t (.inl g)).le.trans (div_le_div_of_nonneg_right
        ((count_le_of_inj Sum.inl (fun _ h => h) fun _ _ _ _ => Sum.inl.inj).trans few) (Nat.cast_nonneg _))
    · exact ((randomPermutation G V).pr_vertex fun v => Seen off.runs d n A a F t (.inr v)).le.trans (div_le_div_of_nonneg_right
        ((count_le_of_inj Sum.inr (fun _ h => h) fun _ _ _ _ => Sum.inr.inj).trans few) (Nat.cast_nonneg _))
    · refine le_trans ?_ (div_le_div_of_nonneg_right (mean F) (Nat.cast_nonneg _))
      rw [← unif_prod_unif, Law.pr_prod', ← Law.ex_div_const]
      exact Law.ex_mono _ fun y =>
        (pr_unif_eq_count _).le.trans (div_le_div_of_nonneg_right (count_labels_le _ _ y) (Nat.cast_nonneg _))
  · rw [Law.pr_eq_zero _ fun _ h => few h.1]
    positivity

/-- Apart from the salt, the bad events have about the birthday probability. -/
theorem pr_eventful_le (hn : 0 < n) (le : n ≤ T) (hL : 1 ≤ L) :
    (off.law.pr fun F => ¬Uneventful off.runs d n A a F T (32 * L * T)) ≤
      (off.law.pr fun F => ∃ e, graph off.runs F e ∧ a = e.1.2) +
        (exp (-L) + T * (2 * (32 * L * T / card G + (32 * L * T / card V + 2 / card G)))) := by
  have repeats := off.law.pr_exists_le_card_mul_const (pr_repeats_le off A a room mean (z := 32 * L * T) (by positivity))
  rw [card_fin] at repeats
  refine (Law.pr_le_add _ fun F eventful => ?_).trans
    (add_le_add le_rfl ((Law.pr_or_le _ _ _).trans (add_le_add (pr_crowded_le off A a room mean hn le hL) repeats)))
  by_contra none
  have few (t) (lt : t < T) := not_lt.1 fun many => none (.inr (.inl ⟨t, lt, many⟩))
  exact eventful ⟨fun h => none (.inl h), few, fun t lt online h => none (.inr (.inr ⟨⟨t, lt⟩, online, few t lt, h⟩))⟩

end ShortCollisions.Sponge
