import ShortCollisions.Sponge.Critical
import ShortCollisions.Sponge.FewRoots
import ShortCollisions.Planting.Lemma
import ShortCollisions.Selection.Lemma

/-!
# The chance of the online run against the sponge

A winning run meets a bad event or has a critical edge on one of its walks. Bad events are rare, and critical edges are bounded by
planting targets: few critical vertices are roots, and the others are hard to select.
-/

noncomputable section
namespace ShortCollisions.Sponge
open Real Cryptography Fintype

variable {G V : Type} [AddCommGroup G] [Fintype G] [Fintype V] [Nonempty V] {S T B d : ℕ} {L n : ℝ}

/-- How large a good tree may be, so that the run sees few labels and the hint is short. This is the paper's `n₀`. -/
structure TreeSize (N S T B d : ℕ) (n : ℝ) : Prop where
  pos : 0 < n
  le_time : n ≤ T
  few_seen : S * T * (ind (d ≠ 0) * n) ≤ N
  short_hint : S * T ^ 2 * (ind (d ≠ 0) * n) * B ≤ (S * B + T) * N

variable (range : Range (card G) (card V) S T L) (trees : TreeSize (card V) S T B d n) (off : Offline (randomPermutation G V) S T L)
  (finder : Finder (Bool × (G × V)) (G × V) V T B)

omit [AddCommGroup G] [Nonempty V] in
theorem Range.room (range : Range (card G) (card V) S T L) : 2 * (T * (1 * (S * T + T))) ≤ card (G × V) := by
  have labels : T ≤ card G := Nat.cast_le.1 range.time_le_labels
  have : T ≤ S * T := Nat.le_mul_of_pos_left _ range.advice_pos
  have := range.sparse
  rw [card_prod, mul_left_comm]
  exact Nat.mul_le_mul labels (by omega)

include range

/-- The selection lemma applies in this range. -/
theorem Range.hardToSelect : (randomPermutation G V).HardToSelect S T L :=
  hardToSelect_permutation
    ⟨range.advice_pos, range.time_pos, range.sparse, range.vertices_le, by
      have : (0 : ℝ) ≤ card G * card V := by positivity
      push_cast
      linarith [range.points_le]⟩
    ((mul_le_mul_of_nonneg_left range.time_le_sq (by linarith [range.one_le])).trans range.few_labels)

include trees

/-- A uniform vertex has on average at most two edges in its good tree. -/
theorem mean_size_le (F : Equiv.Perm (G × V)) : (unif V).ex (size (graph off.runs F) d n) ≤ 2 := by
  have sparse : (S : ℝ) * T ≤ card V := by exact_mod_cast le_trans (by omega) range.sparse
  have edges : count (graph off.runs F) ≤ S * T := (count_graph_le _ F).trans (by simp)
  have := mul_le_mul_of_nonneg_right edges (add_nonneg zero_le_one (mul_nonneg (ind_nonneg (d ≠ 0)) trees.pos.le))
  rw [ex_unif, div_le_iff₀ (Nat.cast_pos.2 card_pos)]
  linarith [sum_size_le (graph off.runs F) d trees.pos.le, trees.few_seen]

/-- **The bad events** cost one try at the offline vertices, and the birthday bound. -/
theorem bad_events_le : (off.law.ex fun F => (unif V).pr fun a => ¬Uneventful off.runs d n (finder.run a) a F T (32 * L * T)) ≤
    S * T / card V + 2 ^ 7 * L * (T ^ 2 / card V + T ^ 2 / card G) := by
  have hL := range.one_le
  have room : 2 * (S * T + T) ≤ card (G × V) :=
    (Nat.mul_le_mul_left 2 (by rw [one_mul]; exact Nat.le_mul_of_pos_left _ range.time_pos)).trans range.room
  have salt : ((unif V).ex fun a => off.law.pr fun F => ∃ e, graph off.runs F e ∧ a = e.1.2) ≤ S * T / card V :=
    (Law.ex_comm _ _ _).le.trans (Law.ex_le_const _ fun F => (pr_unif_eq_count _).le.trans (div_le_div_of_nonneg_right
      ((count_tails_le _).trans ((count_graph_le _ F).trans (by simp))) (Nat.cast_nonneg _)))
  refine (Law.ex_comm _ _ _).le.trans ((Law.ex_mono _ fun a =>
    pr_eventful_le off (finder.run a) a room (mean_size_le range trees off) trees.pos trees.le_time hL).trans ?_)
  rw [Law.ex_add, Law.ex_const]
  have large : (T : ℝ) ≤ L * T ^ 2 := range.time_le_sq.trans (le_mul_of_one_le_left (by positivity) hL)
  have crowded : exp (-L) ≤ L * T ^ 2 / card V := by
    rw [exp_neg, ← one_div]
    exact div_le_div₀ (by positivity) (range.one_le_time.trans large) (Nat.cast_pos.2 card_pos) range.vertices_le
  have own := div_le_div_of_nonneg_right large (Nat.cast_nonneg (card G))
  have h₁ : 0 ≤ L * (T ^ 2 / card V) := by positivity
  have h₂ : 0 ≤ L * (T ^ 2 / card G) := by positivity
  linear_combination salt + crowded + 4 * own + 63 * h₁ + 60 * h₂

/-- **The critical edges** cost the conjectured bound, and `T` tries at the critical roots. -/
theorem critical_edges_le (hB : 1 ≤ B) :
    (off.law.ex fun F => (unif V).pr fun a => ∃ t, count (Seen off.runs d n (finder.run a) a F t) ≤ 32 * L * T ∧
      CriticalAt off.runs d n finder a F t) ≤ 2 ^ 72 * L ^ 5 * ((S * T * B + T ^ 2) / card V) +
        4 * (T * (ind (d ≠ 0) * (64 * ((S * T) ^ 2 / card V)) + S * T / n + 2 ^ 9 * L ^ 2 * (S + T)) / card V) := by
  have hL := range.one_le
  have hN := range.one_le_vertices
  -- What the run has seen is a function of the offline transcript and the view.
  let seen (F : Equiv.Perm (G × V)) (a : V) (view : List (G × V)) (m : G ⊕ V) : Prop := ∃ F', off.runs.Same F F' ∧
    (finder.run a).view (bothWays F') view.length = view ∧ Seen off.runs d n (finder.run a) a F' view.length m
  have seen_view (F a t) : seen F a ((finder.run a).view (bothWays F) t) = Seen off.runs d n (finder.run a) a F t := by
    ext m
    simp only [seen, Strategy.length_view]
    exact ⟨fun ⟨F', same, view, h⟩ => seen_congr d n a same view ▸ h, fun h => ⟨F, fun _ => rfl, rfl, h⟩⟩
  have items : (card V : ℝ) * card (Option ((G × V) ⊕ V)) ≤ exp L := by
    have := le_mul_of_one_le_left (Nat.cast_nonneg (card V)) range.one_le_labels
    refine (mul_le_mul_of_nonneg_left (?_ : _ ≤ 4 * ((card G : ℝ) * card V)) (Nat.cast_nonneg _)).trans (by linarith [range.small])
    simp only [card_option, card_sum, card_prod]
    push_cast
    linarith
  -- Plant targets, with notes on the good trees as the hint.
  have short := mul_le_mul_of_nonneg_left (off.law.ex_le_const
    (mean_notes_le d off.runs (mul_nonneg (ind_nonneg (d ≠ 0)) trees.pos.le))) (Nat.cast_nonneg T)
  have planted := planting range.hardToSelect hL hB range.time_pos range.room items off finder (goodGuide off.runs d n) short
    (fun F F' same => by
      simp only [seen, determines_graph _ F F' same, (classes_eq_iff off.runs.same_equivalence _ _).2 same])
    (few_critical_roots range off d trees.pos seen)
  refine le_trans ?_ (planted.trans (add_le_add ?_ le_rfl))
  · refine Law.ex_mono _ fun F => Law.pr_mono _ fun a ⟨t, few, follows, critical⟩ => ?_
    rw [← seen_view] at few critical
    exact ⟨t, follows, few, critical⟩
  -- The trees are small enough for the hint to cost only a constant factor.
  · have sq : (T : ℝ) ^ 2 / card V ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast range.few_vertices) (Nat.cast_nonneg _)
    have hint := (div_le_iff₀ (by positivity)).2 trees.short_hint
    have length : (S + T * (card (Fin S × Fin T) * (1 + 2 * (ind (d ≠ 0) * n)) / card V)) * T * B + T ^ 2 ≤
        4 * ((S : ℝ) * T * B + T ^ 2) := by
      simp only [card_prod, card_fin, Nat.cast_mul]
      linear_combination (S : ℝ) * T * B * sq + 2 * (T : ℝ) * hint + sq_nonneg (T : ℝ)
    linear_combination 2 ^ 70 * L ^ 5 * div_le_div_of_nonneg_right length (Nat.cast_nonneg (card V))

/-- **The chance of the online run**: the conjectured bound, the roots above accidents, and the roots of large trees. -/
theorem chance_le (hB : 1 ≤ B) (short : B ≤ d + 2) : (off.law.ex fun F => finder.chance (construction G V) (bothWays F)) ≤
    2 ^ 73 * L ^ 5 * spongeStb (card G) (card V) S T B + 256 * (ind (d ≠ 0) * (S ^ 2 * T ^ 3 / card V ^ 2)) +
      4 * (S * T ^ 2 / card V / n) := by
  refine le_trans ?_ ((add_le_add (bad_events_le range trees off finder) (critical_edges_le range trees off finder hB)).trans ?_)
  · rw [← Law.ex_add]
    refine Law.ex_mono _ fun F => Law.pr_le_add _ fun a wins => not_or_of_imp fun calm => ?_
    obtain ⟨t, lt, critical⟩ := exists_critical calm trees.pos.le short wins
    exact ⟨t, calm.few t lt, critical⟩
  · have hL := range.one_le
    have pos : 0 < min (card V : ℝ) (card G) := lt_min (Nat.cast_pos.2 card_pos) (Nat.cast_pos.2 card_pos)
    have vertices := div_le_div_of_nonneg_left (sq_nonneg (T : ℝ)) pos (min_le_left _ _)
    have labels := div_le_div_of_nonneg_left (sq_nonneg (T : ℝ)) pos (min_le_right _ _)
    have blocks : (S : ℝ) * T / card V ≤ S * T * B / card V :=
      div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) (Nat.one_le_cast.2 hB)) (Nat.cast_nonneg _)
    have logs : 1 + 2 ^ 8 * L + 2 ^ 11 * L ^ 2 ≤ 2 ^ 72 * L ^ 5 := by
      linarith [le_self_pow₀ hL (n := 5) (by omega), pow_le_pow_right₀ hL (show 2 ≤ 5 by omega)]
    have h₁ : (0 : ℝ) ≤ L * (S * T * B / card V) := by positivity
    have h₂ : (0 : ℝ) ≤ T ^ 2 / min (card V : ℝ) (card G) := by positivity
    rw [spongeStb]
    linear_combination (2 ^ 7 * L + 2 ^ 72 * L ^ 5 + 2 ^ 11 * L ^ 2) * vertices + 2 ^ 7 * L * labels + (1 + 2 ^ 11 * L ^ 2) * blocks +
      ((S : ℝ) * T * B / card V + T ^ 2 / min (card V : ℝ) (card G)) * logs + 2 ^ 8 * h₁ + h₂

end ShortCollisions.Sponge
