import Mathlib

/-!
# Two ways to list the gates (Definition 9.3)

A gate of the cipher is given by a round and an S-box. The S-boxes `box 0, box 1, …` form a pipeline, and the others are
padding. An execution of the pipeline visits its S-boxes in consecutive rounds, and a padding gate is an execution by itself.
The cipher lists its gates by round, and the analysis lists them by the time at which their execution starts.
-/

noncomputable section
namespace SpnFromLpn.Belt
open List

variable {b ℓ : ℕ} {box : Fin ℓ → Fin b} {a : ℕ × Fin b}

/-- The number of rounds that an execution takes to reach an S-box. -/
def delay (box : Fin ℓ → Fin b) : Fin b → ℕ := Function.extend box Fin.val 0

theorem delay_box (inj : Function.Injective box) (i : Fin ℓ) : delay box (box i) = i := inj.extend_apply ..

theorem delay_padding {x : Fin b} (h : ¬∃ i, box i = x) : delay box x = 0 := Function.extend_apply' _ _ _ h

/-- The round in which the execution of a gate starts. This may be before the cipher does. -/
def start (box : Fin ℓ → Fin b) (a : ℕ × Fin b) : ℤ := a.1 - delay box a.2

/-- The gates of `R` rounds. -/
def byRound (b R : ℕ) : List (ℕ × Fin b) := range R ×ˢ finRange b

/-- The S-boxes outside the pipeline. -/
def paddingBoxes (box : Fin ℓ → Fin b) : List (Fin b) := (finRange b).filter fun x => ¬∃ i, box i = x

/-- The gates of the executions that start in the round `τ`. -/
def startingAt (box : Fin ℓ → Fin b) (τ : ℕ) : List (ℕ × Fin b) :=
  (paddingBoxes box).map (Prod.mk τ) ++ (finRange ℓ).map fun i : Fin ℓ => (τ + i, box i)

/-- The gates of `R` rounds again. The executions that start in the first `T` rounds now come one after another. -/
def byStart (box : Fin ℓ → Fin b) (T R : ℕ) : List (ℕ × Fin b) :=
  (byRound b R).filter (start box · < 0) ++ (range T).flatMap (startingAt box) ++ (byRound b R).filter (T ≤ start box ·)

theorem mem_byRound {R : ℕ} : a ∈ byRound b R ↔ a.1 < R := by
  cases a
  simp [byRound]

theorem length_byRound (b R : ℕ) : (byRound b R).length = R * b := by simp [byRound, length_product]

theorem mem_paddingBoxes {x : Fin b} : x ∈ paddingBoxes box ↔ ¬∃ i, box i = x := by simp [paddingBoxes]

theorem mem_startingAt (inj : Function.Injective box) {τ : ℕ} : a ∈ startingAt box τ ↔ start box a = τ := by
  simp only [startingAt, mem_append, mem_map, mem_paddingBoxes, mem_finRange, true_and, start]
  constructor
  · rintro (⟨x, hx, rfl⟩ | ⟨i, rfl⟩)
    · simp [delay_padding hx]
    · simp [delay_box inj]
  · intro h
    by_cases hx : ∃ i, box i = a.2
    · obtain ⟨i, hi⟩ := hx
      rw [← hi, delay_box inj] at h
      exact .inr ⟨i, Prod.ext (show τ + i = a.1 by omega) hi⟩
    · rw [delay_padding hx] at h
      exact .inl ⟨a.2, hx, Prod.ext (show τ = a.1 by omega) rfl⟩

/-- `a` is another gate than `a'`, in the same round or an earlier one. -/
def NoLater (a a' : ℕ × Fin b) : Prop := a.1 ≤ a'.1 ∧ a ≠ a'

theorem pairwise_noLater {l : List (Fin b)} (h : l.Nodup) (τ : ℕ) : (l.map (Prod.mk τ)).Pairwise NoLater :=
  pairwise_map.2 (h.imp fun ne => ⟨le_rfl, fun eq => ne (congrArg Prod.snd eq)⟩)

theorem noLater_of_lt {a' : ℕ × Fin b} (h : a.1 < a'.1) : NoLater a a' := ⟨h.le, fun eq => h.ne (congrArg Prod.fst eq)⟩

theorem byRound_sorted (b R : ℕ) : (byRound b R).Pairwise NoLater :=
  pairwise_flatMap.2 ⟨fun τ _ => pairwise_noLater (nodup_finRange b) τ,
    pairwise_lt_range.imp fun lt => forall_mem_map.2 fun _ _ => forall_mem_map.2 fun _ _ => by exact noLater_of_lt lt⟩

theorem startingAt_sorted (box : Fin ℓ → Fin b) (τ : ℕ) : (startingAt box τ).Pairwise NoLater := by
  refine pairwise_append.2 ⟨pairwise_noLater (Pairwise.filter _ (nodup_finRange b)) τ, ?_, ?_⟩
  · exact pairwise_iff_getElem.2 fun i j _ _ lt => noLater_of_lt (by simpa using lt)
  · exact forall_mem_map.2 fun x hx => forall_mem_map.2 fun i _ =>
      ⟨Nat.le_add_right .., fun eq => mem_paddingBoxes.1 hx ⟨i, (congrArg Prod.snd eq).symm⟩⟩

theorem byStart_sorted (inj : Function.Injective box) (T R : ℕ) :
    (byStart box T R).Pairwise fun a a' => start box a < start box a' ∨ NoLater a a' := by
  simp only [byStart, pairwise_append, pairwise_flatMap, mem_append, mem_flatMap, mem_range, mem_startingAt inj, mem_filter,
    decide_eq_true_eq]
  refine ⟨⟨((byRound_sorted b R).filter _).imp .inr, ⟨fun τ _ => (startingAt_sorted box τ).imp .inr, ?_⟩, ?_⟩,
    ((byRound_sorted b R).filter _).imp .inr, ?_⟩
  · exact pairwise_lt_range.imp fun _ _ _ _ _ => .inl (by omega)
  · exact fun _ ⟨_, _⟩ _ ⟨_, _, _⟩ => .inl (by omega)
  · rintro _ (⟨_, _⟩ | ⟨_, _, _⟩) _ ⟨_, _⟩ <;> exact .inl (by omega)

/-- The two lists hold the same gates, if there is time to finish the executions. -/
theorem byRound_perm_byStart (inj : Function.Injective box) {T R : ℕ} (time : T + ℓ ≤ R) :
    (byRound b R).Perm (byStart box T R) := by
  refine (perm_ext_iff_of_nodup ((byRound_sorted b R).imp And.right)
    ((byStart_sorted inj T R).imp (by rintro a _ h rfl; simp [NoLater] at h))).2 fun a => ?_
  have short : delay box a.2 ≤ ℓ := by
    by_cases h : ∃ i, box i = a.2
    · obtain ⟨i, hi⟩ := h
      rw [← hi, delay_box inj]
      exact i.2.le
    · simp [delay_padding h]
  have : start box a = a.1 - delay box a.2 := rfl
  simp only [byStart, mem_append, mem_flatMap, mem_range, mem_startingAt inj, mem_filter, decide_eq_true_eq, mem_byRound]
  have middle : (∃ τ, τ < T ∧ start box a = (τ : ℕ)) ↔ 0 ≤ start box a ∧ start box a < T :=
    ⟨fun ⟨_, _, _⟩ => by omega, fun _ => ⟨(start box a).toNat, by omega, by omega⟩⟩
  rw [middle]
  omega

end SpnFromLpn.Belt
