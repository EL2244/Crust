import WalkingOut.Oracle.Eve.Ideal.Answers
import WalkingOut.Oracle.Forest.Collisions

/-!
# One party's run on made-up answers (Section 10.5, for steps 2 and 3)

A run of `n` queries adds at most `2n` items to the notes, and depends only on the places of the tape that the notes
mention. The rest of the tape is still fresh, so a label that the run creates is unlikely to have been seen before.
-/

namespace WalkingOut.Oracle.Ideal
open Cryptography Finset Forest
variable {W : Forest} {α : Type} {b : Table W} {y y' : W.Config} {D : Notes W} {q : W.Query}
  {p : QueryAlg W.Query W.Answer α} {B m n : ℕ} {σ : ℝ}

/-! ## The notes grow slowly -/

theorem length_trace (few : p.AtMost n) : (trace b y p D).length ≤ n := by
  induction p generalizing D n with
  | ret => exact n.zero_le
  | ask q k ih =>
    obtain _ | n := n
    exacts [few.elim, Nat.succ_le_succ (ih _ (few _))]

/-- A count that each query raises by at most 2 grows by at most `2n`. -/
theorem count_idealRun_le (count : Notes W → ℕ) (step : ∀ D q, count (record b y D q) ≤ count D + 2)
    (few : p.AtMost n) : count (idealRun b y p D).2 ≤ count D + 2 * n := by
  induction p generalizing D n with
  | ret => exact Nat.le_add_right _ _
  | ask q k ih =>
    obtain _ | n := n
    exacts [few.elim, (ih _ (few _)).trans (by linarith [step D q])]

theorem card_seen_idealRun (few : p.AtMost n) : #(idealRun b y p D).2.seen ≤ #D.seen + 2 * n :=
  count_idealRun_le (#·.seen) (fun _ _ => card_seen_record) few

/-- A query adds at most its cell and the child of that cell. -/
theorem card_new_items_record : #(items y (record b y D q) \ items y D) ≤ 2 := by
  obtain c | _ := q
  · refine (card_le_card ?_).trans (card_le_two (a := .inl c) (b := .inr (child y c)))
    rintro (d | h) <;> simp <;> grind
  · have same {θ} : (record b y D (.inr θ)).entries = D.entries := by ext; simp
    simp [items, same]

/-- A run of `n` queries adds at most `2n` items. -/
theorem items_idealRun (few : p.AtMost n) :
    ∃ new : Finset (Item W), #new ≤ 2 * n ∧ items y (idealRun b y p D).2 ⊆ items y D ∪ new := by
  refine ⟨items y (idealRun b y p D).2 \ items y D, ?_, by simp⟩
  simpa using count_idealRun_le (D := D) (fun D' => #(items y D' \ items y D)) (fun D' q =>
    calc #(items y (record b y D' q) \ items y D)
      _ ≤ #(items y (record b y D' q) \ items y D') + #(items y D' \ items y D) :=
        (card_le_card (sdiff_triangle ..)).trans (card_union_le ..)
      _ ≤ #(items y D' \ items y D) + 2 := by grw [card_new_items_record, add_comm]) few

/-! ## A run reads only what its notes mention -/

theorem reads_idealRun {j : W.Cell × Bool} (read : Reads D j) : Reads (idealRun b y p D).2 j := by
  induction p generalizing D with
  | ret => exact read
  | ask q k ih => exact ih _ (reads_record read)

theorem idealRun_congr (same : ∀ j, Reads (idealRun b y p D).2 j → y' j = y j) :
    idealRun b y' p D = idealRun b y p D := by
  induction p generalizing D with
  | ret => rfl
  | ask q k ih =>
    have first (j) (read : Reads (record b y D q) j) : y' j = y j :=
      same j (reads_idealRun (p := k (idealAnswer b y D q)) read)
    rw [idealRun, idealAnswer_congr first, record_congr first]
    exact ih _ same

/-! ## A run rarely creates a label that was seen

Given that the party has read the values of `y₀`, its tape has the distribution `law (mix (Reads D) y₀)`. -/

/-- After a query, the places that are still unread are still uniform. -/
theorem law_unread (b : Table W) (D : Notes W) (q : W.Query) (y₀ : W.Config) :
    law (mix (Reads D) y₀) = (law (mix (Reads D) y₀)).bind fun y => law (mix (Reads (record b y D q)) y) :=
  (law_mix_bind_mix y₀ (fun y => Reads (record b y D q)) (fun _ _ => reads_record)
    fun _ _ => congrArg Reads (record_congr fun _ => mix_pos)).symm

/-- One query creates one of `m` given labels with probability at most `m σ`. -/
theorem pr_one_clash_le (sparse : W.Sparse B σ) (pos : 1 ≤ B) {Z : Finset W.Label} (room : #D.seen + #Z ≤ m)
    (y₀ : W.Config) : ((law (mix (Reads D) y₀)).pr fun y => Clash b y Z (D, q)) ≤ m * σ := by
  by_cases creates : ∃ c, q = .inl c ∧ IsNew b D c
  swap
  · exact (Law.pr_eq_zero _ fun _ ⟨c, asked, new, _⟩ => creates ⟨c, asked, new⟩).trans_le
      (mul_nonneg m.cast_nonneg sparse.nonneg)
  obtain ⟨c, rfl, new⟩ := creates
  refine (pr_fresh (P := Reads D) (j := (c, false)) new.unnoted y₀ (E := fun y => Clash b y Z (D, .inl c))
    (b := fun _ => m * σ) fun y => ?_).trans_eq (Law.ex_const _ _)
  calc _ = (unif (W.Value c)).pr fun v => W.childOf c v ∈ D.seen ∪ Z := Law.pr_congr _ fun v => by simp [Clash, new]
    _ ≤ #(D.seen ∪ Z) * sparse.weight c := sparse.pr_mem c _
    _ ≤ m * σ := by
      gcongr
      exacts [sparse.weight_nonneg c, (card_union_le _ _).trans room,
        sparse.weight_le pos (not_not.1 (not_or.1 new.free).2)]

/-- A run of `n` queries does so with probability at most `n m σ`, if there are never more than `m` labels to avoid. -/
theorem pr_clash_le (sparse : W.Sparse B σ) (pos : 1 ≤ B) (Z : Finset W.Label) (few : p.AtMost n)
    (room : #D.seen + 2 * n + #Z ≤ m) (y₀ : W.Config) :
    ((law (mix (Reads D) y₀)).pr fun y => ∃ e ∈ trace b y p D, Clash b y Z e) ≤ n * (m * σ) := by
  induction p generalizing D n y₀ with
  | ret => simpa [trace] using mul_nonneg n.cast_nonneg (mul_nonneg m.cast_nonneg sparse.nonneg)
  | ask q k ih =>
    obtain _ | n := n
    · exact few.elim
    have later : ((law (mix (Reads D) y₀)).pr fun y =>
        ∃ e ∈ trace b y (k (idealAnswer b y D q)) (record b y D q), Clash b y Z e) ≤ n * (m * σ) := by
      rw [law_unread b D q, Law.pr_bind]
      refine Law.ex_le_const _ fun y => le_trans ((unif W.Config).pr_mono fun z clash => ?_)
        (ih (idealAnswer b y D q) (D := record b y D q) (few _) (by grw [card_seen_record]; omega) y)
      have same (j) : Reads (record b y D q) j → mix (Reads (record b y D q)) y z j = y j := mix_pos
      simpa only [idealAnswer_congr same, record_congr same] using clash
    calc _ ≤ m * σ + n * (m * σ) := (Law.pr_le_add _ fun _ => (List.exists_mem_cons_iff ..).1).trans
          (add_le_add (pr_one_clash_le sparse pos (by omega) y₀) later)
      _ = (n + 1 : ℕ) * (m * σ) := by push_cast; ring

end WalkingOut.Oracle.Ideal
