import Garbling.Blind.Decoupling.Frequent

/-!
# How the published answers can lead a continuation to a hidden view

On the true table a continuation is independent of a hidden view. On the table that is overwritten with the published
answers it is not. If it then meets the view although it would not have before, it has taken one of three detours, which
play the part of the events (ii) and (iii) in the proof of Lemma A.20(c). Two of them are plainly rare, and the third is
bounded in `OffTrack`.
-/

noncomputable section
namespace Garbling.Blind.Crowd.Continuation
open Classical

variable {K : Crowd} (C : K.Continuation) (c : Fin K.d × Fin K.d)

/-- The continuation meets a third view, and with that view's answers it meets a fourth. -/
def Double (ω : K.Sample) : Prop :=
  ∃ k l, (k ≠ l ∧ Foreign c k ∧ Foreign c l) ∧ Meets (C.made c ω) (C.X (ω.1 k)) ∧
    Meets (C.run (K.watch ω) c ((K.list (ω.1 k)).overlay ω.2)) (C.X (ω.1 l))

/-- The continuation meets one of the few third views that are not hidden. -/
def Stray (ω : K.Sample) : Prop := ∃ k, (Foreign c k ∧ ∀ p g, k ≠ K.hidden p g) ∧ Meets (C.made c ω) (C.X (ω.1 k))

/-- The view lists the query, and it is not published. -/
def Unpublished (R : K.Record) (w : K.View) (q : Query) : Prop := q ∈ K.list w ∧ q ∉ R.pub

/-- The continuation meets the list of the seat `k` outside `Z`, and the published answers lead it to an unpublished
entry of that list. -/
def OffTrack (R : K.Record) (Z : Query → Prop) (k : K.Seat) (ω : K.Sample) : Prop :=
  Meets (C.made c ω) (fun q => q ∈ K.list (ω.1 k) ∧ ¬Z q) ∧
    Meets (C.run (K.watch ω) c (R.pub.overlay ω.2)) (Unpublished R (ω.1 k))

variable {C c} {t : ℕ} {ω : K.Sample}

/-- Two different runs share a query on which their tables differ, and which only third views list. -/
theorem exists_fork {H H' : Table} (ne : C.run (K.watch ω) c H' ≠ C.run (K.watch ω) c H) :
    ∃ q ∈ C.run (K.watch ω) c H, q ∈ C.run (K.watch ω) c H' ∧ H' q ≠ H q ∧
      ∀ k, q ∈ K.list (ω.1 k) → Foreign c k := by
  by_contra none
  refine ne (C.agree _ _ _ _ fun q mem mem' a b => by_contra fun differ => none ⟨q, mem, mem', differ, fun k hk => ?_⟩)
  constructor <;> rintro rfl
  exacts [a hk, b hk]

/-- A published answer that is not the table's comes from a list. -/
theorem listed_of_changed {q : Query} (h : (K.record t ω).pub.overlay ω.2 q ≠ ω.2 q) : ∃ k, q ∈ K.list (ω.1 k) := by
  by_contra none
  rw [overlay_record, merged_of_unlisted fun a ⟨k, hk⟩ => none ⟨k, Finmap.mem_of_lookup_eq_some hk⟩] at h
  simp at h

/-- **Lemma A.20(a).** A continuation that meets no third view does not notice the published answers. -/
theorem run_overlay_eq (h : ¬C.Contact c ω) : C.run (K.watch ω) c ((K.record t ω).pub.overlay ω.2) = C.made c ω := by
  by_contra ne
  obtain ⟨q, mem, -, differ, foreign⟩ := exists_fork ne
  obtain ⟨k, hk⟩ := listed_of_changed differ
  exact h ⟨k, foreign k hk, q, mem, C.listed _ _ hk⟩

/-- Suppose that, with the published answers, a continuation avoids `Z` and meets the view in the seat `l`, which it
does not meet on the true table. Then it has taken one of the three detours. -/
theorem detour {Z : Query → Prop} {l : K.Seat} (foreign_l : Foreign c l)
    (kept : ¬Meets (C.run (K.watch ω) c ((K.record t ω).pub.overlay ω.2)) Z)
    (after : Meets (C.run (K.watch ω) c ((K.record t ω).pub.overlay ω.2)) (C.X (ω.1 l)))
    (before : ¬Meets (C.made c ω) (C.X (ω.1 l))) :
    C.Double c ω ∨ C.Stray c ω ∨ ∃ j : Party × Fin K.G, C.OffTrack c (K.record t ω) Z (K.hidden j.1 j.2) ω := by
  -- The run has changed, at an entry of some third view `k`.
  obtain ⟨q, mem, mem', differ, foreign⟩ := exists_fork (C := C) (c := c) (ω := ω) (H := ω.2)
    (H' := (K.record t ω).pub.overlay ω.2) fun e => before (by rwa [e] at after)
  obtain ⟨k, hk⟩ := listed_of_changed differ
  have meets : Meets (C.made c ω) (C.X (ω.1 k)) := ⟨q, mem, C.listed _ _ hk⟩
  by_cases hidden : ∀ p g, k ≠ K.hidden p g
  · exact .inr (.inl ⟨k, ⟨foreign k hk, hidden⟩, meets⟩)
  -- Compare it with the run that has all the answers of `k`, and no others.
  by_cases same :
      C.run (K.watch ω) c ((K.record t ω).pub.overlay ω.2) = C.run (K.watch ω) c ((K.list (ω.1 k)).overlay ω.2)
  · exact .inl ⟨k, l, ⟨fun e => before (e ▸ meets), foreign k hk, foreign_l⟩, meets, same ▸ after⟩
  obtain ⟨q', made, made', differ', foreign'⟩ := exists_fork same
  by_cases fourth : ∃ j, k ≠ j ∧ q' ∈ K.list (ω.1 j)
  · obtain ⟨j, ne, hj⟩ := fourth
    exact .inl ⟨k, j, ⟨ne, foreign k hk, foreign' j hj⟩, meets, q', made, C.listed _ _ hj⟩
  have only {j : K.Seat} (hj : q' ∈ K.list (ω.1 j)) : k = j := by_contra fun ne => fourth ⟨j, ne, hj⟩
  have listed : q' ∈ K.list (ω.1 k) := by_contra fun h => by
    rw [Entries.overlay_of_notMem h] at differ'
    obtain ⟨j, hj⟩ := listed_of_changed differ'
    exact h (only hj ▸ hj)
  have unpublished : q' ∉ (K.record t ω).pub := fun h => by
    obtain ⟨j, hj⟩ := lists_merged (ω := ω) ⟨k, Entries.lookup_eq_overlay listed ω.2⟩
    obtain rfl := only (Finmap.mem_of_lookup_eq_some hj)
    exact differ' (by rw [overlay_record, ite_eq_left h, Entries.overlay_of_lookup hj])
  obtain ⟨p, g, rfl⟩ : ∃ p g, k = K.hidden p g := by simpa only [not_forall, ne_eq, not_not] using hidden
  exact .inr (.inr ⟨(p, g), ⟨q, mem, hk, fun z => kept ⟨q, mem', z⟩⟩, q', made', listed, unpublished⟩)

variable (C c)

/-- Two contacts are needed, and the second view is independent of the first contact. -/
theorem pr_double_le : K.sample.pr (C.Double c) ≤ C.contact ^ 2 := by
  have nonneg : 0 ≤ C.n * C.ε := mul_nonneg (Nat.cast_nonneg _) C.sparse.nonneg
  rw [Law.pr_prod']
  refine Law.ex_le_const _ fun H => (Law.pr_exists_le_card_mul_const _ fun k =>
    Law.pr_exists_le_card_mul_const (p := C.n * C.ε * (C.n * C.ε)) _ fun l => ?_).trans
      (by rw [card_seat, contact]; linarith)
  by_cases h : k ≠ l ∧ Foreign c k ∧ Foreign c l
  · have third := C.sparse.pr_and_meets_le k (E := fun _ => True) (A := fun v => C.made c (v, H))
      (fun _ => C.small _ _ _) (fun _ _ => Iff.rfl) fun v w _ => run_update h.2.1 v w H H
    simp only [true_and, Law.pr_true, one_mul] at third
    refine (Law.pr_mono _ fun _ => And.right).trans (le_trans ?_ (mul_le_mul_of_nonneg_right third nonneg))
    refine C.sparse.pr_and_meets_le l (A := fun v => C.run (K.watch (v, H)) c ((K.list (v k)).overlay H))
      (fun _ => C.small _ _ _) (fun v w => ?_) fun v w _ => ?_ <;>
      simp only [made, run_update h.2.2, Function.update_of_ne h.1]
  · exact (Law.pr_eq_zero _ fun _ e => h e.1).trans_le (mul_nonneg nonneg nonneg)

/-- Almost all seats are hidden, so a contact with another seat is much rarer than a contact. -/
theorem pr_stray_le : K.sample.pr (C.Stray c) ≤ 2 * (K.d + K.M) * (C.n * C.ε) := by
  let S := Finset.univ.filter fun k => Foreign c k ∧ ∀ p g, k ≠ K.hidden p g
  have few : S.card ≤ 2 * (K.d + K.M) := by
    refine (Finset.card_le_card (t := Finset.univ.image fun k : Party × (Fin K.d ⊕ Fin K.M) => (k.1, k.2.map id .inr))
      fun k hk => ?_).trans (Finset.card_image_le.trans (by simp [card_party]))
    rcases k with ⟨p, i | g | u⟩
    · exact Finset.mem_image.2 ⟨(p, .inl i), Finset.mem_univ _, rfl⟩
    · exact absurd rfl ((Finset.mem_filter.1 hk).2.2 p g)
    · exact Finset.mem_image.2 ⟨(p, .inr u), Finset.mem_univ _, rfl⟩
  rw [Law.pr_prod']
  refine Law.ex_le_const _ fun H => ?_
  have rare := C.sparse.pr_exists_meets_le S (A := fun v => C.made c (v, H)) (fun _ => C.small _ _ _)
    fun _ h v w => run_update (Finset.mem_filter.1 h).2.1 v w H H
  refine le_trans (Law.pr_mono _ ?_)
    (rare.trans (mul_le_mul_of_nonneg_right (mod_cast few) (mul_nonneg (Nat.cast_nonneg _) C.sparse.nonneg)))
  exact fun v ⟨k, hk, meets⟩ => ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩, meets⟩

end Garbling.Blind.Crowd.Continuation
