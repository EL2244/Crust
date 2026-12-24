import FunctionInversion.Verifier.Rounds

/-!
# The round's segment has small overlap

Lemma 8.2. The points that belong to exactly one history form disjoint sets, so on average a segment has at most `t / m`
points in each. Once the round's segment has been queried, its free points are points of this kind for the next location
on its run.
-/

noncomputable section
namespace FunctionInversion
open Finset

variable [Parameters] [Setting] {m : ℕ} (Z : List Round) (f : U → Y)

/-- The points in the history of `e a` and in no other history. -/
def ownPoints (e : Fin (m + 1) → Location) (a : Fin (m + 1)) : Finset U := {x | ∀ b, x ∈ history (e b) f ↔ b = a}

/-- The expected number of times that the segments of the configuration query one of these points, on a uniform
extension. This is the sum over `b` of the paper's `λ a b`. -/
def ownHits (e : Fin (m + 1) → Location) (a : Fin (m + 1)) : ℝ :=
  given (known Z e) (fun g => ∑ b, (#(ownPoints f e a ∩ (throughSegment (e b) g \ history (e b) g)) : ℝ)) f

theorem mem_ownPoints {e : Fin (m + 1) → Location} {a : Fin (m + 1)} {x : U} :
    x ∈ ownPoints f e a ↔ ∀ b, x ∈ history (e b) f ↔ b = a := by
  simp only [ownPoints, mem_filter, mem_univ, true_and]

/-- The own points of different locations are disjoint. -/
theorem sum_card_ownPoints (e : Fin (m + 1) → Location) (A : Finset U) : ∑ a, #(ownPoints f e a ∩ A) ≤ #A := by
  rw [← card_biUnion]
  · exact card_le_card (biUnion_subset.2 fun _ _ => inter_subset_right)
  · refine fun a _ b _ ne => disjoint_left.2 fun x ha hb => ne ?_
    rw [mem_inter, mem_ownPoints] at ha hb
    exact (hb.1 a).1 ((ha.1 a).2 rfl)

theorem ownHits_comp_perm (e : Fin (m + 1) → Location) (π : Equiv.Perm (Fin (m + 1))) (a : Fin (m + 1)) :
    ownHits Z f (e ∘ π) a = ownHits Z f e (π a) := by
  have own : ownPoints f (e ∘ π) a = ownPoints f e (π a) := Finset.ext fun x => by
    rw [mem_ownPoints, mem_ownPoints, π.surjective.forall (p := fun b => x ∈ history (e b) f ↔ b = π a)]
    simp
  simp only [ownHits, given, ← extend_revealed, revealed_comp_perm, own]
  exact Law.ex_congr _ fun g => Fintype.sum_equiv π _ _ fun _ => rfl

/-- The `m + 1` segments have `t` steps each, and by symmetry the round's location gets an average share of them. -/
theorem ex_ownHits_le : 𝐄 e : Fin (m + 1) → Location, ownHits Z f e 0 ≤ t := by
  rw [ex_own_location_eq _ (ownHits_comp_perm Z f)]
  refine Law.ex_le_const _ fun e => ?_
  simp only [ownHits, given]
  rw [Law.ex_comm]
  refine Law.ex_le_const _ fun g => ?_
  rw [ex_unif, sum_comm, div_le_iff₀' (Nat.cast_pos.2 Fintype.card_pos)]
  refine sum_le_mul le_rfl t_pos.le fun b _ => ?_
  rw [← Nat.cast_sum, Nat.cast_le]
  exact (sum_card_ownPoints f e _).trans (Tree.card_first_sdiff _ _ t _)

/-- The next location on the same run. After the last comes the first. -/
def Location.next (e : Location) : Location := (e.1, e.2 + 1)

theorem Location.next_bijective : Function.Bijective Location.next :=
  Function.bijective_id.prodMap (AddGroup.addRight_bijective (1 : Fin (2 * I)))

/-- Moving on adds the segment to the history, except at the last segment, which has only dummy steps. -/
theorem history_next (e : Location) : history e.next f = throughSegment e f ∨ throughSegment e f ⊆ history e f := by
  by_cases h : e.2.val + 1 < 2 * I
  · exact .inl (by simp only [history, throughSegment, Location.next, Fin.val_add_one_of_lt' h, Nat.succ_mul])
  · refine .inr ((Setting.depth _ _ f).trans (Tree.first_mono _ ?_ f))
    exact I_mul_t.ge.trans (Nat.mul_le_mul_right t (by omega))

/-- The points of the round's transcript are own points of the next location. -/
theorem overlap_le_ownHits (e₀ : Location) (extra : Fin m → Location) :
    overlap (revealed Z (Fin.cons e₀ extra) f) (Fin.cons e₀ extra) 0 f ≤
      ownHits Z f (Fin.cons e₀.next extra) 0 / m := by
  set e : Fin (m + 1) → Location := Fin.cons e₀ extra with he
  have transcript : σ (revealed Z e f) (e 0) f = throughSegment e₀ f \ known Z e f := σ_revealed Z e f
  simp only [overlap, ownHits, given, (σ_adaptive _ _).on_piecewise (Subset.refl _), Law.ex_div_const]
  refine div_le_div_of_nonneg_right (Law.ex_mono _ fun g => ?_) (Nat.cast_nonneg m)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (erase_subset 0 _) fun _ _ _ => Nat.cast_nonneg _)
  refine sum_le_sum fun b other => Nat.cast_le.2 (card_le_card fun x hx => ?_)
  obtain ⟨b, rfl⟩ := Fin.exists_succ_eq.2 (ne_of_mem_erase other)
  obtain ⟨mine, theirs⟩ := mem_inter.1 hx
  obtain ⟨inSegment, free⟩ := mem_sdiff.1 (transcript ▸ mine)
  have next := (history_next f e₀).resolve_right fun dummy => free (history_subset_known e 0 (dummy inSegment))
  -- Conditioning on the transcript gives the configuration of the next location.
  have same : known Z (Fin.cons e₀.next extra) f = knownWithSegment Z e f := by
    rw [he, known_cons, knownWithSegment_cons, next]
  have fixed := revealed_fixesHistory Z e f b.succ
  rw [fixed.σ_eq, mem_sdiff] at theirs
  rw [same, ← piecewise_known_σ, ← extend_revealed]
  refine mem_inter.2 ⟨(mem_ownPoints f).2 (Fin.cases ?_ fun c => ?_), mem_sdiff.2 ⟨theirs.1, mt (fixed _ ·) theirs.2⟩⟩
  · exact iff_of_true (by rwa [Fin.cons_zero, next]) rfl
  · exact iff_of_false (fun old => free (history_subset_known e c.succ old)) c.succ_ne_zero

/-- **Lemma 8.2.** Whatever the function and the earlier rounds are, the overlap of the round's transcript is rarely
large. -/
theorem overlap_small (many : m₀ ≤ m) :
    Pr[e : Fin (m + 1) → Location | β < overlap (revealed Z e f) e 0 f] ≤ 1 / (P : ℝ) ^ 7 := by
  have mean : 𝐄 e : Fin (m + 1) → Location, overlap (revealed Z e f) e 0 f ≤ t / m₀ :=
    calc _ ≤ 𝐄 e : Fin (m + 1) → Location, ownHits Z f e 0 / m := by
          rw [ex_locations_cons, ex_locations_cons]
          exact Law.ex_mono _ fun extra => (Law.ex_mono _ fun e₀ => overlap_le_ownHits Z f e₀ extra).trans_eq
            (ex_unif_comp (law_bijective Location.next_bijective) fun e₀ => ownHits Z f (Fin.cons e₀ extra) 0 / m)
      _ ≤ t / m₀ := by
          rw [Law.ex_div_const]
          exact div_le_div₀ t_pos.le (ex_ownHits_le Z f) m₀_pos (Nat.cast_le.2 many)
  have nonneg (e : Fin (m + 1) → Location) : 0 ≤ overlap (revealed Z e f) e 0 f :=
    Law.ex_nonneg _ _ fun _ => div_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [β]
  grw [Law.pr_gt_le _ nonneg (by positivity), mean]
  exact le_of_eq (by field_simp)

end FunctionInversion
