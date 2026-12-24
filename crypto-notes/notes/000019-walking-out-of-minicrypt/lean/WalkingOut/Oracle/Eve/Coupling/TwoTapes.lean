import WalkingOut.Oracle.Eve.Coupling.Apart
import WalkingOut.Oracle.Forest.Drops

/-!
# Merging two tapes into one configuration (Section 10.5, steps 3 and 4)

The party `S` has the tape `y S` and the notes `D S`, and the entries of the two are apart. Take the places that a party
has read from its tape, and all other places from a third, uniform tape `z`. The result fails to merge the entries only
if a node that nobody created has a label that was seen (a *hit*), or if there is a drop. Both are unlikely, since the
labels of those nodes and the correctness bits of the truncated entries come from `z`.
-/

noncomputable section
namespace WalkingOut.Oracle.Ideal
open Finset Forest
variable {W : Forest}

section
variable (b : Table W) (y : Bool → W.Config) (D : Bool → Notes W)

/-- The values that the two parties have read, and those of `z` elsewhere. -/
def merge (z : W.Config) : W.Config := mix (Reads (D false)) (y false) (mix (Reads (D true)) (y true) z)

/-- The merged configuration, with the restriction put in. -/
def merged (z : W.Config) : W.Config := patch b.U b.x₀ (merge y D z)

/-- The places that do not come from `z`. -/
def Settled (j : W.Cell × Bool) : Prop := Fixed b.U j.1 ∨ ∃ S, Reads (D S) j

/-- The truncated entries of both parties. -/
def Truncated (c : W.Cell) : Prop := ∃ S, c ∈ (D S).entries ∧ ¬(D S).tossed c

/-- The labels that either party has seen. -/
def seenByEither : Finset W.Label := (D false).seen ∪ (D true).seen

/-- There is a *drop*: a path of truncated entries loses more than `γ` bits on the way to a label that was seen. -/
def HasDrop (γ : ℕ) (x : W.Config) : Prop := ∃ h ∈ seenByEither D, FallsFrom (γ + 1) (Truncated D) x h 0

end

variable {b : Table W} {y : Bool → W.Config} {D : Bool → Notes W} {z : W.Config} {S S' : Bool} {c d : W.Cell}
  {j : W.Cell × Bool} {B N γ : ℕ} {σ : ℝ}

theorem merge_of_unread (unread : ∀ S, ¬Reads (D S) j) : merge y D z j = z j :=
  (mix_neg (unread _)).trans (mix_neg (unread _))

theorem seenByEither_eq (D : Bool → Notes W) (S : Bool) : seenByEither D = (D S).seen ∪ (D !S).seen := by
  cases S
  exacts [rfl, union_comm ..]

namespace TapesApart
variable (apart : TapesApart b y D)
include apart

/-! ## The parties read different places -/

theorem entry_of_reads (read : Reads (D S) j) : j.1 ∈ (D S).entries := by
  obtain ⟨c, _ | _⟩ := j
  exacts [read, (apart S).own.tossed c read]

theorem owner_eq (entry : c ∈ (D S).entries) (entry' : c ∈ (D S').entries) : S' = S :=
  (Bool.eq_or_eq_not S' S).resolve_right fun other => (apart S).cells c entry (other ▸ entry')

theorem reader_eq (read : Reads (D S) j) (read' : Reads (D S') j) : S' = S :=
  apart.owner_eq (apart.entry_of_reads read) (apart.entry_of_reads read')

theorem merge_of_reads (read : Reads (D S) j) (y' : Bool → W.Config) : merge y' D z j = y' S j := by
  cases S
  · exact mix_pos read
  · exact (mix_neg (P := Reads (D false)) fun both => nomatch apart.reader_eq read both).trans (mix_pos read)

theorem merged_of_reads (read : Reads (D S) j) : merged b y D z j = y S j :=
  (patch_free ((apart S).own.free _ (apart.entry_of_reads read)) j.2).trans (apart.merge_of_reads read y)

/-- The merged configuration is `z`, except at the settled places, where it does not depend on `z`. -/
theorem merged_eq_mix (z : W.Config) : merged b y D z = mix (Settled b D) (merged b y D W.blank) z := by
  funext j
  by_cases settled : Settled b D j
  · rw [mix_pos settled]
    obtain fixed | ⟨S, read⟩ := settled
    · exact (patch_fix fixed j.2).trans (patch_fix fixed j.2).symm
    · rw [apart.merged_of_reads read, apart.merged_of_reads read]
  · obtain ⟨free, unread⟩ := not_or.1 settled
    rw [mix_neg settled]
    exact (patch_free free j.2).trans (merge_of_unread (not_exists.1 unread))

/-! ## The two ways to fail -/

/-- Without a hit and without a drop, the merged configuration merges the entries. -/
theorem merges (no_hit : ¬Hits (Settled b D) ∅ (seenByEither D ∪ b.Z) (merged b y D z))
    (no_drop : ¬HasDrop D γ (merged b y D z)) (S : Bool) :
    Merges b.U b.Z (merged b y D z) (Truncated D) γ (y S) (y !S) (D S) (D !S) := by
  have serves (S : Bool) : Matches (merged b y D z) (Truncated D) γ (y S) (D S) :=
    { reads := fun _ => apart.merged_of_reads
      truncated := fun _ entry untossed => ⟨S, entry, untossed⟩
      noDrop := fun h seen drop => no_drop ⟨h, by simp [seenByEither_eq D S, seen], drop⟩ }
  refine ⟨serves S, serves (!S), fun c free node seen => ?_⟩
  rw [← union_assoc, ← seenByEither_eq] at seen
  have settled : Settled b D (c, false) :=
    by_contra fun fresh => no_hit ⟨c, fresh, not_not.1 (not_or.1 free).2, node, seen⟩
  obtain ⟨S', entry⟩ := settled.resolve_left free
  obtain rfl | rfl := Bool.eq_or_eq_not S' S
  exacts [.inl entry, .inr entry]

/-- **Step (4), the chance of a drop.** Nobody has read the correctness bit of a truncated entry. -/
theorem pr_drop_le (γ : ℕ) :
    ((unif W.Config).pr fun z => HasDrop D γ (merged b y D z)) ≤ #(seenByEither D) * (1 / 2 ^ (γ + 1)) := by
  have fresh : ∀ c, Truncated D c → ¬Settled b D (c, true) := by
    rintro c ⟨S, entry, untossed⟩ (fixed | ⟨S', tossed⟩)
    · exact (apart S).own.free c entry fixed
    · exact untossed (apart.owner_eq entry (apart.entry_of_reads tossed) ▸ tossed)
  have distinct (x : W.Config) : ∀ c d, Truncated D c → Truncated D d →
      child (merged b y D x) c = child (merged b y D x) d → c = d := by
    rintro c d ⟨S, entry, -⟩ ⟨S', entry', -⟩ same
    rw [child_congr (apart.merged_of_reads (j := (c, false)) entry),
      child_congr (apart.merged_of_reads (j := (d, false)) entry')] at same
    obtain rfl | rfl := Bool.eq_or_eq_not S' S
    exacts [(apart _).own.distinct c entry d entry' same, absurd same ((apart S).labels c entry d entry')]
  refine Law.pr_exists_mem_le_card_mul _ _ fun h _ => ?_
  simpa only [← apart.merged_eq_mix, pow_zero] using drops_are_rare (Settled b D) (merged b y D W.blank) (Truncated D)
    (fun _ ⟨S, entry, _⟩ => .inr ⟨S, entry⟩) fresh (distinct _) (γ + 1) h 0

/-- **Steps (3) and (4).** If each party has seen at most `2N` labels, merging is likely to succeed. The first term
bounds the chance of a hit, and the second that of a drop. -/
theorem merging_succeeds (sparse : W.Sparse B σ) (few : ∀ S, #(D S).seen ≤ 2 * N) (γ : ℕ) :
    ((unif W.Config).pr fun z => ¬∀ S, Merges b.U b.Z (merged b y D z) (Truncated D) γ (y S) (y !S) (D S) (D !S)) ≤
      (4 * N + 2 * #b.U) * σ + 2 * N / 2 ^ γ := by
  have seen : #(seenByEither D) ≤ 4 * N := (card_union_le _ _).trans (by linarith [few false, few true])
  have old : #(seenByEither D ∪ b.Z) ≤ 4 * N + 2 * #b.U := (card_union_le _ _).trans (add_le_add seen (card_Z b))
  have hit := pr_hits_le sparse (Settled b D) (merged b y D W.blank) (S := ∅) (by simp) (seenByEither D ∪ b.Z)
  simp only [← apart.merged_eq_mix] at hit
  calc _ ≤ #(seenByEither D ∪ b.Z) * σ + #(seenByEither D) * (1 / 2 ^ (γ + 1)) :=
        (Law.pr_le_add _ fun z fails => or_iff_not_and_not.2 fun ⟨no_hit, no_drop⟩ =>
          fails (apart.merges no_hit no_drop)).trans (add_le_add hit (apart.pr_drop_le γ))
    _ ≤ (4 * N + 2 * #b.U : ℕ) * σ + (4 * N : ℕ) * (1 / 2 ^ (γ + 1)) := by gcongr; exact sparse.nonneg
    _ = (4 * N + 2 * #b.U) * σ + 2 * N / 2 ^ γ := by push_cast; ring

end TapesApart
end WalkingOut.Oracle.Ideal
