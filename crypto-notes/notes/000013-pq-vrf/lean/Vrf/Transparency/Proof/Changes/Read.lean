import Vrf.Transparency.Statement.Extract
import Vrf.Transparency.Proof.Histories.Early
import Common.Hops.Proof.LawVia
/-! # The tree read from its root, and the directory read from the tree -/
noncomputable section
namespace Vrf.Transparency.Extract
open Classical Common Merkle
variable {X U Pk Y D N : Type} {C C' : Point Pk Y D N → Option N} {zero : N} {π : Path Y D N} {l : List (Point Pk Y D N × N)}
  {T : N → Prop}
variable (C zero π) in
/-- The client's climb gives `v` on the table `C`. -/
def Climbs : List ((Y → Bool) × N) → N → Prop
  | [], v => match π.leaf, π.other with
    | some d, _ => ∃ w, C (.wrap d) = some w ∧ C (.leaf π.y w) = some v | none, some o => C (.leaf o.1 o.2) = some v
    | none, none => v = zero
  | (b, s) :: l, v => ∃ r, Climbs l r ∧ C (if b π.y then .node s r else .node r s) = some v
theorem Climbs.mono (e : ∀ a v, C a = some v → C' a = some v) : ∀ {l v}, Climbs C zero π l v → Climbs C' zero π l v
  | [], v, h => by
    unfold Climbs at h ⊢; split at h
    · exact h.imp fun _ h => ⟨e _ _ h.1, e _ _ h.2⟩
    · exact e _ _ h
    · exact h
  | _ :: _, _, ⟨r, h, q⟩ => ⟨r, h.mono e, e _ _ q⟩
def kids : Point Pk Y D N → List N | .wrap _ => [] | .leaf _ w => [w] | .node a b => [a, b] | .root _ h => [h]
variable (C l zero T) in
/-- The listed points do not clash, and each point of the table whose hash is a target is listed. -/
structure Fair : Prop where
  inj : ∀ e ∈ l, ∀ e' ∈ l, e.2 = e'.2 → e.1 = e'.1
  nz : ∀ e ∈ l, e.2 ≠ zero
  early : ∀ a v, C a = some v → T v → (a, v) ∈ l
  kids : ∀ e ∈ l, ∀ v ∈ kids e.1, T v
theorem pre_mem {v a} (h : pre l v = some a) : (a, v) ∈ l := by
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h
  have : e.2 = v := by simpa using List.find?_some he
  exact this ▸ List.mem_of_find?_eq_some he
variable (f : Fair C zero l T)
include f
theorem Fair.pre {a v} (h : C a = some v) (t : T v) : pre l v = some a ∧ ∀ w ∈ Extract.kids a, T w := by
  have m := f.early a v h t
  refine ⟨?_, f.kids _ m⟩
  rcases q : Extract.pre l v with _ | b
  · simp only [Extract.pre, Option.map_eq_none_iff, List.find?_eq_none] at q
    simpa using q _ m
  · exact congrArg some (f.inj _ (pre_mem q) _ m rfl)
theorem Fair.bottom (o : π.leaf = none → ∀ o ∈ π.other, o.1 ≠ π.y) {v} (h : Climbs C zero π [] v) (t : T v) :
    leafAt l π.y v = π.leaf ∧ ∀ s s', Extract.pre l v ≠ some (.node s s') := by
  unfold Climbs at h; split at h <;> rename_i q
  · obtain ⟨w, a, b⟩ := h
    have := f.pre b t
    simp [leafAt, this.1, (f.pre a (this.2 w (.head _))).1, q]
  · rename_i q'
    simp [leafAt, (f.pre h t).1, q', o q' _ q]
  · rename_i q'
    rcases r : Extract.pre l v with _ | b
    · simp [leafAt, r, q']
    · exact absurd h (f.nz _ (pre_mem r))
theorem Fair.below (o : π.leaf = none → ∀ o ∈ π.other, o.1 ≠ π.y) (bs : List (Y → Bool)) (s : List N) {v}
    (h : Climbs C zero π (bs.zip s) v) (t : T v) : below l π.y bs v = π.leaf := by
  induction bs generalizing s v with
  | nil => exact (f.bottom o h t).1
  | cons b bs ih =>
    cases s with
    | nil =>
      have := f.bottom o h t
      unfold Extract.below; split
      · exact absurd ‹_› (this.2 _ _)
      · exact this.1
    | cons a s =>
      obtain ⟨r, h, q⟩ := h
      have := f.pre q t
      unfold Extract.below; rw [this.1]
      cases e : b π.y <;> simp only [e, if_true, if_false, Bool.false_eq_true] at this ⊢ <;> exact ih s h (this.2 r (by simp [Extract.kids]))
omit f
theorem below_listed {y d} (bs : List (Y → Bool)) {v} (h : below l y bs v = some d) : ∃ w v, (Point.leaf y w, v) ∈ l := by
  have la {v} (h : leafAt l y v = some d) : ∃ w v, (Point.leaf y w, v) ∈ l := by
    unfold leafAt at h; split at h <;> rename_i q
    · split at h
      · subst_vars; exact ⟨_, _, pre_mem q⟩
      · cases h
    · cases h
  induction bs generalizing v with
  | nil => exact la h
  | cons b bs ih => unfold below at h; split at h; exacts [ih h, la h]
theorem find_eq_some {β : Type} {l : List (β × D)} {y : β} {o : Option D} (a : ∀ d, (y, d) ∈ l → o = some d)
    (b : ∀ d, o = some d → (y, d) ∈ l) : find l y = o := by
  rcases q : find l y with _ | e
  · cases o with
    | none => rfl
    | some d => simpa using List.find?_eq_none.1 (Option.map_eq_none_iff.1 q) _ (b d rfl)
  · obtain ⟨e, r, rfl⟩ := Option.map_eq_some_iff.1 q
    obtain rfl : e.1 = y := by simpa using List.find?_some r
    exact (a _ (List.mem_of_find?_eq_some r)).symm
theorem mem_leaves {bits root pk h} (r : pre l root = some (.root pk h)) {y d} : (y, d) ∈ leaves l bits root ↔ below l y bits h = some d := by
  simp only [leaves, r, List.mem_filterMap]
  refine ⟨fun ⟨e, _, q⟩ => ?_, fun q => let ⟨w, v, m⟩ := below_listed _ q; ⟨_, m, by simp [q]⟩⟩
  split at q
  · obtain ⟨_, q, e⟩ := Option.map_eq_some_iff.1 q; cases e; exact q
  · cases q
theorem leaves_length (bits root) : (leaves l bits root).length ≤ l.length := by
  unfold leaves; split
  · exact List.length_filterMap_le ..
  · exact zero_le
theorem mem_directory {inv : Y → U} {known : U → List X} {bits} {s : Seen X U Pk Y D N} {root x d} :
    (x, d) ∈ directory inv known bits s root ↔ ∃ y, (y, d) ∈ leaves s.points bits root ∧ (x ∈ known (inv y) ∨ (x, inv y) ∈ s.names) := by
  simp only [directory, List.mem_flatMap, List.mem_map, List.mem_append, List.mem_filter, decide_eq_true_eq, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨y, _, m, _, q, rfl, rfl⟩
    exact ⟨y, m, q.imp id fun ⟨_, _, ⟨m, e⟩, e'⟩ => e ▸ e' ▸ m⟩
  · rintro ⟨y, m, q⟩
    exact ⟨y, d, m, x, q.imp id fun m => ⟨_, _, ⟨m, rfl⟩, rfl⟩, rfl, rfl⟩
theorem same_client_proof : SameClient := by
  intro Pk Y D N T root pk π
  have seq {α β : Type} (p : Prog _ (fun _ => N) α) (f : α → Prog _ _ β) (a) (h : fixed (fun a => T.hash a) p = .pure a) :
      fixed (fun a => T.hash a) (p >>= f) = fixed (fun a => T.hash a) (f a) := by
    rw [Hop.fixed_bind, h, PMF.pure_bind]
  have cl (l) : fixed (fun a => T.hash a) (climb T.zero π l) = .pure (T.climb π l).1 := by
    induction l with
    | nil => unfold climb Tree.climb Tree.bottom; split <;> simp only [*] <;> rfl
    | cons a l ih => exact seq _ _ _ ih
  exact seq _ _ _ (seq _ _ _ (cl _))
theorem climb_calls (l) : Law.Calls (fun _ => true) (climb (Pk := Pk) zero π l) (l.length + 2) := by
  induction l with
  | nil =>
    unfold climb; split
    · exact Hop.calls_add (n := 1) (m := 1) (Hop.calls_one _) fun _ => Hop.calls_one _
    · exact Hop.calls_call _ (by simp)
    · trivial
  | cons a l ih => exact Hop.calls_le ih (fun _ => Hop.calls_one _) (by simp)
theorem accepts_calls (bits root) (pk : Pk) : Law.Calls (fun _ => true) (accepts zero π bits root pk) (bits.length + 3) :=
  Hop.calls_le (m := 0) (Hop.calls_add (climb_calls _) fun _ => Hop.calls_one _) (fun _ => trivial) (by simp)
end Vrf.Transparency.Extract
