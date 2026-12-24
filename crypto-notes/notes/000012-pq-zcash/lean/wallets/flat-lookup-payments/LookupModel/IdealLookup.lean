import LookupModel.HeightFoldRecord
/-! What is assumed of a lookup, and the ideal lookup that meets it. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.LookupSessions.Sy
open List LightReaderBox.Sys
variable {I R K V N : Type} [DecidableEq I] [DecidableEq V] [DecidableEq N] (Y : Sy I R K V N) (bs : List R) (ex : List I) (s : Srv I R V N)
/-- rows and mints served below tr are the chain's, in every field (more than their hash paths give); all else is free -/
structure Paths (tr : Nat) : Prop where
  get : ∀ n w r, s.get n w = some r → Y.ht r < tr → bs[w.1]? = some r
  ext : ∀ l, s.ext = some l → ∀ x ∈ l, Y.t x < tr → x ∈ ex
/-- F_LK on the chain: each round is void, or over with more than t hits, or the table on the needs -/
structure Exact : Prop where
  over : ∀ n T S t, s.look n T S t = .over → t < S.countP (Y.cont bs T · != [])
  out : ∀ n T S t f, s.look n T S t = .out f → ∀ q ∈ S, f q = Y.cont bs T q
  get : ∀ n w r, s.get n w = some r → bs[w.1]? = some r
  ext : ∀ l, s.ext = some l → l ⊆ ex
def Live : Prop := (∀ n T S t, s.look n T S t ≠ .void) ∧ (∀ n w, w.1 < bs.length → (s.get n w).isSome = true) ∧ s.ext.isSome = true
variable {Y bs ex s} {n tr : Nat} {T : Tab}
theorem again_out {Q} {look : Nat → Rep Q} {t f} (h : again look n t = some f) : ∃ t, look t = .out f := by
  induction n generalizing t with
  | zero => cases h
  | succ n ih => unfold again at h; split at h; cases h; exact ih h; next e => cases h; exact ⟨_, e⟩
theorem again_some {Q} {look : Nat → Rep Q} {t m} (v : ∀ t, look t ≠ .void) (o : ∀ t, look t = .over → t < m) (p : 0 < t) (l : m ≤ n + t) : (again look (n + 1) t).isSome = true := by
  induction n generalizing t with
  | zero => unfold again; split; exact (v _ ‹_›).elim; have := o _ ‹_›; omega; rfl
  | succ n ih => unfold again; split; exact (v _ ‹_›).elim; exact ih (by omega) (by omega); rfl
theorem mem_rowsT {y} : y ∈ Y.rowsT bs T ↔ bs[y.2]? = some y.1 ∧ T.1 ≤ Y.ht y.1 ∧ Y.ht y.1 < T.2 := by simp [rowsT, mem_zipIdx_iff_getElem?]
theorem wants_row {q w} (m : w ∈ Y.wants (T, q, Y.cont bs T q)) : ∃ r, (r, w.1) ∈ Y.rowsT bs T ∧ Y.fits r w.2 = true ∧
    ∀ v, q = .inr v → w.2 = .inr v ∧ (Y.filed r).contains v = true := by
  cases q with
  | inl q =>
    obtain ⟨p, m1, rfl⟩ := mem_map.1 m
    obtain ⟨y, u, m2⟩ := mem_flatMap.1 (mem_of_mem_drop (mem_of_mem_take (mem_filter.1 m1).1))
    obtain ⟨_, _, rfl⟩ := mem_map.1 m2; exact ⟨_, u, rfl, nofun⟩
  | inr v =>
    obtain ⟨p, m1, rfl⟩ := mem_map.1 m
    obtain ⟨y, e, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 m1)
    have f := find?_some e
    exact ⟨_, mem_reverse.1 (mem_of_find?_eq_some e), Bool.or_eq_true_iff.2 (.inr f), fun _ e => by cases e; exact ⟨rfl, f⟩⟩
theorem Exact.paths (E : Y.Exact bs ex s) : Y.Paths bs ex s tr := ⟨fun _ _ _ e _ => E.get _ _ _ e, fun _ e _ m _ => E.ext _ e m⟩
theorem more_some (L : Y.Law) {q l z} : Y.more (T, q, l) = some z ↔ ∃ p, q = .inl p ∧ l.length = Y.pg ∧ z = (T, p.1, p.2 + 1) := by
  cases q
  · simp only [more, L.on, Bool.not_false, Bool.true_and, beq_iff_eq, Option.ite_none_right_eq_some, Option.some.injEq, Sum.inl.injEq, exists_eq_left']
    exact and_congr_right fun _ => eq_comm
  · simp [more]
/-- the ideal box is exact under any voids, and live with none -/
theorem ideal_exact {vd vg} : Y.Exact bs ex (Y.ideal bs ex vd vg) := by
  refine ⟨fun n T S t e => ?_, fun n T S t f e => ?_, fun n w r e => ?_, fun l e => by cases e; exact Subset.refl _⟩ <;> simp only [ideal] at e
  · split at e; cases e; split at e; assumption; cases e
  · split at e; cases e; split at e <;> cases e; exact fun _ _ => rfl
  · split at e; cases e; exact e
theorem plc_le {T nm} : (Y.plc bs T nm).length ≤ (bs.zipIdx.flatMap (Y.ents ·.1)).length := by
  unfold plc rowsT
  induction bs.zipIdx with
  | nil => exact Nat.le_refl _
  | cons y l ih =>
    have := length_filter_le (Y.name y.1 · nm) (Y.ents y.1)
    rw [filter_cons]; split <;> simp only [flatMap_cons, length_append, length_map] <;> omega
theorem ideal_live : Live bs (Y.ideal bs ex) := ⟨fun _ _ _ _ => by simp only [ideal]; split; contradiction; split <;> nofun, fun _ _ l => by simp [ideal, l], rfl⟩
end LedgerRules.LookupSessions.Sy
