import WalletProgram.InvariantDefs
/-! The helpers keep the invariant, and what they emit meets Spec. -/
namespace LedgerRules.ConsentProgram
open LedgerRules.HostCore List
variable {E : Env} {T : E.I → Option (Ch E.sys)} {X : E.Pv} {c : Ctx E} {s : State E} {U : List E.I} (tr : Truth (S := E.sys) T)
theorem Ok.nil (i : Inv T X s U) {o} (h : ∀ x ∈ o, Spec T X c s.sig U x) : Ok T X c s.sig U (s, o) := ⟨i, rfl, h⟩
theorem nof {α} {p : α → Prop} : ∀ x ∈ [], p x := fun _ m => nomatch m
theorem one {α} {p : α → Prop} {a} (h : p a) : ∀ x ∈ [a], p x := fun _ m => mem_singleton.1 m ▸ h
theorem Ok.to {g g' r} (h : Ok T X c g U r) (e : g = g') : Ok T X c g' U r := e ▸ h
theorem Ok.upd (i : Inv T X s U) {q o} (m : Has X s.sig q) (h : ∀ x ∈ o, Spec T X c s.sig U x) : Ok T X c s.sig U (s.upd q, o) := ⟨(i.upd m).1, (i.upd m).2, h⟩
theorem bal_ok (i : Inv T X s U) : Ok T X c s.sig U (bal c s) := .nil i <| one ⟨rfl, fun y m => by
  obtain ⟨k, a, rfl⟩ := Option.map_eq_some_iff.1 m; exact ⟨k, (on_inv i a).2, rfl⟩⟩
theorem arm_ok (i : Inv T X s U) {j h w} (a : HeldOk T X s.sig U h) (b : E.is w h.m.w = true) : Ok T X c s.sig U (arm c s j h w) :=
  ⟨i.of rfl rfl rfl fun x m => (mem_cons.1 m).symm.imp (fun m => (mem_filter.1 m).1) fun e => by
    obtain ⟨k, x, y, z, -⟩ := a; rw [e]; exact ⟨k, x, y, z, fun _ u => by cases u; exact b⟩, rfl, one trivial⟩
include tr in
theorem form_ok (i : Inv T X s U) {q fee nw} (m : Has X s.sig q) : Ok T X c s.sig U (form c s q fee nw) := by
  unfold form; split; exact .nil i nof
  rename_i k o; obtain ⟨ck, op⟩ := on_inv i o; dsimp only
  obtain ⟨i1, e1⟩ := i.upd (q := { q with sent := if q.last.isSome then q.sent else k.v.chain.length, deleg := false }) m
  split; exact ⟨i1, e1, one trivial⟩
  rename_i md k1 h; simp only [Option.filter_eq_some_iff, Bool.and_eq_true] at h; obtain ⟨h, ⟨sg, ns⟩, -⟩ := h
  obtain ⟨x, -, an⟩ := made_eq h; obtain ⟨gt, -, -, -, rfl⟩ := out_eq x; have h := (congrArg (k.made _ _ _ · _) an).trans h
  obtain ⟨i2, e2⟩ := i1.act ck (.out op.1 x) (Subset.refl _); have e2 := e2.trans e1
  have mo := (⟨(attended (Tk_truth tr _) op.1 gt).1, m.2 _ op.2.1, of_decide_eq_true sg, _, _, _, _, _, _, op.1, rfl, h⟩ : MadeOk T X U k.k _ md)
  have ho {g a b d} (y : g.id ∈ s.sig.pl) (z) : HeldOk T X s.sig U ⟨g, md, a, b, d, none⟩ := ⟨_, op.2.1, y, z, nofun⟩
  split
  · rename_i w u; refine Ok.to (arm_ok (by exact i2.of rfl rfl rfl fun _ m => .inl (mem_filter.1 m).1) ?_ (Option.filter_eq_some_iff.1 u).2) (by exact e2)
    rw [← e2] at ho m; exact ho m.1.1 mo
  · refine ⟨i2.of rfl rfl rfl fun x v => (mem_cons.1 v).symm.imp (fun m => (mem_filter.1 m).1) fun e => by rw [e, e2]; cases nw <;> exact ho m.1.1 mo, e2, one ?_⟩
    split; exact ⟨k, _, md, _, op, by exact m, by simpa using ns, by exact mo, h, rfl, _, _, rfl⟩; exact ⟨_, op.2.1, md, mo, an.symm, rfl⟩
theorem rot {α} {l : List α} {n x} (h : x ∈ l.rotateLeft n) : x ∈ l := by
  unfold rotateLeft at h; dsimp only at h; split at h; exact h
  exact (mem_append.1 h).elim mem_of_mem_drop mem_of_mem_take
theorem poll_ok (i : Inv T X s U) {q} (m : Has X s.sig q) : Ok T X c s.sig U (poll c s q) := by
  unfold poll; split; exact .nil i nof
  rename_i k o; simp only [Option.filter_eq_some_iff, Bool.and_eq_true] at o; obtain ⟨ck, op⟩ := on_inv i o.1; dsimp only
  obtain ⟨i1, e1⟩ := i.upd (q := { q with sent := if q.last.isSome then q.sent else k.v.chain.length }) m
  refine ⟨i1.of rfl rfl rfl fun _ => .inl, e1, ?_⟩; dsimp only; generalize (if s.tried.any _ then _ else _ : Nat) = n; split; exact one trivial
  intro x u; obtain ⟨y, u', rfl⟩ := mem_map.1 u; have u := mem_filter.1 (rot (mem_of_mem_take (fst_mem_of_mem_zipIdx u')))
  simp only [Bool.and_eq_true, decide_eq_true_eq] at u; exact ⟨k, q, _, _, op, m, rfl, by simpa using o.2.2, o.2.1.1, o.2.1.2, u.1, u.2.1.1.1, rfl⟩
theorem poll_rid {q m j x l} (h : Out.press m j x l ∈ (poll c s q).2) : j = q.rid := by
  unfold poll at h; split at h; cases h; dsimp only at h; generalize take .. = l at h; split at h; simp at h; obtain ⟨y, -, e⟩ := mem_map.1 h; cases e; rfl
include tr
theorem care_ok (i : Inv T X s U) {q} (m : Has X s.sig q) : Ok T X c s.sig U (care c q s) := by
  unfold care; split; exact .nil i nof
  dsimp only; generalize (@ite _ _ (_) Try.resend _) = tt; split
  iterate 2 exact .nil i nof
  · split; exact .upd i (by exact m) (one trivial); refine .nil i ?_; split; exact one trivial; exact nofun
  · split; exact poll_ok i m; exact .nil i nof
  · exact form_ok tr i m
  · split; exact form_ok tr i m
    refine Ok.then ⟨i.of rfl rfl rfl fun _ => .inl, rfl, ?_⟩ fun s j e => e ▸ form_ok tr j (e ▸ m)
    dsimp only; split; exact nofun; exact one trivial
theorem fire_ok (i : Inv T X s U) {h} (a : HeldOk T X s.sig U h.2) : Ok T X c s.sig U (fire c h s) := by
  unfold fire; split; rotate_left; exact .nil i nof
  rename_i k w u q o hw f; obtain ⟨ck, op⟩ := on_inv i o; obtain ⟨f, fr⟩ := file_inv f; have m := i.pend q f
  have ⟨k', x, y, z, v⟩ := a; cases op.2.1.symm.trans x
  split; exact .nil i nof
  split; exact arm_ok i (by exact a) (by exact v _ hw)
  have i1 : Inv T X { s with held := s.held.filter (·.1 ≠ h.1) } U := i.of rfl rfl rfl fun _ m => .inl (mem_filter.1 m).1
  dsimp only; split
  · rename_i g; simp only [Bool.and_eq_true, Bool.not_eq_true'] at g
    refine Ok.upd i1 (by exact m) fun o u => ?_; rcases mem_cons.1 u with rfl | u; trivial
    cases mem_singleton.1 u; exact ⟨k, op, m, g.1.1.1, _, _, i.sig.fn _ y _ m.1.1 fr.symm, z, v _ hw, g.1.2, g.2⟩
  · exact form_ok tr i1 m
omit tr
theorem side_ok (i : Inv T X s U) {m} : Ok T X c s.sig U (side c s m) := by
  unfold side; split; exact .nil i nof
  refine ⟨i.of rfl rfl rfl fun _ => .inl, rfl, fun o u => ?_⟩; obtain ⟨z, u', rfl⟩ := mem_map.1 u
  have u := (mem_filter.1 u').2; simp only [Bool.or_eq_true, decide_eq_true_eq, Option.isSome_iff_exists] at u
  exact u.imp_right fun ⟨k, a⟩ => ⟨k, (on_inv i a).2⟩
include tr
theorem wake_ok (i : Inv T X s U) : Ok T X c s.sig U (each s.held s (fire c)) := .each (fun h m _ j e => e ▸ fire_ok tr j (e ▸ i.held h m)) i rfl
theorem cares_ok (i : Inv T X s U) : Ok T X c s.sig U (each s.pend s (care c)) := .each (fun q m _ j e => e ▸ care_ok tr j (e ▸ i.pend q m)) i rfl
end LedgerRules.ConsentProgram
