import WalletProgram.WalletProgram
import HostLayer.ShellParts
/-! One plan file, tracked through the program: what other files do leaves it alone. -/
namespace LedgerRules.ConsentProgram.PressSources
open LedgerRules.HostCore List
variable {E : Env}
/-- the file r of plan p under keys K; Vw: views on which it is due; J: job ids of a file; Tx: bytes of this txid -/
structure Win (E : Env) where
  (K : E.K) (r aid : E.I) (p : E.P) (l0 : Nat) (d : E.Cd)
  (Vw : View E.sys → Prop) (Ora : E.A → View E.sys → Prop) (Rid : E.I → Prop) (J : E.I → E.I → Prop) (Tx : E.Wi → Prop)
  inj : ∀ {j x}, J j r → J j x → x = r
  oth : ∀ {a k ch y sg fee an f w}, E.prove a k ch y sg fee an = some f → E.is w f = true → Tx w → E.txid y = E.txid p
  due : ∀ {v} {q : E.Q}, Vw v → q.plan = p → v.due q = true ∧ l0 ≤ v.chain.length ∧ v.chain.length ≤ l0 + 40
variable (Z : Win E)
def _root_.LedgerRules.ConsentProgram.State.sg (s : State E) := (s.core.map fun k => (k.k, k.v, k.time, k.got), s.ok, s.synced, s.seen)
def Armed (k : St E.sys) : Prop := k.k = Z.K ∧ (k.armed.lookup (E.hash "rid" [Z.r, E.txid Z.p])).any (Z.l0 ≤ ·)
structure Trk (s : State E) (q : E.Q) (hd : Option (E.I × Held E)) : Prop where
  pend : s.pend.filter (·.rid = Z.r) = [q]
  held : s.held.filter (·.2.q.rid = Z.r) = hd.toList
  id : q.aid = Z.aid ∧ q.plan = Z.p ∧ q.stop = false ∧ q.nay = false
  oth : ∀ y ∈ s.pend, y.rid ≠ Z.r → E.txid y.plan ≠ E.txid Z.p
  job : ∀ h ∈ s.held, Z.J h.1 h.2.q.rid ∧ (∀ w ∈ h.2.w, E.is w.1 h.2.m.w = true) ∧ (h.2.q.rid ≠ Z.r → ∀ w, E.is w h.2.m.w = true → ¬Z.Tx w)
  arm : ∃ k ∈ s.core, Armed Z k
  card : s.cards.find? (fun x => x.1 = 0 && E.cdAcct x.2 = E.acct Z.p) = some (0, Z.d)
def Rids (s : State E) : Prop := ∀ y ∈ s.pend, Z.Rid y.rid
def Calm : Out E → Prop | .make j .. => ¬Z.J j Z.r | .pack _ w .. => ¬Z.Tx w | _ => True
variable (c : Ctx E)
def Amb (s : State E) : Prop := ∀ k, s.on c = some k → Z.Vw k.v ∧ Z.Ora c.a k.v ∧ ∀ x, Z.Rid x → Z.J (coin c k "job" [x, k.v.tip]) x
/-- r leaves the file alone -/
def Fr (s : State E) (q : E.Q) (hd : Option (E.I × Held E)) (r : R E) : Prop := Trk Z r.1 q hd ∧ r.1.sg = s.sg ∧ r.1.pend.map (·.rid) = s.pend.map (·.rid) ∧ ∀ o ∈ r.2, Calm Z o
variable {Z c} {s t : State E} {q y : E.Q} {hd : Option (E.I × Held E)} {k : St E.sys}
theorem on_core' (h : s.on c = some k) : s.core = some k := (Option.filter_eq_some_iff.1 h).1
theorem on_sg (e : t.sg = s.sg) (h : t.on c = some k) : ∃ j, s.on c = some j ∧ j.k = k.k ∧ j.v = k.v := by
  simp only [State.sg, Prod.mk.injEq, on_core' h, Option.map_some] at e; obtain ⟨j, a, b⟩ := Option.map_eq_some_iff.1 e.1.symm; simp only [Prod.mk.injEq] at b
  have := (Option.filter_eq_some_iff.1 h).2; refine ⟨j, Option.filter_eq_some_iff.2 ⟨a, ?_⟩, b.1, b.2.1⟩
  simpa only [clk, St.fresh, b.2.1, b.2.2.1, b.2.2.2, e.2.1, e.2.2.1] using this
theorem Amb.to (a : Amb Z c s) (e : t.sg = s.sg) : Amb Z c t := fun k h => by
  obtain ⟨j, x, y, z⟩ := on_sg e h; have := a j x; simpa only [coin, y, z] using this
theorem Rids.to (a : Rids Z s) (e : t.pend.map (·.rid) = s.pend.map (·.rid)) : Rids Z t := fun y m => by
  obtain ⟨x, u, v⟩ := mem_map.1 (e ▸ mem_map_of_mem (f := fun x : E.Q => x.rid) m); exact v ▸ a x u
theorem Trk.rid (a : Trk Z s q hd) : q ∈ s.pend ∧ q.rid = Z.r := by have : q ∈ s.pend.filter (·.rid = Z.r) := a.pend ▸ mem_cons_self; simpa using this
theorem Trk.eq (a : Trk Z s q hd) (m : y ∈ s.pend) (e : y.rid = Z.r) : y = q := mem_singleton.1 (a.pend ▸ mem_filter.2 ⟨m, by simpa⟩)
theorem Trk.file (a : Trk Z s q hd) : s.file Z.r = some q := by rw [State.file, ← head?_filter, a.pend]; rfl
theorem Trk.mem (a : Trk Z s q hd) {h} : h ∈ hd ↔ h ∈ s.held ∧ h.2.q.rid = Z.r := by rw [Option.mem_def, ← Option.mem_toList, ← a.held]; simp
theorem file_mem {i} (h : s.file i = some q) : q ∈ s.pend ∧ q.rid = i := ⟨mem_of_find?_eq_some h, by simpa using find?_some h⟩
theorem upd_rid : (s.upd y).pend.map (·.rid) = s.pend.map (·.rid) := by
  simp only [State.upd, map_map]; exact map_congr_left fun x _ => by simp only [Function.comp]; split <;> simp [*]
theorem upd_fil {r} : (s.upd y).pend.filter (·.rid = r) = (s.pend.filter (·.rid = r)).map fun x => if x.rid = y.rid then y else x := by
  simp only [State.upd]; induction s.pend with | nil => rfl | cons a l i => by_cases e : a.rid = y.rid <;> by_cases f : a.rid = r <;> simp_all [filter_cons]
theorem Fr.refl (a : Trk Z s q hd) {o} (h : ∀ x ∈ o, Calm Z x := by simp [Calm]) : Fr Z s q hd (s, o) := ⟨a, rfl, rfl, h⟩
theorem Fr.to {r} (a : Fr Z t q hd r) (e : t.sg = s.sg := by rfl) (f : t.pend.map (·.rid) = s.pend.map (·.rid) := by rfl) : Fr Z s q hd r := ⟨a.1, a.2.1.trans e, a.2.2.1.trans f, a.2.2.2⟩
theorem Fr.then {r f} (a : Fr Z s q hd r) (b : Fr Z r.1 q hd (f r.1)) : Fr Z s q hd (r.then f) := ⟨b.1, b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1, fun o m => (mem_append.1 m).elim (a.2.2.2 o) (b.2.2.2 o)⟩
theorem Trk.of (a : Trk Z s q hd) (t : State E) (e : t.pend = s.pend := by rfl) (f : t.held = s.held := by rfl) (g : t.core = s.core := by rfl) (h : t.cards = s.cards := by rfl) : Trk Z t q hd :=
  ⟨e ▸ a.pend, f ▸ a.held, a.id, e ▸ a.oth, f ▸ a.job, g ▸ a.arm, h ▸ a.card⟩
/-- another file -/
def Oth (Z : Win E) (y : E.Q) : Prop := y.rid ≠ Z.r ∧ E.txid y.plan ≠ E.txid Z.p
theorem Trk.upd (a : Trk Z s q hd) (o : Oth Z y) : Trk Z (s.upd y) q hd :=
  ⟨by rw [upd_fil, a.pend]; simp [a.rid.2, o.1.symm], a.held, a.id, fun x m n => by obtain ⟨z, u, rfl⟩ := mem_map.1 m; split at n <;> simp only [*, ite_true, ite_false]; exact o.2; exact a.oth z u n, a.job, a.arm, a.card⟩
theorem Trk.set (a : Trk Z s q hd) (e : y.rid = Z.r) (i : y.aid = Z.aid ∧ y.plan = Z.p ∧ y.stop = false ∧ y.nay = false) : Trk Z (s.upd y) y hd :=
  ⟨by rw [upd_fil, a.pend]; simp [a.rid.2, e], a.held, i, fun x m n => by obtain ⟨z, u, rfl⟩ := mem_map.1 m; split at n <;> simp only [*, ite_true, ite_false]; exact absurd e n; exact a.oth z u n, a.job, a.arm, a.card⟩
theorem Armed.act (a : Armed Z k) (l : Z.l0 ≤ k.v.chain.length) (r) : Armed Z (k.act r) := ⟨a.1, by rw [(act_eq ..).2.2.2, lookup_cons]; split; simpa; exact a.2⟩
theorem Trk.act (a : Trk Z s q hd) (o : s.core = some k) (l : Z.l0 ≤ k.v.chain.length) (r) : Trk Z { s with core := k.act r } q hd ∧ State.sg { s with core := k.act r } = s.sg :=
  ⟨⟨a.pend, a.held, a.id, a.oth, a.job, by obtain ⟨j, x, z⟩ := a.arm; cases o.symm.trans x; exact ⟨_, rfl, z.act l r⟩, a.card⟩, by simp only [State.sg, o]; rfl⟩
/-- held forms: some go, one may come -/
theorem Trk.fil (a : Trk Z s q hd) (f : E.I × Held E → Bool) {hd'} (e : hd.filter f = hd') : Trk Z { s with held := s.held.filter f } q hd' := by
  refine ⟨a.pend, ?_, a.id, a.oth, fun h m => a.job h (mem_filter.1 m).1, a.arm, a.card⟩
  rw [← e, filter_filter]; simp only [Bool.and_comm]; rw [← filter_filter, a.held]; cases hd <;> simp [Option.filter, filter_cons]; split <;> rfl
theorem Trk.cons (a : Trk Z s q hd) (h : E.I × Held E) {hd'} (e : h.2.q.rid ≠ Z.r ∧ hd' = hd ∨ h.2.q.rid = Z.r ∧ hd = none ∧ hd' = some h)
    (j : Z.J h.1 h.2.q.rid ∧ (∀ w ∈ h.2.w, E.is w.1 h.2.m.w = true) ∧ (h.2.q.rid ≠ Z.r → ∀ w, E.is w h.2.m.w = true → ¬Z.Tx w)) : Trk Z { s with held := h :: s.held } q hd' :=
  ⟨a.pend, by have := a.held; rcases e with ⟨e, rfl⟩ | ⟨e, rfl, rfl⟩ <;> simp [filter_cons, e, this], a.id, a.oth, fun x m => (mem_cons.1 m).elim (· ▸ j) (a.job x), a.arm, a.card⟩
theorem Trk.keepJ (a : Trk Z s q hd) {j} (n : ¬Z.J j Z.r) : hd.filter (·.1 ≠ j) = hd := by
  cases hd; rfl; rename_i h; have := a.mem.1 (Option.mem_def.2 rfl); rw [Option.filter_some, if_pos]; simp only [decide_eq_true_eq]; rintro rfl; exact n (this.2 ▸ (a.job _ this.1).1)
theorem Trk.keepR (a : Trk Z s q hd) {x} (n : x ≠ Z.r) : hd.filter (·.2.q.rid ≠ x) = hd := by
  cases hd; rfl; have := a.mem.1 (Option.mem_def.2 rfl); rw [Option.filter_some, if_pos]; simp [this.2, n.symm]
theorem notJ {j x} (a : Z.J j x) (n : x ≠ Z.r) : ¬Z.J j Z.r := fun b => n (Z.inj b a)
theorem arm_fr (a : Trk Z s q hd) {j h w} (n : h.q.rid ≠ Z.r) (x : Z.J j h.q.rid) (i : E.is w h.m.w = true) (o : ∀ w, E.is w h.m.w = true → ¬Z.Tx w) : Fr Z s q hd (arm c s j h w) :=
  ⟨(a.fil _ (a.keepJ (notJ x n))).cons _ (.inl ⟨n, rfl⟩) ⟨x, by rintro _ ⟨⟩; exact i, fun _ => o⟩, rfl, rfl, by simp [arm, Calm]⟩
theorem form_fr (a : Trk Z s q hd) (m : Amb Z c s) (o : Oth Z y) (r : Z.Rid y.rid) {fee n} : Fr Z s q hd (form c s y fee n) := by
  unfold form; split; exact .refl a
  rename_i k e; dsimp only; have u := a.upd (y := { y with sent := if y.last.isSome then y.sent else k.v.chain.length, deleg := false }) o; split; exact (Fr.refl u).to rfl upd_rid
  rename_i f k' z; have z := made_eq (Option.filter_eq_some_iff.1 z).1; obtain ⟨-, p, -, -, rfl⟩ := out_eq z.1; have v := m k e
  obtain ⟨u, g⟩ := u.act (on_core' e) (Z.due v.1 a.id.2.1).2.1 (E.sys.rid y); have ot := fun w i t => o.2 (Z.oth (w := w) p i t); have jj := v.2.2 _ r
  split
  · rename_i w i; exact (arm_fr (u.fil _ (a.keepR o.1)) o.1 jj (Option.filter_eq_some_iff.1 i).2 ot).to g upd_rid
  · refine ⟨(u.fil _ (a.keepR o.1)).cons _ (.inl ⟨?_, rfl⟩) ?_, g, upd_rid, ?_⟩
    · cases n <;> exact o.1
    · cases n <;> exact ⟨jj, nofun, fun _ => ot⟩
    · intro x m; cases mem_singleton.1 m; split; trivial; exact notJ jj o.1
theorem poll_out : ∀ o ∈ (poll c s y).2, Calm Z o := by
  unfold poll; split; nofun; dsimp only; generalize take _ _ = l; split; simp [Calm]; intro o m; obtain ⟨_, -, rfl⟩ := mem_map.1 m; trivial
theorem poll_fr (a : Trk Z s q hd) (o : Oth Z y) : Fr Z s q hd (poll c s y) := by
  have := poll_out (Z := Z) (c := c) (s := s) (y := y); unfold poll at *; split; exact .refl a
  rename_i e; simp only [e] at this; refine ⟨(a.upd ?_).of _ rfl rfl rfl rfl, rfl, upd_rid, this⟩; exact o
theorem care_fr (a : Trk Z s q hd) (m : Amb Z c s) (o : Oth Z y) (r : Z.Rid y.rid) : Fr Z s q hd (care c y s) := by
  unfold care; split; exact .refl a
  dsimp only; repeat' split
  all_goals first | exact .refl a | exact form_fr a m o r | exact poll_fr a o | (refine ⟨a.upd ?_, rfl, upd_rid, by simp [Calm]⟩; exact o) | exact Fr.then ⟨a.of { s with told := y.rid :: s.told }, rfl, rfl, by simp [Calm]⟩ (form_fr (a.of { s with told := y.rid :: s.told }) (m.to rfl) o r)
theorem fire_fr (a : Trk Z s q hd) (m : Amb Z c s) (r : Rids Z s) {h} (n : h.2.q.rid ≠ Z.r) (x : Z.J h.1 h.2.q.rid ∧ (∀ w ∈ h.2.w, E.is w.1 h.2.m.w = true) ∧ (h.2.q.rid ≠ Z.r → ∀ w, E.is w h.2.m.w = true → ¬Z.Tx w)) : Fr Z s q hd (fire c h s) := by
  unfold fire; split; rotate_left; exact .refl a
  rename_i k w u y _ e f; have f := file_mem f; have o : Oth Z y := ⟨f.2 ▸ n, a.oth y f.1 (f.2 ▸ n)⟩; have i := x.2.1 _ e
  have b := a.fil _ (a.keepJ (notJ x.1 n))
  split; exact .refl a; split; exact arm_fr a n x.1 i (x.2.2 n); dsimp only; split
  · refine ⟨b.upd ?_, rfl, upd_rid, by simpa [Calm] using x.2.2 n _ i⟩; exact o
  · exact (form_fr b (m.to rfl) o (r y f.1)).to
theorem each_fr {α} {f : α → State E → R E} {l : List α} (h : ∀ a ∈ l, ∀ t, Trk Z t q hd → Amb Z c t → Rids Z t → Fr Z t q hd (f a t)) (m : Amb Z c s) (r : Rids Z s) :
    ∀ {x : R E}, Fr Z s q hd x → Fr Z s q hd (l.foldl (fun r a => r.then (f a)) x) := by
  induction l with | nil => exact id | cons a l i => exact fun x => i (fun b u => h b (mem_cons_of_mem _ u)) (x.then (h a mem_cons_self _ x.1 (m.to x.2.1) (r.to x.2.2.1)))
theorem side_fr (a : Trk Z s q hd) {m} : Fr Z s q hd (side c s m) := by
  unfold side; split; exact .refl a; exact (Fr.refl (a.of _) (by intro o m; obtain ⟨_, -, rfl⟩ := mem_map.1 m; trivial)).to
theorem lk_mem {α β} [DecidableEq α] {a : α} {b : β} {l} (h : lookup a l = some b) : (a, b) ∈ l := by obtain ⟨x, y, rfl, -⟩ := lookup_eq_some_iff.1 h; simp
theorem made_fr (a : Trk Z s q hd) {j w kp} (n : ¬Z.J j Z.r) : Fr Z s q hd (act c s (.made j w kp)) := by
  simp only [act]; split; rotate_left; exact .refl a
  rename_i h e; have m := lk_mem (Option.filter_eq_some_iff.1 e).1; have x := a.job _ m; have z : h.q.rid ≠ Z.r := fun z => n (z ▸ x.1)
  have b : Fr Z s q hd (((s.file h.q.rid).map fun q => s.upd { q with kept := kp }).getD s, []) := by
    cases f : s.file h.q.rid; exact .refl a; have f := file_mem f; refine ⟨a.upd ?_, rfl, upd_rid, nofun⟩; exact ⟨f.2 ▸ z, a.oth ‹E.Q› f.1 (f.2 ▸ z)⟩
  cases i : w.filter (E.is · h.m.w)
  · exact (Fr.refl (b.1.fil _ (a.keepJ n))).to b.2.1 b.2.2.1
  · exact (arm_fr b.1 z x.1 (Option.filter_eq_some_iff.1 i).2 (x.2.2 z)).to b.2.1 b.2.2.1
end LedgerRules.ConsentProgram.PressSources
