import WalkPrivacy.CallListDefs
import Ledger.PlanConstruction
/-! What the record says of the wallets in a run. -/
namespace WalkPrivacy
open PrunedLedger
variable {U : ℕ} {P : Params} {S : Scheme ℕ} {s : Bool} {E : Env U ℕ} {R : Rec U} {h : Hon U ℕ}
def Old (n : ℕ) : NoteName → Prop | .out p _ => p < n | .change p _ => p < n | .plain _ => True
def noteOf (P : Params) (E : Env U ℕ) (e : Entry U ℕ) : Option ℕ → Option (Note ℕ)
  | some i => e.out E i | none => some (e.change P E 0)
structure Iv (P : Params) (s : Bool) (E : Env U ℕ) (R : Rec U) (h : Hon U ℕ) : Prop where
  tx : R.tx = (·.tx E.H)
  cor : h.corrupt = []
  len : h.plans.length = R.plans.length
  ent : ∀ (p : ℕ) x e, R.plans[p]? = some x → h.plans[p]? = some e → e.q.id = (x s).2.1.id ∧
    e.q.outs = (x s).2.1.outs.map (fun y => (y.1.get E, y.2)) ∧ e.q.pks = (x s).2.1.pks.get E
  ok : ∀ e ∈ h.plans, e.q.Ok P E.H (E.K e.a)
  rel : ∀ r ∈ R.rels, ∃ e, h.plans[r.1]? = some e ∧ r.2.e ≤ e.q.eb ∧ r.2.fee ≤ e.q.cap ∧ r.2.eff = e.eff P E ∧
    r.2.pairs = e.pairs P E r.2.e ∧ r.2.cms = ((e.change P E r.2.fee).tri E.H).cm E.H
  nfs : ∀ v ∈ R.nfs, ∃ l ∈ R.lists, Old h.plans.length (l.1 s).2.2 ∧
    v = ((E.K (l.1 s).1).full E.H (l.1 s).2.1 ((l.1 s).2.2.get P E h)).nf E.H l.2
  pks : ∀ x ∈ R.pks, ∀ a k, x.1 s = .pk a k → x.2 = (Payee.addr a k).get E
  opd : ∀ o ∈ R.opened, ∃ e, h.plans[o.p]? = some e ∧ ∃ N, noteOf P E e (o.i.map (· s)) = some N ∧
    o.ψ = N.ψ ∧ o.rcm = N.rcm

theorem Iv.ex (i : Iv P s E R h) {p : ℕ} {x} (m : R.plans[p]? = some x) : ∃ e, h.plans[p]? = some e :=
  ⟨_, List.getElem?_eq_getElem (i.len ▸ (List.getElem?_eq_some_iff.1 m).1)⟩
theorem Iv.old (i : Iv P s E R h) {N} (v : (R.note s N).isSome) : Old h.plans.length N := by
  cases N with
  | plain => trivial
  | out p j =>
    rw [Old, i.len]; by_contra c
    simp [Rec.note, List.getElem?_eq_none (Nat.le_of_not_lt c)] at v
  | change p j =>
    rw [Old, i.len]; by_contra c
    simp [Rec.note, List.getElem?_eq_none (Nat.le_of_not_lt c)] at v
theorem pk_sym {y : Payee U} {a k} (e : R.pk s y = .pk a k) : y = .addr a k := by
  cases y with
  | word => cases e
  | addr b j => simp only [Rec.pk] at e; split at e <;> cases e; rfl
theorem made_pk (p i y v) : (R.made s p i y v).pk = R.pk s y := by unfold Rec.made; split <;> rfl
theorem Iv.pk_w (i : Iv P s E R h) {y : Payee U} {a} (e : R.pk s y = .w a) : a = y.get E := by
  cases y with
  | word => cases e; rfl
  | addr b j =>
    simp only [Rec.pk] at e; split at e <;> cases e
    rename_i x q
    exact i.pks x (List.mem_of_find?_eq_some q) _ _ (by simpa using List.find?_some q)
theorem built (hP : P.Ok) {e : Entry U ℕ} (ok : e.q.Ok P E.H (E.K e.a)) (sig ch fee) :
    (build P E.H (e.plan P E) sig ch fee).cms = ((e.change P E fee).tri E.H).cm E.H := by
  have c0 := Req.c_pos hP ok
  have l : e.q.c P - 1 + 1 = e.q.c P := by omega
  have l' : e.q.c P - 1 < e.q.c P := by omega
  simp [build, Entry.plan, Entry.change, Entry.eff, plan, Eff.c, l', pcell, l, Note.tri, Entry.co]

theorem Iv.step (hP : P.Ok) (i : Iv P s E R h) (B m) (v : ∀ N ∈ R.names s m, (R.note s N).isSome) :
    Iv P s E (R.after m (moveR P S E h B (m.move s)).1) (moveR P S E h B (m.move s)).2.1 := by
  cases m with
  | address x =>
    refine ⟨i.tx, i.cor, i.len, i.ent, i.ok, i.rel, i.nfs, fun y m a k e => ?_, i.opd⟩
    rcases List.mem_append.1 m with m | m
    · exact i.pks y m a k e
    · cases List.mem_singleton.1 m; cases e; rfl
  | opn p j fee =>
    have v := v _ (.head _)
    obtain ⟨e, y, N, m, a, b, c, d, f⟩ : ∃ e y N, h.plans[p]? = some e ∧ noteOf P E e (j.map (· s)) = some N ∧
        (R.note s (nameOf p (j.map (· s)) fee)).map (·.pk) = some (R.pk s y) ∧
        ((nameOf p (j.map (· s)) fee).get P E h).pk = y.get E ∧
        ((nameOf p (j.map (· s)) fee).get P E h).ψ = N.ψ ∧ ((nameOf p (j.map (· s)) fee).get P E h).rcm = N.rcm := by
      obtain ⟨n, v⟩ := Option.isSome_iff_exists.1 v
      cases j with
      | none =>
        obtain ⟨x, hx, q⟩ := Option.map_eq_some_iff.1 v
        obtain ⟨e, m⟩ := i.ex hx
        refine ⟨e, (x s).2.1.pks, _, m, rfl, by rw [v, ← q]; exact congrArg some (made_pk ..), ?_⟩
        simp only [Option.map_none, nameOf, NoteName.get, m, Option.map_some, Option.getD_some]
        exact ⟨(i.ent p x e hx m).2.2, rfl, rfl⟩
      | some j =>
        obtain ⟨x, hx, q⟩ := Option.bind_eq_some_iff.1 v
        obtain ⟨y, hy, q⟩ := Option.map_eq_some_iff.1 q
        obtain ⟨e, m⟩ := i.ex hx
        have d : e.q.outs[j s]? = some (y.1.get E, y.2) := by simp [(i.ent p x e hx m).2.1, hy]
        refine ⟨e, y.1, _, m, by simp only [Option.map_some, noteOf, Entry.out, d]; rfl,
          by rw [v, ← q]; exact congrArg some (made_pk ..), ?_⟩
        simp only [Option.map_some, nameOf, NoteName.get, m, Option.bind_some, Entry.out, d, Option.getD_some, and_self]
    refine ⟨i.tx, i.cor, i.len, i.ent, i.ok, i.rel, i.nfs, fun z mz a' k q => ?_, fun o mo => ?_⟩
    · rcases List.mem_append.1 mz with mz | mz
      · exact i.pks z mz a' k q
      · cases List.mem_singleton.1 mz
        simp only [b, Option.getD_some] at q
        exact pk_sym q ▸ c
    · rcases List.mem_append.1 mo with mo | mo
      · exact i.opd o mo
      · cases List.mem_singleton.1 mo; exact ⟨e, m, N, a, d, f⟩
  | list x f =>
    refine ⟨i.tx, i.cor, i.len, i.ent, i.ok, i.rel, fun u m => ?_, i.pks, i.opd⟩
    rcases List.mem_cons.1 m with rfl | m
    · exact ⟨_, .head _, i.old (v _ (.head _)), rfl⟩
    · exact (i.nfs u m).imp fun l a => ⟨.tail _ a.1, a.2⟩
  | credit x => exact i
  | plan x =>
    simp only [Pair.move, moveR]
    split
    swap; · exact i
    rename_i c
    have g : ∀ {p : ℕ} {e}, h.plans[p]? = some e → (h.add E (x s).1 ((x s).2.1.get P E h) (x s).2.2 id).plans[p]? = some e :=
      fun m => by rw [← m]; exact List.getElem?_append_left (List.getElem?_eq_some_iff.1 m).1
    refine ⟨i.tx, i.cor, by simp [Hon.add, Rec.after, i.len], fun p y e a b => ?_, fun e m => ?_,
      fun r m => (i.rel r m).imp fun e a => ⟨g a.1, a.2⟩, fun u m => (i.nfs u m).imp fun l a => ⟨a.1, ?_, ?_⟩, i.pks,
      fun o m => (i.opd o m).imp fun e a => ⟨g a.1, a.2⟩⟩
    · simp only [Rec.after, Hon.add] at a b
      by_cases lt : p < h.plans.length
      · rw [List.getElem?_append_left lt] at b; rw [List.getElem?_append_left (i.len ▸ lt)] at a
        exact i.ent p y e a b
      · rw [List.getElem?_append_right (by omega)] at b; rw [List.getElem?_append_right (by have := i.len; omega)] at a
        cases List.mem_singleton.1 (List.mem_of_getElem? a); cases List.mem_singleton.1 (List.mem_of_getElem? b)
        exact ⟨rfl, rfl, rfl⟩
    · rcases List.mem_append.1 m with m | m
      · exact i.ok e m
      · cases List.mem_singleton.1 m; exact c.2
    · have := a.2.1
      generalize (l.1 s).2.2 = N at this
      cases N <;> simp only [Old, Hon.add, List.length_append] at this ⊢ <;> omega
    · have o := a.2.1
      rw [a.2.2]; congr 2
      generalize (l.1 s).2.2 = N at o
      cases N <;> simp only [NoteName.get, Hon.add] <;> rw [List.getElem?_append_left o]
  | release p ch ℓ fee =>
    simp only [Pair.move, moveR]
    split
    · exact i
    rename_i Y q
    obtain ⟨e, m, q⟩ := Option.bind_eq_some_iff.1 q
    simp only [prove, Option.ite_none_right_eq_some, Option.some.injEq] at q
    obtain ⟨-, ⟨-, -, w⟩, rfl⟩ := q
    have ok := i.ok e (List.mem_of_getElem? m)
    have r : Ring P E.H _ _ := ⟨build_N1 hP ok, w⟩
    have c0 := Req.c_pos hP ok
    refine ⟨i.tx, i.cor, i.len, i.ent, i.ok, List.forall_mem_cons.2 ⟨⟨e, m, ?_, ?_, rfl, rfl, built hP ok 0 (ch.take ℓ) fee⟩, i.rel⟩,
      i.nfs, i.pks, i.opd⟩
    · have := (w 0 (by rw [Entry.plan, build_c]; exact c0)).2.2.2.2.1.2.1
      rw [Entry.plan, build_v c0] at this; exact this
    · have := (r.last hP).1
      rw [WForm.last, build_c, build_v (by omega)] at this
      simpa [pcell, build, show e.q.c P - 1 + 1 = e.q.c P by omega] using this

theorem Reach.iv (hP : P.Ok) (r : Reach P S s E R h) : Iv P s E R h := by
  induction r with
  | init => exact ⟨rfl, rfl, rfl, nofun, nofun, nofun, nofun, nofun, nofun⟩
  | step B cm m _ c ih => exact ih.step hP B m (c.1 s)
theorem Iv.host (i : Iv P s E R h) : Iv P s (host E) R h :=
  ⟨i.tx, i.cor, i.len, i.ent, i.ok, i.rel, i.nfs, i.pks, i.opd⟩
end WalkPrivacy
