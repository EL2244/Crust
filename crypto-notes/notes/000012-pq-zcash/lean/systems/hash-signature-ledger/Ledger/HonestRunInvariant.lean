import Ledger.LeakTranscripts
import Ledger.LeakRepeatsGuards
/-! Runs of honest code off Bad; the invariant of the game. -/
namespace PrunedLedger
open Hide
variable {P : Params} {U : Nat} {S : Scheme Nat} {rs : List Nat} {ω : K Tag Nat → Nat}
local notation "E" => envT (U := U) S rs
abbrev Fs := List (T × T)
structure Sg where (L : List (T × Nat)) (ans : List Nat) (n : T → T) (fs : Fs)
def Sg.Good (ω : K Tag Nat → Nat) (σ : Sg) : Prop := Fix ω σ.L σ.ans σ.n ∧ Keep σ.L σ.n σ.fs
def Sg.safe (ω : K Tag Nat → Nat) (p : Play Tag) (σ : Sg) : Prop := Safe ω p σ.L σ.ans σ.n σ.fs
def Sg.Ext (ω : K Tag Nat → Nat) (Δ : List T) (σ σ' : Sg) : Prop :=
  σ'.Good ω ∧ σ.ans ⊆ σ'.ans ∧ σ.fs ⊆ σ'.fs ∧ ∀ x ∈ σ'.L, x ∈ σ.L ∨ x.1 ∈ Δ
theorem Sg.Ext.trans {Δ a b c} (h : Sg.Ext ω Δ a b) (g : Sg.Ext ω Δ b c) : Sg.Ext ω Δ a c :=
  ⟨g.1, List.Subset.trans h.2.1 g.2.1, List.Subset.trans h.2.2.1 g.2.2.1, fun x hx => (g.2.2.2 x hx).elim (h.2.2.2 x) .inr⟩
def Rn (ω : K Tag Nat → Nat) (Δ : List T) {α} (m : M α) (Q : α → Fs → List Nat → Prop) : Prop :=
  ∀ σ : Sg, σ.Good ω → ∀ k, (∀ a σ', σ.Ext ω Δ σ' → (∀ fs an, σ'.fs ⊆ fs → σ'.ans ⊆ an → Q a fs an) →
    σ'.safe ω (k a)) → σ.safe ω (m k)
variable {Δ : List T}
theorem Rn.pure {α} {a : α} {Q} (h : ∀ fs an, Q a fs an) : Rn ω Δ (pure a : M α) Q :=
  fun σ g _ k => k a σ ⟨g, fun _ h => h, fun _ h => h, fun _ => .inl⟩ fun _ _ _ _ => h _ _
theorem Rn.bind {α β} {m : M α} {f : α → M β} {Q R} (h : Rn ω Δ m Q)
    (h' : ∀ a, Rn ω Δ (f a) fun b fs an => Q a fs an → R b fs an) : Rn ω Δ (m >>= f) R :=
  fun σ g k c => h σ g _ fun a σ1 e1 q => h' a σ1 e1.1 k fun b σ2 e2 r => c b σ2 (e1.trans e2)
    fun fs an s t => r fs an s t (q fs an (List.Subset.trans e2.2.2.1 s) (List.Subset.trans e2.2.1 t))
theorem Rn.mono {α} {m : M α} {Q R} (h : Rn ω Δ m Q) (i : ∀ a fs an, Q a fs an → R a fs an) : Rn ω Δ m R :=
  fun σ g k c => h σ g k fun a σ' e q => c a σ' e fun fs an s t => i _ _ _ (q fs an s t)
theorem Rn.each {α β} {f : α → M β} {Q : α → β → Fs → List Nat → Prop} : ∀ l : List α, (∀ a ∈ l, Rn ω Δ (f a) (Q a)) →
    Rn ω Δ (each f l) fun bs fs an => List.Forall₂ (fun a b => Q a b fs an) l bs
  | [], _ => .pure fun _ _ => .nil
  | a :: l, h => (h a (by simp)).bind fun _ => (Rn.each l fun a m => h a (by simp [m])).bind fun _ =>
      .pure fun _ _ q p => .cons p q
theorem Rn.dec {x} (m : x ∈ Δ) : Rn ω Δ (dec x) fun v fs _ => (x, .w v) ∈ fs := fun σ g _ c =>
  ⟨fun v kp => c v { σ with fs := (x, .w v) :: σ.fs } ⟨⟨g.1, kp⟩, fun _ h => h, fun _ h => .tail _ h, fun _ => .inl⟩ fun _ _ s _ => s (.head _),
    fun _ v n' f kp => c v ⟨_, _, n', _⟩ ⟨⟨f, kp⟩, fun _ h => h, fun _ h => .tail _ h,
      fun y hy => (List.mem_cons.1 hy).elim (fun e => .inr (e ▸ m)) .inl⟩ fun _ _ s _ => s (.head _)⟩
theorem Rn.shw {x} (m : x ∈ Δ) : Rn ω Δ (shw x) fun v fs _ => (x, .w v) ∈ fs := Rn.dec m
open Classical in
theorem Rn.eqT (x y) : Rn ω Δ (eqT x y) fun r fs _ => r = true → (x, y) ∈ fs := fun σ g _ c kp =>
  c _ { σ with fs := if σ.n x = σ.n y then (x, y) :: σ.fs else σ.fs } ⟨⟨g.1, kp⟩, fun _ h => h, fun _ h => by dsimp only; split; exacts [.tail _ h, h], fun _ => .inl⟩
    fun _ _ s _ r => s (by dsimp only; rw [if_pos (@of_decide_eq_true (σ.n x = σ.n y) (_) r)]; exact .head _)
theorem Rn.ask (c : Call) : Rn ω Δ (Play.ask c.1 c.2 : M Nat) fun v _ an => v ∈ an := fun σ g _ k v f _ =>
  k v { σ with ans := v :: σ.ans } ⟨⟨f, g.2⟩, fun _ h => .tail _ h, fun _ h => h, fun _ => .inl⟩ fun _ _ _ t => t (.head _)
theorem lookup_ans {an : List Nat} {c : Call} : ∀ {D : List Call} {vs : List Nat},
    List.Forall₂ (fun _ v => v ∈ an) D vs → c ∈ D → ((D.zip vs).lookup c).getD 0 ∈ an
  | _, _, .nil, m => by simp at m
  | d :: D, v :: vs, .cons h t, m => by
    by_cases e : c = d
    · simpa [e] using h
    · rw [List.zip_cons_cons, List.lookup_cons, beq_false_of_ne e]
      exact lookup_ans t ((List.mem_cons.1 m).resolve_left e)
theorem Rn.askAll (D) : Rn ω Δ (askAll D) fun H _ an => ∀ c ∈ D, c.val H ∈ an :=
  (Rn.each D fun c _ => .ask c).bind fun _ => .pure fun _ _ h _ m => lookup_ans h m
abbrev Tt {α} : α → Fs → List Nat → Prop := fun _ _ _ => True
theorem Rn.memT (x l) : Rn ω Δ (memT x l) Tt := (Rn.each l fun y _ => .eqT x y).bind fun _ => .pure (by intros; trivial)
theorem Rn.nodupT : ∀ l, Rn ω Δ (nodupT l) Tt
  | [] => .pure (by intros; trivial)
  | x :: l => (Rn.memT x l).bind fun _ => (Rn.nodupT l).bind fun _ => .pure (by intros; trivial)
theorem Rn.acceptT (K ch k N) : Rn ω Δ (acceptT P K ch k N) Tt :=
  (Rn.eqT _ _).bind fun _ => (Rn.memT _ _).bind fun _ => (Rn.each _ fun _ _ => .eqT _ _).bind fun _ => .pure (by intros; trivial)
theorem Rn.evidT (ch N) : Rn ω Δ (evidT P ch N) Tt :=
  (Rn.each _ fun _ _ => .memT _ _).bind fun _ => (Rn.each _ fun _ _ => .memT _ _).bind fun _ => .pure (by intros; trivial)
theorem Rn.proveT (E' : Env U T) (e ch ℓ fee) : Rn ω Δ (proveT P E' e ch ℓ fee) Tt :=
  (Rn.each _ fun _ _ => .acceptT _ _ _ _).bind fun _ => (Rn.each _ fun _ _ => Rn.each _ fun _ _ => .evidT _ _).bind fun _ =>
    .pure (by intros; trivial)
theorem f2_left {α β} {R : α → β → Prop} {a} : ∀ {l l'}, List.Forall₂ R l l' → a ∈ l → ∃ b ∈ l', R a b
  | _, _, .nil, m => by simp at m
  | _, _, .cons h t, m => (List.mem_cons.1 m).elim (fun e => ⟨_, .head _, e ▸ h⟩)
      fun m => have ⟨b, c, d⟩ := f2_left t m; ⟨b, .tail _ c, d⟩
theorem f2_uniq {α β} {R : α → β → Prop} (u : ∀ a b b', R a b → R a b' → b = b') :
    ∀ {l a b}, List.Forall₂ R l a → List.Forall₂ R l b → a = b
  | _, _, _, .nil, .nil => rfl
  | _, _, _, .cons h t, .cons h' t' => by rw [u _ _ _ h h', f2_uniq u t t']
theorem Rn.okT (K q) : Rn ω Δ (okT P K q) fun r fs _ => r = true → (1 ≤ q.n ∧ q.n ≤ P.nmax ∧ q.vb.natAbs ≤ P.M) ∧
    ∀ x ∈ q.ins, (x.2.pk, (K.full .h x.1 x.2).pk .h) ∈ fs :=
  (Rn.nodupT _).bind fun _ => (Rn.each _ fun _ _ => .eqT _ _).bind fun _ => .pure fun _ _ h _ r => by
    have r := of_decide_eq_true r
    refine ⟨⟨r.1, r.2.1, r.2.2.1⟩, fun x m => ?_⟩
    obtain ⟨b, mb, g⟩ := f2_left h m
    exact g (List.all_eq_true.1 r.2.2.2.2.2.2.2.2.1 b mb)

/-- these words are values of the calls of the check -/
theorem outs_calls {H : Hash Nat} {x : Inst} {w : Wit} (v : V P H x w) {o} (m : o ∈ x.outs) :
    ∃ c ∈ w.calls P H x, o = c.val H := by
  obtain ⟨-, v2, v3, -, v5, v6, -⟩ := v
  simp only [Inst.outs, List.mem_append, List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false] at m
  rcases m with (rfl | rfl | ⟨p, m, e⟩) | m
  · exact ⟨(.cell, [_, _]), by simp [Wit.calls, Opening.calls], v2.2.2.symm⟩
  · exact ⟨(.cell, [_, _]), by simp [Wit.calls, Opening.calls], v3.2.symm⟩
  · rw [v6] at m; obtain ⟨a, ha, rfl⟩ := List.mem_map.1 m
    have : ∀ c ∈ a.calls H w.ρ [x.e, x.e + 1], c ∈ w.calls P H x := fun c hc =>
      List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨a, ha, hc⟩))
    cases a <;> rcases e with rfl | rfl <;>
      exact ⟨(_, _), this _ (by simp [Act.calls, Full.calls, Tri.calls, Act.tri]), rfl⟩
  · obtain ⟨l, hl, rfl⟩ : ∃ l, x.last = some l ∧ l.2 = o := by simpa using m
    exact ⟨(.cm, _), by simp [Wit.calls, hl, Tri.calls], (v5.2.2 l hl).2.2.2⟩

def zkey (e : Entry U T) : Option (Fin U) × Nat :=
  match e.z with | .atom j => (none, j / 2) | .w v => (some e.a, v) | _ => (none, 0)
def Req.nums (q : Req T) := (q.ins.map (·.1), q.outs.map (·.2), q.w, q.cap, q.vb, q.id, q.eb, q.ext, q.text)
def ekey (e : Entry U T) := (zkey e, e.q.nums)
theorem flat_inj {α β γ} {f : α → List β} {g : α → γ} {k} (l : ∀ a, (f a).length = k) (i : ∀ a b, f a = f b → g a = g b) :
    ∀ {a b : List α} {r s}, a.length = b.length → a.flatMap f ++ r = b.flatMap f ++ s → a.map g = b.map g ∧ r = s
  | [], [], _, _, _, e => ⟨rfl, e⟩
  | x :: a, y :: b, _, _, h, e => by
    simp only [List.flatMap_cons, List.append_assoc] at e
    obtain ⟨e1, e2⟩ := List.append_inj e (by rw [l, l])
    have := flat_inj l i (Nat.succ.inj h) e2
    exact ⟨by simp [i _ _ e1, this.1], this.2⟩
theorem nums_inj {L ans n} (F : Fix ω L ans n) {q q' : Req T} (e : q.args.map n = q'.args.map n) : q.nums = q'.nums := by
  have w : ∀ v : Nat, n (v : T) = .w v := F.w
  simp only [Req.args, nats, List.map_cons, List.map_append, List.map_flatMap, List.append_assoc, List.cons_append,
    List.cons.injEq, w, Tm.w.injEq, List.map_nil, List.nil_append, List.map_map, Function.comp_def] at e
  obtain ⟨a, e⟩ := flat_inj (k := 5) (g := (·.1)) (fun _ => rfl) (fun _ _ e => Tm.w.inj (List.cons.inj e).1) e.1 e.2
  rw [List.cons.injEq, Tm.w.injEq] at e
  obtain ⟨b, e⟩ := flat_inj (k := 2) (g := (·.2)) (fun _ => rfl) (fun _ _ e => by simpa using (List.cons.inj e).2) e.1 e.2
  simp only [List.cons.injEq, Tm.w.injEq] at e
  obtain ⟨-, e1, e2, e3, e4, e5, e6, e7, e⟩ := e
  obtain ⟨c, d⟩ := List.append_inj e (by simpa using e7)
  have inj := List.map_injective_iff.2 (show Function.Injective fun v : Nat => (Tm.w v : T) from fun _ _ => Tm.w.inj)
  simp only [Req.nums, a, b, e1, e2, e5, e6, inj c, inj (List.cons.inj d).2, show q.vb = q'.vb by omega]
structure Rec (P : Params) (E' : Env U T) (fs : Fs) (e : Entry U T) (Y : Form) : Prop where
  eff : Y.eff = ⟨e.q.n, e.q.vb, e.q.id, e.q.ext, e.q.text, Y.eff.A⟩
  A : List.Forall₂ (fun x v => (x, .w v) ∈ fs) (e.eff P E').A Y.eff.A
  pairs : List.Forall₂ (fun x v => (x.1, .w v.1) ∈ fs ∧ (x.2, .w v.2) ∈ fs) (e.pairs P E' Y.e) Y.pairs
  cms : (((e.change P E' Y.fee).tri .h).cm .h, .w Y.cms) ∈ fs
def Dec (E' : Env U T) (fs : Fs) (e : Entry U T) : Prop := ∃ mask ord, e.dec = decT mask ord ∧
  (e.co E' 7 0, .w mask) ∈ fs ∧ List.Forall₂ (fun i v => (e.co E' 0 i, .w v) ∈ fs) (List.range e.q.n) ord
structure Inv (P : Params) (E' : Env U T) (ω : K Tag Nat → Nat) (tr : Tape U) (h : Hon U T) (B : Box) (σ : Sg)
    (log : List (Ev U)) : Prop where
  good : σ.Good ω
  drawn : ∀ x ∈ σ.L, (∃ ev ∈ log, x.1 ∈ ev.terms P E') ∨ Stolen P E' h.plans tr x.1
  shown : ∀ ev ∈ log, ev.Ok P E' h.plans ∧ ev.Of P E' h.plans tr ∧ ∀ x ∈ ev.terms P E', ∃ v, (x, .w v) ∈ σ.fs
  cor : ∀ a, .corrupt a ∈ log → a ∈ h.corrupt
  dis : ∀ a ∈ h.chosen, a ∉ h.corrupt
  z : ∀ e ∈ h.plans, ∃ q z r, ((.plan e.a q z, r) ∈ tr ∧ e.q.nums = q.nums) ∧ e.z = z.get E' ∧ ∀ v, z = .chosen v → e.a ∈ h.chosen
  nd : ∀ e ∈ h.plans, Dec E' σ.fs e
  ins : ∀ e ∈ h.plans, (1 ≤ e.q.n ∧ e.q.n ≤ P.nmax ∧ e.q.vb.natAbs ≤ P.M) ∧ (PkOk E' e.q.pks ∧ ∀ x ∈ e.q.outs, PkOk E' x.1) ∧
    ∀ x ∈ e.q.ins, NoteOk P E' h.plans x.2 ∧ (x.2.pk, pkOf E' e.a x.1) ∈ σ.fs
  rel : ∀ p Y an, Released tr p Y an → ∃ e, h.plans[p]? = some e ∧ Rec P E' σ.fs e Y ∧ ∃ t, (Y.eff.a 0, 0, t) ∈ B.s
  bv : ∀ x ∈ B.v, (∃ p Y an, Released tr p Y an ∧ ∃ j < Y.eff.c, x = Y.inst P an j) ∨ ∀ w ∈ x.outs, w ∈ σ.ans
  bs : ∀ x ∈ B.s, (∃ e ∈ h.plans, ∃ j, ((e.op P E' j).desc .h, .w x.1) ∈ σ.fs ∧ ((e.eff P E').tx .h, .w x.2.2) ∈ σ.fs) ∨
    x.1 ∈ σ.ans
  said : Fits P E' (fun x v => (x, .w v) ∈ σ.fs) tr h.plans
variable {tr : Tape U} {h : Hon U T} {B : Box} {σ : Sg} {log : List (Ev U)}
theorem Sg.Good.val (g : σ.Good ω) {x v} (m : (x, .w v) ∈ σ.fs) : σ.n x = .w v := (g.2 _ m).1.trans (g.1.w v)
theorem zkey_get {e : Entry U T} {z : ZName} (q : e.z = z.get E) : zkey e = z.key e.a := by
  cases z <;> simp only [zkey, q, ZName.get, envT, ZName.key]
  congr 1; omega
theorem Inv.pre (I : Inv P E ω tr h B σ log) (ns : ∀ p r, (.steal p, r) ∉ tr) : Pre P E ω σ.L σ.ans σ.n h.plans log where
  fix := I.good.1
  drawn x m := (I.drawn x m).resolve_right fun ⟨_, p, r, g, _⟩ => ns p r g
  shown ev m := ⟨(I.shown ev m).1, fun x hx => by
    obtain ⟨v, g⟩ := (I.shown ev m).2.2 x hx; rw [Kn, I.good.val g]; trivial⟩
  z e he := by
    obtain ⟨_, z, _, _, q, c⟩ := I.z e he
    cases z with
    | fresh i => exact .inl ⟨i, q⟩
    | chosen v => exact .inr fun m => I.dis _ (c v rfl) (I.cor _ m)
  ins e he := ⟨(I.ins e he).1.1, fun x hx => ((I.ins e he).2.2 x hx).imp_right fun m => (I.good.2 _ m).1⟩
/-- e has had a job or was stolen -/
def Tch (ps : List (Entry U T)) (tr : Tape U) (e : Entry U T) : Prop := ∃ p, ps[p]? = some e ∧
  ∃ j r, (.job p j, r) ∈ tr ∨ (.jobS p j, r) ∈ tr ∨ (.steal p, r) ∈ tr
def Vis (h : Hon U T) (tr : Tape U) : Ev U → Prop
  | .corrupt a => a ∈ h.corrupt | .job e _ | .jobS e _ => Tch h.plans tr e | _ => True
theorem Inv.seen (hP : P.Ok) (I : Inv P E ω tr h B σ log) {d} (m : d ∈ σ.L) : d.1.IsW ∨
    (∃ ev : Ev U, ev.Ok P E h.plans ∧ Vis h tr ev ∧ d.1 ∈ ev.terms P E) ∨
    ∃ e j, Tch h.plans tr e ∧ d.1 = e.co E 6 j := by
  rcases I.drawn d m with ⟨ev, m, t⟩ | ⟨e, p, r, g, q, t⟩
  · refine .inr (.inl ⟨ev, (I.shown ev m).1, ?_, t⟩)
    have o := (I.shown ev m).2.1
    cases ev <;> try trivial
    · obtain ⟨p, r, a, b⟩ := o; exact ⟨p, b, _, r, .inl a⟩
    · obtain ⟨p, r, a, b⟩ := o; exact ⟨p, b, _, r, .inr (.inl a)⟩
    · exact I.cor _ m
  · have he := List.mem_of_getElem? q
    have tc : Tch h.plans tr e := ⟨p, q, 0, r, .inr (.inr g)⟩
    obtain ⟨n, pk, ins⟩ := I.ins e he
    generalize d.1 = x at *
    have op : ∀ N, NoteOk P E h.plans N → x = N.pk ∨ x = N.rcm →
        ∃ ev : Ev U, ev.Ok P E h.plans ∧ Vis h tr ev ∧ x ∈ ev.terms P E := fun N o u =>
      ⟨.opn N, o, trivial, by rcases u with rfl | rfl <;> simp [Ev.terms]⟩
    have nt : ∀ l, x ∈ (nats l : List T) → x.IsW := fun l g => by
      rcases List.mem_cons.1 g with rfl | g
      · trivial
      · obtain ⟨_, _, rfl⟩ := List.mem_map.1 g; trivial
    simp only [Entry.steal, Eff.args, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at t
    rcases t with (((t | ⟨c, hc, t⟩) | ⟨c, hc, t⟩) | ((t | t) | t) | t) | rfl
    · exact .inl (nt _ t)
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hc
      have hj := List.mem_range.1 hj
      simp only [DCell.ser, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at t
      rcases t with ((⟨a, ha, t⟩ | t) | rfl) | t
      · simp only [dcell, items, chunk_map', List.map_map] at ha
        obtain ⟨⟨y | y, i⟩, hy, rfl⟩ := List.mem_map.1 ha
        · exact .inr (.inl (op _ (ins y (at_ins hy)).1 t))
        · exact .inr (.inl (op (e.note E i y) ⟨pk.2 y (by simpa using List.mem_of_getElem? (at_acts hy)),
            .inr ⟨e, he, .inl ⟨i, y, at_acts hy, rfl⟩⟩⟩ t))
      · exact .inr (.inl ⟨.jobS e j, ⟨he, hj⟩, tc,
          List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ t))⟩)
      · exact .inr (.inr ⟨e, j, tc, rfl⟩)
      · refine .inr (.inl (op (e.chg P E 0) ⟨pk.1, .inr ⟨e, he, .inr ⟨0, rfl⟩⟩⟩ ?_))
        simp only [dcell] at t; split at t <;> simp at t; exact t
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hc
      exact .inr (.inl ⟨.job e j, ⟨he, List.mem_range.1 hj⟩, tc,
        List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ t))⟩)
    · rcases t with rfl | rfl | rfl | rfl <;> exact .inl trivial
    · exact .inl (nt _ t)
    · exact .inl (nt _ t)
    · exact .inr (.inl ⟨.release e [] 0 0, he, trivial, List.mem_append_left _ (List.mem_append_left _ t)⟩)
    · exact .inr (.inl ⟨.jobS e 0, ⟨he, c_pos hP n.1⟩, tc, List.mem_append_right _ (.head _)⟩)
theorem Inv.row (hP : P.Ok) (I : Inv P E ω tr h B σ log) {x} (w : ¬ x.IsW) (o : ¬ Opened σ.n x) (k : Kn σ.n x) :
    ∃ y, Same σ.n x y ∧ ((∃ ev : Ev U, ev.Ok P E h.plans ∧ Vis h tr ev ∧ (Row P E h.plans ev y ∨ Extra P E ev y)) ∨
      ∃ e j, Tch h.plans tr e ∧ y = e.co E 6 j) := by
  obtain ⟨d, m, s⟩ := I.good.1.handle w o k
  have nw : ¬ d.1.IsW := fun g => by obtain ⟨v, e⟩ := isW_iff.1 g; rw [e] at s; cases x <;> exact s.elim
  exact ⟨_, s, ((I.seen hP m).resolve_left nw).imp_left fun ⟨ev, a, b, c⟩ => ⟨ev, a, b, (listed_row hP a
    (fun e he => ⟨(I.ins e he).1.1, fun x hx => ((I.ins e he).2.2 x hx).1⟩) c).resolve_left nw⟩⟩
theorem Inv.atom (hP : P.Ok) (I : Inv P E ω tr h B σ log) {i} (k : Kn σ.n (.atom i)) : ∃ a ∈ h.corrupt, i = 2 * a := by
  obtain ⟨y, s, ⟨ev, -, v, r | r⟩ | ⟨_, _, _, rfl⟩⟩ := I.row hP id id k
  · rows r s; exact ⟨_, v, s⟩
  · rows r s
  · exact s.elim
theorem Inv.key2 (hP : P.Ok) (I : Inv P E ω tr h B σ log) {x c} (hc : c ≠ 5) (k : Kn σ.n (.h .key [x, .w c])) :
    Kn σ.n x := by
  by_contra u
  obtain ⟨y, s, ⟨ev, -, v, r | r⟩ | ⟨_, _, _, rfl⟩⟩ := I.row hP id (fun o => u (op2.1 o).1) k
  · rows r s <;> first | exact hc (wi I.good.1 (sm2.1 s).2.2) | exact absurd (congrArg List.length s.2) (by simp)
  · rows r s; exact hc (wi I.good.1 (sm2.1 s).2.2)
  · exact absurd s.1 (by decide)
theorem Inv.odd (hP : P.Ok) (I : Inv P E ω tr h B σ log) (i) : ¬ Kn σ.n (.atom (2 * i + 1)) := fun k => by
  obtain ⟨_, _, q⟩ := I.atom hP k; omega
theorem Inv.vr (hP : P.Ok) (I : Inv P E ω tr h B σ log) {a} (c : a ∈ h.chosen) : ¬ Kn σ.n (vr E a) := fun k => by
  obtain ⟨b, m, q⟩ := I.atom hP (I.key2 hP (by decide) k)
  exact I.dis a c ((show b = a from Fin.ext (by omega)) ▸ m)
theorem Inv.key (hP : P.Ok) (I : Inv P E ω tr h B σ log) {e e'} (he : e ∈ h.plans) (he' : e' ∈ h.plans)
    (s : Same σ.n (e.co E 0 0) (e'.co E 0 0)) : ekey e = ekey e' := by
  have F := I.good.1
  obtain ⟨_, z, _, _, q, c⟩ := I.z e he
  obtain ⟨_, z', _, _, q', c'⟩ := I.z e' he'
  obtain ⟨s1, s2⟩ := List.cons.inj s.2
  refine Prod.ext ?_ (nums_inj F (List.append_inj' ((List.map_append ..).symm.trans
    ((List.cons.inj s2).2.trans (List.map_append ..))) rfl).1)
  show zkey e = zkey e'
  have s2 : σ.n (z.get E) = σ.n (z'.get E) := q ▸ q' ▸ (List.cons.inj s2).1
  have odd := I.odd hP
  rw [zkey_get q, zkey_get q']
  cases z <;> cases z'
  · have : 2 * _ + 1 = 2 * _ + 1 := F.inj' (odd _) s2
    simp only [ZName.key]; congr 1; omega
  · exact (F.inj' (odd _) s2).elim
  · exact (F.inj' (odd _) s2.symm).elim
  · have nc := I.vr hP (c _ rfl)
    have a := (sm2.1 (F.inj' (fun k => nc (I.key2 hP (c := 3) (by decide) k)) s1)).2.1
    have : 2 * e.a.1 = 2 * e'.a.1 := F.inj id id id id (sm2.1 (F.inj' nc a)).2.1
    rw [wi F s2, show e.a = e'.a from Fin.ext (by omega)]
theorem Inv.lit (I : Inv P E ω tr h B σ log) {e e'} (he : e ∈ h.plans) (he' : e' ∈ h.plans)
    (a : e.a = e'.a) (q : e.q = e'.q) (z : e.z = e'.z) : e = e' := by
  obtain ⟨m, o, d, b, c⟩ := I.nd e he; obtain ⟨m', o', d', b', c'⟩ := I.nd e' he'
  have u : ∀ x v v', (x, .w v) ∈ σ.fs → (x, .w v') ∈ σ.fs → v = v' := fun x v v' a b =>
    Tm.w.inj ((I.good.val a).symm.trans (I.good.val b))
  cases e; cases e'; cases a; cases q; cases z; cases d; cases d'
  have : o = o' := by refine f2_uniq ?_ c c'; exact fun _ _ _ => u _ _ _
  rw [u _ _ _ b b', this]
theorem Fits.ent {R} : ∀ {tr : Tape U} {ps}, Fits P E R tr ps → ps.length = (asks tr).length ∧ ∀ (p : Nat) e,
    ps[p]? = some e → ∃ x, (asks tr)[p]? = some x ∧ e.a = x.1 ∧ e.q = x.2.1.get P E ⟨ps.take p, [], []⟩ ∧ e.z = x.2.2.get E
  | [], _, f => by cases f; exact ⟨rfl, nofun⟩
  | (m, r) :: tr, ps', ⟨ps, f, a, _⟩ => by
    obtain ⟨l, g⟩ := Fits.ent f
    split at a
    · obtain ⟨d, rfl⟩ := a
      refine ⟨by simp [asks, l], fun p e q => ?_⟩
      by_cases c : p < ps.length
      · rw [List.getElem?_append_left c] at q
        simp only [asks, List.getElem?_append_left (l ▸ c), List.take_append_of_le_length c.le]; exact g p e q
      · obtain rfl : p = ps.length := by have := (List.getElem?_eq_some_iff.1 q).1; simp at this; omega
        simp at q; subst q
        exact ⟨_, by simp [asks, l]; rfl, rfl, by simp, rfl⟩
    · rename_i n; subst a; rw [asks]; exacts [⟨l, g⟩, by rintro _ _ _ _ ⟨⟩; exact n _ _ _ _ rfl rfl]
theorem Inv.twin (I : Inv P E ω tr h B σ log) {p p' : Nat} {e e'} (q : h.plans[p]? = some e) (q' : h.plans[p']? = some e')
    (t : Twin tr p p') : e = e' := by
  rcases t with rfl | ⟨x, a, b, c⟩
  · exact Option.some.inj (q.symm.trans q')
  obtain ⟨_, d, a1, a2, a3⟩ := I.said.ent.2 p e q; obtain ⟨_, d', b1, b2, b3⟩ := I.said.ent.2 p' e' q'
  cases a.symm.trans d; cases b.symm.trans d'
  refine I.lit (List.mem_of_getElem? q) (List.mem_of_getElem? q') (a1.trans b1.symm) ?_ (a3.trans b3.symm)
  rw [a2, b2, Ask.get, Ask.get]; congr 1
  refine List.map_congr_left fun y m => ?_
  have := c y m
  cases g : y.2 <;> simp only [g, NoteName.Below, lt_min_iff] at this <;>
    simp only [NoteName.get, List.getElem?_take, this, if_true]
theorem Inv.solo (I : Inv P E ω tr h B σ log) {p p' : Nat} {e e'} (s : Solo tr p) (q : h.plans[p]? = some e)
    (q' : h.plans[p']? = some e') (k : ekey e = ekey e') : Twin tr p p' := by
  obtain ⟨x, d, a1, a2, a3⟩ := I.said.ent.2 p e q; obtain ⟨x', d', b1, b2, b3⟩ := I.said.ent.2 p' e' q'
  refine s p' x x' d d' ?_
  rw [ekey, ekey, zkey_get a3, zkey_get b3, a1, a2, b1, b2] at k
  simpa [Req.nums, Ask.nums, Ask.get, Function.comp_def] using k
theorem Inv.one (hP : P.Ok) (I : Inv P E ω tr h B σ log) {p : Nat} {e} (s : Solo tr p) (q : h.plans[p]? = some e)
    {e'} (he' : e' ∈ h.plans) (g : Same σ.n (e.co E 0 0) (e'.co E 0 0)) : e = e' :=
  have ⟨_, q'⟩ := List.mem_iff_getElem?.1 he'
  I.twin q q' (I.solo s q q' (I.key hP (List.mem_of_getElem? q) he' g))
theorem Inv.one' (hP : P.Ok) (I : Inv P E ω tr h B σ log) (c : NoAlias E σ.n h.plans) {e e'} (he : e ∈ h.plans)
    (he' : e' ∈ h.plans) (s : Same σ.n (e.co E 0 0) (e'.co E 0 0)) : e = e' := by
  refine I.lit he he' (c e he e' he' s).1 (c e he e' he' s).2 ?_
  · have k : zkey e = zkey e' := congrArg Prod.fst (I.key hP he he' s)
    obtain ⟨_, z, _, _, q, -⟩ := I.z e he; obtain ⟨_, z', _, _, q', -⟩ := I.z e' he'
    rw [zkey_get q, zkey_get q'] at k; rw [q, q']
    cases z <;> cases z' <;> simp [ZName.key] at k <;> simp [k]
theorem Inv.toLog (hP : P.Ok) (I : Inv P E ω tr h B σ log) (ns : ∀ p r, (.steal p, r) ∉ tr)
    (c : (∀ p, Solo tr p) ∨ NoAlias E σ.n h.plans) : Log P E ω σ.L σ.ans σ.n h.plans log :=
  ⟨I.pre ns, fun _ he _ he' s => c.elim (fun c => have ⟨p, q⟩ := List.mem_iff_getElem?.1 he; I.one hP (c p) q he' s)
    fun c => I.one' hP c he he' s⟩
/-- descriptors of a plan without job or Steal are not open, and are one node only with themselves -/
theorem Inv.shut (hP : P.Ok) (I : Inv P E ω tr h B σ log) {e} (he : e ∈ h.plans)
    (one : ∀ {e'}, e' ∈ h.plans → Same σ.n (e.co E 0 0) (e'.co E 0 0) → e = e') (nt : ¬ Tch h.plans tr e) (j) :
    ¬ Opened σ.n ((e.op P E j).desc .h) ∧ ∀ e' ∈ h.plans, ∀ j',
      Same σ.n ((e.op P E j).desc .h) ((e'.op P E j').desc .h) → e = e' ∧ j = j' := by
  have F := I.good.1
  have mem : ∀ {e'}, Tch h.plans tr e' → e' ∈ h.plans := fun ⟨_, q, _⟩ => List.mem_of_getElem? q
  have ζ : ¬ Kn σ.n (e.co E 6 j) := fun k => by
    obtain ⟨y, s, ⟨ev, -, v, r | r⟩ | ⟨e', _, t, rfl⟩⟩ := I.row hP id (fun o => by
      obtain ⟨_, z, _, _, q, c⟩ := I.z e he
      cases z with
      | fresh i => exact I.odd hP i (show Kn σ.n (ZName.get E (.fresh i)) from q ▸ o e.z (.tail _ (.head _)))
      | chosen v => exact I.vr hP (c v rfl) (I.key2 hP (c := 3) (by decide) (o _ (.head _)))) k
    · rows r s <;> (have := (same_co F s).2; omega)
    · rows r s
    · exact nt (one (mem t) (same_co F s).1 ▸ t)
  have g : ∀ {e' j'}, e' ∈ h.plans → Same σ.n (e.γ P E j) (e'.γ P E j') → e = e' ∧ j = j' := fun m s =>
    (same_co F (F.inj' ζ (sm3.1 s).2.1)).imp (one m) fun _ => by omega
  have γ : ¬ Kn σ.n (e.γ P E j) := fun k => by
    obtain ⟨y, s, ⟨ev, -, v, r | r⟩ | ⟨e', _, t, rfl⟩⟩ := I.row hP id (fun o => ζ (op3.1 o).1) k
    · rows r s <;> exact nt ((g (mem v) s).1 ▸ v)
    · rows r s
    · exact absurd s.1 (by decide)
  have rk : ¬ Kn σ.n (e.op P E j).rk := fun k => by
    obtain ⟨y, s, ⟨ev, -, v, r | r⟩ | ⟨e', _, t, rfl⟩⟩ := I.row hP id (fun o => γ (op_rk.1 o).1) k
    · rows r s; exact nt ((g (mem v) (F.inj' γ (List.cons.inj s.2).1)).1 ▸ v)
    · rows r s
    · exact absurd s.1 (by decide)
  exact ⟨fun o => rk (op2.1 o).1, fun e' m j' s => g m (F.inj' γ (List.cons.inj (F.inj' rk (sm2.1 s).2.1).2).1)⟩

theorem pairs_eq (hP : P.Ok) (e : Entry U T) (f) : e.pairs P E f =
    (order (E).H ((E).K e.a) e.q e.z e.dec).map fun y => (actOf e E y).pair .h (e.ρ E) f := by
  have : (order (E).H ((E).K e.a) e.q e.z e.dec).length ≤ e.q.c P * P.C := by
    have := Nat.div_add_mod (e.q.n + P.C - 1) P.C
    have := Nat.mod_lt (e.q.n + P.C - 1) hP.C
    simp only [order, List.length_insertionSort, List.length_zipIdx, List.length_append, List.length_map]
    rw [Nat.mul_comm, Req.c]; unfold Req.n at *; omega
  rw [← chunks_eq this, List.map_flatMap]
  simp only [Entry.pairs, Entry.plan, plan, List.flatMap_map]
  exact List.flatMap_congr fun j _ => (congrArg (List.map _) (cell_acts e j)).trans List.map_map
theorem Rec.c {fs e Y} (r : Rec P E fs e Y) : Y.eff.c = e.q.c P := by simpa [eff_A, Eff.c] using r.A.length_eq.symm
theorem Rec.a {fs e Y j} (r : Rec P E fs e Y) (hj : j < Y.eff.c) : ((e.op P E j).desc .h, .w (Y.eff.a j)) ∈ fs := by
  have := r.A.get (i := j) (r.A.length_eq ▸ hj) hj
  simpa [eff_A, Eff.a, List.getD, show j < Y.eff.A.length from hj] using this
theorem Rec.outs (hP : P.Ok) {fs e Y an j w} (r : Rec P E fs e Y) (hj : j < Y.eff.c) (m : w ∈ (Y.inst P an j).outs) :
    (∃ j, ((e.op P E j).desc .h, .w w) ∈ fs) ∨ ∃ t a, t ≠ .cell ∧ (.h t a, .w w) ∈ fs := by
  simp only [Inst.outs, List.mem_append, List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false] at m
  rcases m with (rfl | rfl | ⟨p, m, q⟩) | m
  · exact .inl ⟨_, r.a (Nat.mod_lt _ (by omega))⟩
  · exact .inl ⟨_, r.a hj⟩
  · obtain ⟨x, hx, g⟩ := f2_left r.pairs.flip (List.mem_of_mem_drop (List.mem_of_mem_take m))
    rw [pairs_eq hP] at hx
    obtain ⟨⟨y | y, i⟩, _, rfl⟩ := List.mem_map.1 hx <;> rcases q with rfl | rfl
    exacts [.inr ⟨_, _, by decide, g.1⟩, .inr ⟨_, _, by decide, g.2⟩, .inr ⟨_, _, by decide, g.1⟩, .inr ⟨_, _, by decide, g.2⟩]
  · have : w = Y.cms := by simp only [Form.inst] at m; split at m <;> simp_all
    exact .inr ⟨_, _, by decide, this ▸ r.cms⟩
open Classical in
noncomputable def relsOf (Tw : Nat → Nat → Prop) (tr : Tape U) (p : Nat) : List (Nat × Form × Nat) := tr.filterMap fun
  | (.release p' _ _ _, .form Y an) => if Tw p p' then some (p, Y, an) else none | _ => none
theorem mem_rels {Tw p r} : r ∈ relsOf Tw tr p ↔ r.1 = p ∧ ∃ p', Tw p p' ∧ Released tr p' r.2.1 r.2.2 := by
  simp only [relsOf, List.mem_filterMap, Released]
  constructor
  · rintro ⟨x, m, e⟩; split at e
    · split at e <;> cases e; exact ⟨rfl, _, ‹_›, _, _, _, m⟩
    · cases e
  · rintro ⟨rfl, _, t, _, _, _, m⟩; exact ⟨_, m, by simp [t]⟩
theorem Inv.release_words' (hP : P.Ok) (I : Inv P E ω tr h B σ log) {Tw} {p : Nat} (so : ∀ e, h.plans[p]? = some e →
    (∀ p' e', h.plans[p']? = some e' → (Tw p p' ↔ e = e')) ∧
    ∀ {e'}, e' ∈ h.plans → Same σ.n (e.co E 0 0) (e'.co E 0 0) → e = e') : ReleaseWordsAt P Tw tr B p := by
  intro Y an X a nj n1 hv rX ⟨w, wY, wX⟩
  have F := I.good.1
  obtain ⟨e, ep, recX, -⟩ := I.rel p X a rX
  have he := List.mem_of_getElem? ep
  have idx : ∀ p', h.plans[p']? = some e → Tw p p' := fun p' q => ((so e ep).1 p' e q).2 rfl
  have sh := I.shut hP he (so e ep).2 fun ⟨p', q, j, r, t⟩ =>
    have nj := nj p' (idx p' q) j r; t.elim nj.1 fun t => t.elim nj.2.1 nj.2.2
  have shut := fun j => (sh j).1
  let Hd := fun v => ∃ j, σ.n ((e.op P E j).desc .h) = .w v
  have sm : ∀ {j v y}, σ.n ((e.op P E j).desc .h) = .w v → (y, .w v) ∈ σ.fs → ¬ y.IsW →
      Same σ.n ((e.op P E j).desc .h) y := fun {j v y} q m nw => by
    obtain ⟨d, md, s⟩ := F.handle id (shut j) (by rw [q]; trivial)
    exact s.trans' ((I.good.2 _ m).2 nw d md (by rw [I.good.val m, ← q, F.hit d md _ s])).symm'
  have rc : ∀ r ∈ relsOf Tw tr p, Rec P E σ.fs e r.2.1 := fun r m => by
    obtain ⟨_, t, rl⟩ := (mem_rels.1 m).2
    obtain ⟨e', q, g, -⟩ := I.rel _ _ _ rl; cases ((so e ep).1 _ _ q).1 t; exact g
  have u : ∀ x v v', (x, .w v) ∈ σ.fs → (x, .w v') ∈ σ.fs → v = v' := fun x v v' a b =>
    Tm.w.inj ((I.good.val a).symm.trans (I.good.val b))
  have R : Rels P (relsOf Tw tr p) Hd B.v := by
    refine ⟨fun r m => ?_, fun r m r' m' j hj j' hj' q => ⟨(mem_rels.1 m).1.trans (mem_rels.1 m').1.symm, ?_⟩,
      fun r m r' m' _ => ⟨?_, fun q => ?_⟩, fun r m j hj => ⟨j, I.good.val ((rc r m).a hj)⟩, fun x hx => ?_⟩
    · have g := rc r m; have n := (I.ins e he).1
      have a : r.2.1.eff.n = e.q.n := by rw [g.eff]
      have b : r.2.1.eff.vb = e.q.vb := by rw [g.eff]
      refine ⟨a ▸ n.1, a ▸ n.2.1, ?_, a ▸ g.c, b ▸ n.2.2⟩
      rw [← g.pairs.length_eq, pairs_eq hP, a]; simp [order, Req.n]
    · exact ((sh j).2 _ he _ (sm (I.good.val ((rc r m).a hj)) (q ▸ (rc r' m').a hj') id)).2
    · rw [(rc r m).eff, (rc r' m').eff, f2_uniq u (rc r m).A (rc r' m').A]
    · exact f2_uniq (fun x v v' a b => Prod.ext (u _ _ _ a.1 b.1) (u _ _ _ a.2 b.2)) (rc r m).pairs (q ▸ (rc r' m').pairs)
    · rcases I.bv x hx with ⟨p', Y', an', rl, j, hj, rfl⟩ | g
      · by_cases q : Tw p p'
        · exact .inl ⟨(p, Y', an'), mem_rels.2 ⟨rfl, _, q, rl⟩, j, hj, rfl⟩
        · obtain ⟨e', ep', g, -⟩ := I.rel _ _ _ rl
          refine .inr fun w m ⟨i, d⟩ => ?_
          rcases g.outs hP hj m with ⟨i', f⟩ | ⟨t, _, nt, f⟩
          · exact q (idx _ (((sh i).2 _ (List.mem_of_getElem? ep') _ (sm d f id)).1 ▸ ep'))
          · exact nt (sm d f id).1.symm
      · exact .inr fun w m ⟨i, d⟩ => F.not_ans id (shut i) d (g w m)
  obtain ⟨j, hj, rfl⟩ := Eff.mem_A.1 wX
  obtain ⟨⟨_, X', a'⟩, m, hold⟩ := ring_step hP R n1 hv ⟨_, by simp [wY], j, I.good.val (recX.a hj)⟩
  obtain ⟨rfl, p', tw, rl⟩ := mem_rels.1 m
  obtain ⟨_, _, _, t⟩ := I.rel _ _ _ rl
  have d : σ.n ((e.op P E 0).desc .h) = .w (Y.eff.a 0) := by
    rw [show Y.eff.a 0 = X'.eff.a 0 by simp only [Eff.a, hold.1]]
    exact I.good.val ((rc _ m).a ((R.n1 _ m).c_pos hP))
  have tx : ∀ t, (Y.eff.a 0, 0, t) ∈ B.s → ((e.eff P E).tx .h, .w t) ∈ σ.fs := fun t m => by
    rcases I.bs _ m with ⟨e', he', j, f, g⟩ | g
    · exact ((sh 0).2 _ he' _ (sm d f id)).1 ▸ g
    · exact (F.not_ans id (shut 0) d g).elim
  exact ⟨p', X', a', tw, rl, hold, t, fun t t' a b => u _ _ _ (tx t a) (tx t' b)⟩
theorem Inv.release_words (hP : P.Ok) (I : Inv P E ω tr h B σ log) : ReleaseWords P tr B := fun _ s => I.release_words' hP fun _ q =>
  ⟨fun _ _ q' => ⟨I.twin q q', fun e => I.solo s q q' (congrArg _ e)⟩, I.one hP s q⟩
theorem Inv.release_words_noalias (hP : P.Ok) (I : Inv P E ω tr h B σ log) (c : NoAlias E σ.n h.plans) (p) :
    ReleaseWordsAt P (fun p p' => h.plans[p]? = h.plans[p']?) tr B p := I.release_words' hP fun _ q =>
  ⟨fun _ _ q' => by simp only [q, q', Option.some.injEq], I.one' hP c (List.mem_of_getElem? q)⟩
end PrunedLedger
