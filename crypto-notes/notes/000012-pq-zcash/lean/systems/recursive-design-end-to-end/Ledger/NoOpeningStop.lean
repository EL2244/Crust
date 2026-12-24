import Ledger.NoNodeOpens
import Ledger.TermCode
import Ledger.AdmittedAdversaries
/-! The first game never stops by an opening, for early adversaries. -/
namespace PrunedLedger
open Hide KeyedHops Classical
variable {U : Nat} {P : Params} {S : Scheme Nat} {rs : List Nat}
local notation "ET" => envT (U := U) S rs
local notation "tt" => tm P (envT (U := U) S rs)
structure JW (P : Params) (S : Scheme Nat) (rs : List Nat) (g : Past U) (h : Hon U T) (G2 : Entry U T → Prop) (L : List T) : Prop where
  base : BaseFixed P S rs (· ∈ h.plans) G2 L
  len : h.plans.length = g.plans.length
  lnk : ∀ (p : Nat) x e, g.plans[p]? = some x → h.plans[p]? = some e → e.z = .atom (2 * x.2 + 1) ∧
    e.q.pks = x.1.pks.get (envT S rs) ∧ e.q.outs = x.1.outs.map fun y => (y.1.get (envT S rs), y.2)
  opd : ∀ x ∈ g.opened, ∃ e, h.plans[x.1]? = some e ∧ tm P (envT S rs) (rcId e x.2) ∈ L
  just : g.just → ∀ e, h.plans[g.plans.length - 1]? = some e → ¬ G2 e
variable {g : Past U} {h : Hon U T} {G G2 : Entry U T → Prop} {L L' : List T}
theorem BaseFixed.all (b : BaseFixed P S rs G G2 L) : BaseFixed P S rs G G L :=
  ⟨⟨fun _ => id, b.inj, b.top, fun e m => (b.ef e m).mono b.sub .rfl⟩, b.op⟩
theorem JW.next (j : JW P S rs g h G2 L) (b : BaseFixed P S rs (· ∈ h.plans) (· ∈ h.plans) L') (s : L ⊆ L') :
    JW P S rs { g with just := false } h (· ∈ h.plans) L' :=
  ⟨b, j.len, j.lnk, fun x m => (j.opd x m).imp fun _ => .imp_right (s ·), nofun⟩
theorem JW.payee (hP : P.Ok) (j : JW P S rs g h G2 L) {N y} (e : g.payee N = some y) : ∃ p e i v, N.at = some (p, i) ∧
    h.plans[p]? = some e ∧ Src e i (y.get ET) v ∧ N.get P ET h = ⟨y.get ET, v, tt (psId P e i), tt (rcId e i)⟩ := by
  have ex : ∀ {p : Nat} {x}, g.plans[p]? = some x → ∃ e, h.plans[p]? = some e := fun m =>
    ⟨_, List.getElem?_eq_getElem (j.len ▸ (List.getElem?_eq_some_iff.1 m).1)⟩
  cases N with
  | plain => cases e
  | out p i =>
    simp only [Past.payee, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
    obtain ⟨x, hx, z, hz, rfl⟩ := e
    obtain ⟨e, m⟩ := ex hx
    have d : e.q.outs[i]? = some (z.1.get ET, z.2) := by simp [(j.lnk p x e hx m).2.2, hz]
    exact ⟨p, e, some i, z.2, rfl, m, d, by simp only [NoteName.get, m, Option.bind_some, Entry.out, d]; rfl⟩
  | change p fee =>
    simp only [Past.payee, Option.map_eq_some_iff] at e
    obtain ⟨x, hx, rfl⟩ := e
    obtain ⟨e, m⟩ := ex hx
    have d := (j.lnk p x e hx m).2.1
    refine ⟨p, e, none, e.q.w - fee, rfl, m, d.symm, ?_⟩
    simp only [NoteName.get, m, Option.map_some, Option.getD_some, Entry.change, d,
      eff_a e (j.base.all.cpos (List.mem_of_getElem? m) hP)]; rfl
theorem JW.fits (hP : P.Ok) (j : JW P S rs g h G2 L) {N} (f : g.Valid N) : NoteF P S rs (· ∈ h.plans) L (N.get P ET h) := by
  rcases f with v | v
  · obtain ⟨y, v⟩ := Option.isSome_iff_exists.1 v
    obtain ⟨p, e, i, u, -, m, s, q⟩ := j.payee hP v
    have m := List.mem_of_getElem? m
    have c := j.base.all.cm m s (j.base.all.ps m hP i)
    rw [← cm_tm] at c
    rw [q]; exact ⟨((j.base.ef e m).src _ _ _ s).fm, j.base.all.ps m hP i, (j.base.all.ef e m).rc i, c⟩
  · cases N <;> cases v
    refine ⟨.w _, .w _, .w _, KnS.fm (.h _ _ ?_)⟩
    simp only [List.forall_mem_cons]
    exact ⟨.h _ _ (by simp only [List.forall_mem_cons]; exact ⟨.w _, .w _, nofun⟩), .w _, .w _, nofun⟩
theorem ShFixed.accept {a : Fin U} {k N ch} (f : NoteF P S rs G2 L N) : ShFixed P S rs G G2 L (acceptT' P ((ET).K a) ch k N) [] :=
  .seq (.eqT f.1 (fm_pk a k)) fun _ => .seq (.memT f.2.2.2 (fm_ws _)) fun _ =>
    .seq (.each0 fun s _ => .eqT (.w _) (fm_nf a k s.e f.2.2.1 f.2.1)) fun _ => .pure _
theorem kn_tree' (t) : ∀ d (l : List T), (∀ x ∈ l, KnS [] x) → KnS [] (treeT t d l)
  | d, [], _ => by cases d <;> exact .w 0
  | 0, x :: _, h => h x (.head _)
  | d + 1, x :: l, h => .h _ _ (by
      simp only [List.forall_mem_cons]
      exact ⟨kn_tree' t d _ fun y m => h y (List.mem_of_mem_take m), kn_tree' t d _ fun y m => h y (List.mem_of_mem_drop m), nofun⟩)
theorem kn_anchor (c) : KnS [] (anchorT P c) := by
  refine .h _ _ ?_
  simp only [List.forall_mem_cons, forestT]
  refine ⟨.w _, kn_tree' _ _ _ ?_, kn_tree' _ _ _ ?_, nofun⟩ <;> simp only [List.forall_mem_map] <;>
    refine fun _ _ => kn_tree' _ _ _ ?_ <;> simp only [List.forall_mem_map] <;> intro _ _
  exacts [.w _, .h _ _ (by simp only [List.forall_mem_cons]; exact ⟨.w _, .w _, nofun⟩)]
theorem rc_tm {e e' : Entry U T} {i i'} (c : tt (rcId e i) = tt (rcId e' i')) : e.z = e'.z ∧ (e = e' → i = i') := by
  have co : ∀ {r j r' j'}, e.co ET r j = e'.co ET r' j' → e.z = e'.z ∧ 8 * j + r = 8 * j' + r' := fun c => by
    have := List.cons.inj (List.cons.inj (Tm.h.inj c).2).2
    exact ⟨this.1, Tm.w.inj (List.cons.inj (List.append_inj' this.2 rfl).2).1⟩
  cases i <;> cases i' <;> refine ⟨(co c).1, fun q => ?_⟩ <;> have := (co c).2 <;> subst q <;> simp <;> omega
theorem payee_pk (y : Payee U) : PkT (U := U) P S rs (y.get ET) := by cases y; exacts [.inr ⟨_, _, rfl⟩, .inl trivial]
theorem wf_mono {G G' : Entry U T → Prop} (g : ∀ e, G e → G' e) {x : Id U} (w : x.Wf G) : x.Wf G' := by
  cases x <;> first | exact w | exact g _ w | exact ⟨g _ w.1, w.2⟩
theorem nk_coins {G' : T → Prop} {α} {x : α → T} : ∀ (l : List α) {L k}, BaseFixed P S rs G G2 L →
    (∀ a ∈ l, ∃ e r i, (Id.co e r i).Wf G ∧ x a = e.co ET r i ∧ kindT (x a) ≠ 11 ∧ G' (x a)) →
    (∀ vs L', BaseFixed P S rs G G2 L' → LeFixed P S rs G2 L L' → (∀ s ∈ L', s ∈ L ∨ G' s) → NK P S rs (k vs) G2 L') →
    NK P S rs (each (fun a => dec (x a)) l k) G2 L
  | [], _, _, b, _, h => h _ _ b .rfl fun _ => .inl
  | a :: l, L, k, b, c, h => by
    obtain ⟨e, r, i, w, q, n, g⟩ := c a (.head _)
    have h1 : ∀ e' i', G2 e' → tt (.co e r i) = tt (rcId e' i') → tt (.co e r i) ∈ L := fun e' i' _ c =>
      absurd ((q.trans c).symm ▸ kind_rc e' i') n
    show NK P S rs (.shw (x a) _) G2 L
    rw [q] at g ⊢
    exact nk_show b.toBaseCore w ((b.ef e w.1).co r i) h1 fun v => nk_coins l
      (b.add w h1 fun e' i' _ _ _ _ c => absurd ((q.trans c.symm).symm ▸ kind_rc e' i') n) (fun a m => c a (.tail _ m))
      fun vs L' b' l' s => h _ L' b' ((LeFixed.cons h1).trans l') fun y m => (s y m).elim
        (fun m => (List.mem_cons.1 m).elim (fun q => .inr (q ▸ g)) .inl) .inr

def XT (P : Params) (S : Scheme Nat) (rs : List Nat) (G G2 : Entry U T → Prop) (L : List T) (y : T) : Prop := Fm P S rs G2 L y ∨
  ∃ e, G e ∧ ¬ G2 e ∧ y = tm P (envT S rs) (.A e (e.q.c P - 1)) ∧ tm P (envT S rs) (rcId e none) ∈ L ∧ KnS L e.q.pks
def NX (P : Params) (S : Scheme Nat) (rs : List Nat) (p : Play Tag) (G G2 : Entry U T → Prop) (L : List T) : Prop :=
  ∀ E, (∀ x ∈ E, XT P S rs G G2 L x) → NO p L E
theorem NX.toNK {p} (h : NX P S rs p G G2 L) : NK P S rs p G2 L := fun E f => h E fun x m => .inl (f x m)
theorem NX.toNX (hP : P.Ok) (b : BaseFixed P S rs G G2 L) {p} (h : NK P S rs p G L) : NX P S rs p G G2 L := fun E f => h E fun x m =>
  (f x m).elim (.mono b.sub .rfl) fun ⟨e, g, _, q, _⟩ => q ▸ b.all.ps g hP none
def B1 (P : Params) (S : Scheme Nat) (rs : List Nat) (G G2 : Entry U T → Prop) (L : List T) : Prop := BaseCore P S rs G G2 L ∧
  ∀ e i y v, G e → Src e (some i) y v → tm P (envT S rs) (rcId e (some i)) ∈ L → KnS L y ∧ tm P (envT S rs) (.pad e i) ∈ L
theorem nx_id (hP : P.Ok) (b : B1 P S rs G G2 L) (x : Id U) (wx : x.Wf G) (f : XT P S rs G G2 L (tt x))
    (h : ∀ e i, G e → tt (rcId e i) = tt x → (G2 e → tt x ∈ L) ∧ ∀ l y v, i = some l → Src e i y v → KnS L y ∧ tt (.pad e l) ∈ L) {k}
    (g : ∀ v, B1 P S rs G G2 (tt x :: L) → NX P S rs (k v) G G2 (tt x :: L)) : NX P S rs (.shw (tt x) k) G G2 L := fun E fe => by
  have a := List.forall_mem_cons.2 ⟨f, fe⟩
  have h1 : ∀ e i, G2 e → tt x = tt (rcId e i) → tt x ∈ L := fun e i g c => (h e i (b.1.sub e g) c.symm).1 g
  have o : ∀ e i y v, G e → Src e (some i) y v → tt (rcId e (some i)) ∈ tt x :: L → KnS L y ∧ tt (.pad e i) ∈ L := fun e i y v g s m =>
    (List.mem_cons.1 m).elim (fun c => (h e _ g c).2 i y v rfl s) (b.2 e i y v g s)
  refine .inr ⟨b.1.stayX wx h1 fun y m => (a y m).imp_right ?_, fun v => g v ⟨b.1.add wx h1, fun e i y v g s m =>
    (o e i y v g s m).imp (.mono fun _ => .tail _) (.tail _)⟩ _ fun y m => (a y m).imp (.mono (fun _ => id) (.cons h1))
      fun ⟨e, a, b, c, d, f⟩ => ⟨e, a, b, c, .tail _ d, f.mono fun _ => .tail _⟩⟩
  rintro ⟨e, g, ng, rfl, kr, kp⟩
  exact b.1.Ax hP g ng kr kp fun i y v s m => (o e i y v g s m).2
theorem nx_known {x} (kn : KnS L x) (f : Fm P S rs G2 L x) {k} (g : ∀ v, NX P S rs (k v) G G2 L) : NX P S rs (.shw x k) G G2 L :=
  fun _ fe => .inl ⟨fun _ r => r.kn kn, fun v => g v _ (List.forall_mem_cons.2 ⟨.inl f, fe⟩)⟩
theorem nx_opn (hP : P.Ok) (j : JW P S rs g h G2 L) {N} (ok : g.Ok (.opn N)) {B k}
    (ih : ∀ r h' B' G3 L', JW P S rs (g.after (.opn N) r) h' G3 L' → NX P S rs (k (r, h', B')) (· ∈ h'.plans) G3 L') :
    NX P S rs (moveT' P S rs h B (.opn N) k) (· ∈ h.plans) G2 L := by
  obtain ⟨y, v⟩ := Option.isSome_iff_exists.1 ok.1
  obtain ⟨p, e, i, u, at', m, s, q⟩ := j.payee hP v
  have me := List.mem_of_getElem? m
  have b := j.base
  have b1 : B1 P S rs (· ∈ h.plans) G2 L := ⟨b.toBaseCore, fun e i y v => b.op e (some i) y v⟩
  have pk : ∀ {L1 K}, B1 P S rs (· ∈ h.plans) G2 L1 → (∀ a L2, B1 P S rs (· ∈ h.plans) G2 L2 → KnS L2 (y.get ET) → L1 ⊆ L2 →
      (∀ x ∈ L2, x ∈ L1 ∨ kindT x ≠ 11) → NX P S rs (K a) (· ∈ h.plans) G2 L2) →
      NX P S rs (.shw (y.get ET) K) (· ∈ h.plans) G2 L1 := fun {L1 K} b1 t => by
    cases y with
    | word x => exact nx_known (.w x) (.w x) fun a => t a L1 b1 (.w x) (fun _ m => m) fun _ => .inl
    | addr a κ =>
      exact nx_id hP b1 (.pk a κ) trivial (.inl (fm_pk a κ)) (fun e i _ c => by cases i <;> cases c) fun v b2 => t v _ b2 (.mem (.head _))
        (fun _ => .tail _) (List.forall_mem_cons.2 ⟨.inr (by decide : 0 ≠ 11), fun _ => .inl⟩)
  have id' : ∀ {e' i'}, e' ∈ h.plans → tt (rcId e' i') = tt (rcId e i) → e' = e ∧ i' = i := fun m c =>
    have := b.inj _ _ m me (rc_tm c).1; ⟨this, (rc_tm c).2 this⟩
  have sy : ∀ {y' v'}, Src e i y' v' → y' = y.get ET := fun s' => by
    cases i; exact (show _ = _ from s').trans s.symm; exact congrArg Prod.fst (Option.some.inj ((show _ = _ from s').symm.trans s))
  have h1 : G2 e → tt (rcId e i) ∈ L := fun g2 => by
    rcases ok.2 _ at' with o | ⟨o, o'⟩
    · obtain ⟨e2, m2, o⟩ := j.opd _ o; cases m.symm.trans m2; exact o
    · exact absurd g2 (j.just o _ (by rw [← o']; exact m))
  have fin : ∀ {L'} r, B1 P S rs (· ∈ h.plans) G2 L' → L ⊆ L' → KnS L' (y.get ET) → tt (rcId e i) ∈ L' → tt (psId P e i) ∈ L' →
      (∀ x ∈ L', x ∈ tt (rcId e i) :: L ∨ kindT x ≠ 11) → JW P S rs (g.after (.opn N) r) h G2 L' := fun r b' s' k' c' d' t =>
    ⟨⟨b'.1, fun e' i' y' v' m' s2 c => by
      rcases List.mem_cons.1 ((t _ c).resolve_right fun q => q (kind_rc e' i')) with c | c
      · obtain ⟨rfl, rfl⟩ := id' m' c; exact ⟨sy s2 ▸ k', d'⟩
      · exact (b.op e' i' y' v' m' s2 c).imp (.mono s') (s' ·)⟩, j.len, j.lnk, by
      simp only [Past.after, at', Option.toList_some, List.singleton_append, List.forall_mem_cons]
      exact ⟨⟨e, m, c'⟩, fun z mz => (j.opd z mz).imp fun _ => .imp_right (s' ·)⟩, j.just⟩
  cases N <;> cases at' <;> simp only [moveT', moveT, Move.shows, q]
  · rename_i i
    refine pk b1 fun a L2 b2 k2 s2 t2 => nx_known (.w u) (.w u) fun _ =>
      nx_id hP b2 (.pad e i) me (.inl ((b2.1.ef e me).pad i)) (fun e i _ c => by cases i <;> cases c) fun _ b3 =>
      nx_id hP b3 (rcId e (some i)) (rc_wf me).1 (.inl ((b3.1.ef e me).rc _)) (fun e' i' m' c => ?_) fun _ b4 => ih _ _ _ _ _
        (fin _ b4 (fun _ m => .tail _ (.tail _ (s2 m))) (k2.mono fun _ m => .tail _ (.tail _ m)) (.head _) (.tail _ (.head _))
          (List.forall_mem_cons.2 ⟨.inl (.head _), List.forall_mem_cons.2 ⟨.inr (by decide : 0 ≠ 11), fun x m => (t2 x m).imp_left (.tail _)⟩⟩))
    obtain ⟨rfl, rfl⟩ := id' m' c
    exact ⟨fun g => .tail _ (s2 (h1 g)), by rintro _ _ _ ⟨⟩ s'; exact ⟨sy s' ▸ k2.mono fun _ => .tail _, .head _⟩⟩
  · refine nx_id hP b1 (rcId e none) (rc_wf me).1 (.inl ((b.ef e me).rc _)) (fun e' i' m' c => ?_) fun _ b1 =>
      pk b1 fun a L2 b2 k2 s2 t2 => nx_known (.w u) (.w u) fun _ =>
      nx_id hP b2 (.A e (e.q.c P - 1)) me ?_ (fun e i _ c => by cases i <;> cases c) fun _ b3 =>
      nx_known (.mem (.tail _ (s2 (.head _)))) ((b3.1.ef e me).rc none) fun _ => ih _ _ _ _ _
        (fin _ b3 (fun _ m => .tail _ (s2 (.tail _ m))) (k2.mono fun _ => .tail _) (.tail _ (s2 (.head _))) (.head _)
          (List.forall_mem_cons.2 ⟨.inr (by decide : 0 ≠ 11), t2⟩))
    · obtain ⟨rfl, rfl⟩ := id' m' c; exact ⟨h1, nofun⟩
    · by_cases g2 : G2 e
      · refine .inl (b2.1.A0 g2 (fun i y' v' s' c => ?_) hP (b2.1.cpos g2 hP))
        cases i; exacts [⟨sy s' ▸ k2, nofun⟩, (b2.2 e _ y' v' me s' c).imp_right fun q _ => q]
      · exact .inr ⟨e, me, g2, rfl, s2 (.head _), (show y.get ET = _ from s) ▸ k2⟩
theorem ShFixed.allEq : ∀ l l', (∀ x ∈ l, Fm P S rs G2 L x) → ShFixed P S rs G G2 L (allEq l l') []
  | [], [], _ | [], _ :: _, _ | _ :: _, [], _ => .pure _
  | x :: l, v :: l', h => .seq (.eqT (h x (.head _)) (.w v)) fun b => by
      split; exacts [ShFixed.allEq l l' fun y m => h y (.tail _ m), .pure _]
theorem nk_move (hP : P.Ok) (j : JW P S rs g h G2 L) {m : Move U} (ok : g.Admitted m) {B k}
    (ih0 : ∀ r h' B' G3 L', JW P S rs (g.after m r) h' G3 L' → NX P S rs (k (r, h', B')) (· ∈ h'.plans) G3 L') :
    NX P S rs (moveT' P S rs h B m k) (· ∈ h.plans) G2 L := by
  have ih := fun r h' B' G3 L' j => (ih0 r h' B' G3 L' j).toNK
  have b := j.base.all
  cases m with
  | address a κ =>
    refine .toNX hP j.base (ShFixed.id (.pk a κ) trivial (fm_pk a κ) (by decide : 0 ≠ 11) L b .rfl _ fun v L' b' l s => ih _ _ _ _ _ ?_)
    have := j.next b' l.1
    exact ⟨this.base, this.len, this.lnk, this.opd, nofun⟩
  | list a κ N f =>
    exact .toNX hP j.base (nk_known (.w f) (.w f) fun _ => ShFixed.id (.nf a κ _ _ f) trivial
      (fm_nf a κ f (j.fits hP ok).2.2.1 (j.fits hP ok).2.1) (by decide : 0 ≠ 11) L b .rfl _ fun v L' b' l s => ih _ _ _ _ _ (j.next b' l.1))
  | walk p Y =>
    refine .toNX hP j.base ((?_ : ShFixed P S rs _ _ L (walkT P ET h p Y) []) L b .rfl _ fun v L' b' l s => ih _ _ _ _ _ (j.next b' l.1))
    unfold walkT; split
    · exact .pure _
    split; swap
    · exact .pure _
    rename_i e m _
    have me := List.mem_of_getElem? m
    have ef := b.ef e me
    rw [terms_eq hP e (b.cpos me hP)]
    refine .allEq _ _ (List.forall_mem_map.2 fun κ a => ?_)
    obtain ⟨ok, na⟩ := (mem_tkeys (P := P)).1 a
    cases κ with
    | A j => exact absurd rfl (na j)
    | cms => exact b.cm me (i := none) rfl (b.ps me hP none)
    | tg q t =>
      rcases ord_cases (E := ET) e ok with ⟨i, x, a, c⟩ | ⟨i, y, a, c⟩
      · have f := ef.ins x (List.mem_of_getElem? a)
        rw [rid_in c]; exact fm_nf _ _ _ f.2.2.1 f.2.1
      · rw [rid_out c]; split
        exacts [ef.pad i, b.cm me (i := some i) a (ef.pad i)]
  | credit a κ N ch =>
    exact .toNX hP j.base (ShFixed.accept (j.fits hP ok) L b .rfl _ fun v L' b' l s => ih _ _ _ _ _ (j.next b' l.1))
  | opn N => exact nx_opn hP j ok ih0
  | release p ch ℓ fee =>
    refine .toNX hP j.base ?_
    simp only [moveT']
    cases m : h.plans[p]? with
    | none => exact ih _ _ _ _ _ (j.next b fun _ m => m)
    | some e =>
      have me := List.mem_of_getElem? m
      have ef := b.ef e me
      have pv : ShFixed P S rs (· ∈ h.plans) (· ∈ h.plans) L (proveT' P ET e ch ℓ fee) [] :=
        .seq (.each0 fun x m => .accept (ef.ins x m)) fun _ => .seq (.each0 fun c m => .each0 fun N mN => by
          obtain ⟨x, mx, rfl⟩ := ((cell_ins hP e).1 c m).2 N mN
          have f := ef.ins x mx
          have c : Fm P S rs (· ∈ h.plans) L (cmIn ET e (((ET).K e.a).full (ET).H x.1 x.2)) := by
            unfold cmIn; split
            · rename_i y q; exact (ef.ins y (List.mem_of_find?_eq_some q)).2.2.2
            · rename_i q; exact absurd (decide_eq_true rfl) (List.find?_eq_none.1 q x mx)
          exact .seq (.each0 fun _ _ => .memT c (fm_ws _)) fun _ =>
            .seq (.each0 fun φ _ => .memT (fm_nf e.a x.1 φ f.2.2.1 f.2.1) (fm_ws _)) fun _ => .pure _) fun _ => .pure _
      refine pv L b .rfl _ fun v L1 b1 l1 _ => ?_
      unfold relT; split
      swap; exact ih _ _ _ _ _ (j.next b1 l1.1)
      have fa : ∀ x ∈ (e.eff P ET).A, ∃ i < e.q.c P, x = tt (.A e i) := fun x m => by
        obtain ⟨i, m1, rfl⟩ := List.mem_map.1 m; exact ⟨i, List.mem_range.1 m1, rfl⟩
      have rd : ∀ κ : Key, κ.Ok P e.q.n → ShFixed P S rs (· ∈ h.plans) (· ∈ h.plans) L (shw (tt (rid ET e (ep P ℓ) fee κ))) [] := fun κ ok => by
        suffices _ ∧ _ from (ShFixed.id _ (rid_wf me ok) this.1 this.2).weak (List.nil_subset _)
        cases κ with
        | A i => exact ⟨b.A me hP ok, (by decide : 0 ≠ 11)⟩
        | cms => exact ⟨b.cm me (i := none) rfl (b.ps me hP none), (by decide : 0 ≠ 11)⟩
        | tg q t =>
          rcases ord_cases (E := ET) e ok with ⟨i, x, a, c⟩ | ⟨i, y, a, c⟩
          · have f := ef.ins x (List.mem_of_getElem? a)
            rw [rid_in c]; exact ⟨fm_nf _ _ _ f.2.2.1 f.2.1, (by decide : 0 ≠ 11)⟩
          · rw [rid_out c]; split
            exacts [⟨ef.pad i, (by decide : 0 ≠ 11)⟩, ⟨b.cm me (i := some i) a (ef.pad i), (by decide : 0 ≠ 11)⟩]
      refine ShFixed.each (L := L) (fun x => [x]) _ (fun x m => by
        obtain ⟨i, lt, rfl⟩ := fa x m; exact .id (.A e i) me (b.A me hP lt) (by decide : 0 ≠ 11)) L1 b1 l1 _ fun A L2 b2 l2 s2 => ?_
      refine ShFixed.each0 (L := L) (fun x m => by
        rw [pairs_eq hP e _ fee] at m; obtain ⟨q, m1, rfl⟩ := List.mem_map.1 m
        exact .seq (rd _ (List.mem_range.1 m1)) fun _ => .seq (rd _ (List.mem_range.1 m1)) fun _ => .pure _)
        L2 b2 (l1.trans l2) _ fun ps L3 b3 l3 _ => ?_
      have c := rd .cms trivial
      have ce : tt (rid ET e (ep P ℓ) fee .cms) = ((e.change P ET fee).tri .h).cm .h := by
        simp only [Entry.change, eff_a e (b.cpos me hP)]; rfl
      rw [ce] at c
      refine c L3 b3 ((l1.trans l2).trans l3) _ fun _ L4 b4 l4 _ =>
        nk_known ((kn_anchor _).mono (List.nil_subset _)) (kn_anchor _).fm fun _ => ?_
      have ar : ∀ x ∈ (e.eff P ET).args, KnS L4 x ∧ Fm P S rs (· ∈ h.plans) L4 x := fun x m => by
        simp only [Eff.args, nats, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at m
        rcases m with (((rfl | rfl | rfl | rfl) | rfl | ⟨_, -, rfl⟩) | rfl | ⟨_, -, rfl⟩) | m <;> try exact ⟨.w _, .w _⟩
        refine ⟨.mem (l4.1 (l3.1 (s2 (by simpa using m)))), ?_⟩
        obtain ⟨i, lt, rfl⟩ := fa x m; exact b4.A me hP lt
      exact nk_known (.h _ _ fun x m => (ar x m).1) (.h _ _ (.inr (.inl fun x m => (ar x m).1)) fun x m => (ar x m).2) fun _ =>
        ih _ _ _ _ _ (j.next b4 (((l1.trans l2).trans l3).trans l4).1)
  | plan a q z =>
    obtain ⟨⟨i, rfl, ni⟩, ft⟩ := ok
    have nf : ∀ x ∈ (q.get P ET h).ins, NoteF P S rs (· ∈ h.plans) L x.2 := fun x m => by
      obtain ⟨y, m1, rfl⟩ := List.mem_map.1 m; exact j.fits hP (ft y m1)
    refine .toNX hP j.base (ShFixed.nodupT (L := L) _ (fun y m => by obtain ⟨x, m1, rfl⟩ := List.mem_map.1 m; exact (nf x m1).2.2.2)
      L b .rfl _ fun v1 L1 b1 l1 _ => ShFixed.each0 (L := L) (fun x m => .eqT (nf x m).1 (fm_pk a x.1)) L1 b1 l1 _ fun v2 L2 b2 l2 _ => ?_)
    have l := l1.trans l2
    show NK P S rs ((if _ then _ else _ : M _) k) _ _
    split
    swap; exact ih _ _ _ _ _ (j.next b2 l.1)
    rename_i vd
    let en := fun d => (⟨a, q.get P ET h, .atom (2 * i + 1), d⟩ : Entry U T)
    have nz : ∀ e ∈ h.plans, e.z ≠ .atom (2 * i + 1) := fun e m c => by
      obtain ⟨p, m⟩ := List.mem_iff_getElem?.1 m
      have lt : p < g.plans.length := j.len ▸ (List.getElem?_eq_some_iff.1 m).1
      have := (j.lnk p _ e (List.getElem?_eq_getElem lt) m).1.symm.trans c
      exact ni (List.mem_map.2 ⟨_, List.getElem_mem lt, by simp at this; omega⟩)
    have nb : ∀ d L3, LeFixed P S rs (· ∈ h.plans) L2 L3 →
        (∀ s ∈ L3, s ∈ L2 ∨ kindT s ≠ 11 ∧ ∃ r n, (r = 0 ∨ r = 7 ∧ n = 0) ∧ s = (en fun _ => 0).co ET r n) →
        BaseFixed P S rs (· ∈ h.plans ++ [en d]) (· ∈ h.plans) L3 := fun d L3 l3 s3 => by
      simp only [List.mem_append, List.mem_singleton]
      refine ⟨⟨fun _ => .inl, ?_, fun s m => ?_, ?_⟩, ?_⟩
      · rintro e e' (m | rfl) (m' | rfl) c
        exacts [b.inj e e' m m' c, absurd c (nz e m), absurd c.symm (nz e' m'), rfl]
      · rcases s3 s m with m | ⟨-, r, n, c, rfl⟩
        · obtain ⟨x, w, c⟩ := b2.top s m; exact ⟨x, wf_mono (fun _ => .inl) w, c⟩
        · exact ⟨.co (en d) r n, ⟨.inr rfl, by omega⟩, rfl⟩
      · rintro e (m | rfl)
        · exact (b2.ef e m).mono (fun _ => id) l3
        · refine ⟨⟨_, rfl⟩, (of_decide_eq_true vd.2).1, fun n y v s => ?_, fun x m => (nf x m).mono (fun _ => id) (l.trans l3)⟩
          cases n with
          | none => exact (show y = _ from s) ▸ payee_pk q.pks
          | some n => obtain ⟨x, -, c⟩ := List.mem_map.1 (List.mem_of_getElem? s); cases c; exact payee_pk _
      · intro e n y v m s c
        have c := (s3 _ c).resolve_right fun q => q.1 (kind_rc e n)
        rcases m with m | rfl
        · exact (b2.op e n y v m s c).imp (.mono l3.1) (l3.1 ·)
        · obtain ⟨x, w, c⟩ := b2.top _ c
          have t : x.tag = .co := by
            obtain ⟨_, q⟩ := tm_tag (P := P) (S := S) (rs := rs) x; rw [q] at c; cases n <;> exact (Tm.h.inj c).1.symm
          cases x <;> cases t
          exact absurd (by cases n <;> exact (List.cons.inj (List.cons.inj (Tm.h.inj c).2).2).1.symm) (nz _ w.1)
    have mem : en (fun _ => 0) ∈ h.plans ++ [en fun _ => 0] := by simp
    refine nk_coins (x := fun _ : Unit => (en fun _ => 0).co ET 7 0) (k := fun vs => each _ _ fun ord =>
        k (.words [], h.add ET a (q.get P ET h) (.fresh i) (decT (vs.headD 0) ord), B))
      (G' := fun s => kindT s ≠ 11 ∧ ∃ r n, (r = 0 ∨ r = 7 ∧ n = 0) ∧ s = (en fun _ => 0).co ET r n) [()] (nb _ L2 .rfl fun _ => .inl)
      (fun _ _ => ⟨_, 7, 0, ⟨mem, by simp⟩, rfl, by rw [kind_co]; simp, by rw [kind_co]; simp, 7, 0, by simp, rfl⟩) fun vs L3 b3 l3 s3 =>
      nk_coins (x := fun n => (en fun _ => 0).co ET 0 n)
        (G' := fun s => kindT s ≠ 11 ∧ ∃ r n, (r = 0 ∨ r = 7 ∧ n = 0) ∧ s = (en fun _ => 0).co ET r n) _ b3
        (fun n _ => have : kindT ((en fun _ => 0).co ET 0 n) ≠ 11 := by rw [kind_co]; split_ifs <;> omega
          ⟨_, 0, n, ⟨mem, by simp⟩, rfl, this, this, 0, n, by simp, rfl⟩) fun ord L4 _ l4 s4 => ih _ _ _ _ _ ?_
    have s := (l.trans (l3.trans l4)).1
    refine ⟨nb _ L4 (l3.trans l4) fun y m => (s4 y m).elim (s3 y) .inr, by simp [Hon.add, Past.after, j.len], fun p x e hx m => ?_,
      fun x m => let ⟨e, a, c⟩ := j.opd x m;
        ⟨e, (List.getElem?_append_left (List.getElem?_eq_some_iff.1 a).1).trans a, s c⟩, fun _ e m c => nz e c ?_⟩
    · simp only [Hon.add, Past.after, List.getElem?_append, j.len] at hx m
      split at hx
      · rw [if_pos ‹_›] at m; exact j.lnk p x e hx m
      · rw [if_neg ‹_›] at m
        cases List.mem_singleton.1 (List.mem_of_getElem? hx); cases List.mem_singleton.1 (List.mem_of_getElem? m)
        exact ⟨rfl, rfl, rfl⟩
    · simp [Hon.add, Past.after, ← j.len] at m; rw [← m]; rfl
  | _ => exact ok.elim
theorem nk_asks {k : List Nat → Play Tag} : ∀ (D : List Call), (∀ vs, NX P S rs (k vs) G G2 L) →
    NX P S rs (each (fun c : Call => (Play.ask c.1 c.2 : M Nat)) D k) G G2 L
  | [], h => h _
  | _ :: D, h => fun E f v => nk_asks (k := fun vs => k (v :: vs)) D (fun _ => h _) E f
theorem nk_game (hP : P.Ok) (A : Adv U) : ∀ g h B G2 L, JW P S rs g h G2 L → A.EarlyOpen g →
    NX P S rs (gameT' P S rs A h B) (· ∈ h.plans) G2 L := by
  induction A with
  | out => exact fun _ _ _ _ _ _ _ _ _ => trivial
  | ask c k ih => exact fun g h B G2 L j e E f v => ih v g h B G2 L j (e v) E f
  | boxV x w D k ih | boxS x w D k ih => exact fun g h B G2 L j e => nk_asks D fun _ => ih g h _ G2 L j e
  | look k ih => exact fun g h B G2 L j e => ih B g h B G2 L j (e B)
  | move m k ih => exact fun g h B G2 L j e => nk_move hP j e.1 fun r h' B' G3 L' j' => ih r _ h' B' G3 L' j' (e.2 r)
theorem no_start {K : List Nat → Play Tag} (hK : ∀ rs L, JW P S rs (⟨[], [], [], false⟩ : Past U) ⟨[], [], []⟩ (fun _ => False) L →
    NK (U := U) P S rs (K rs) (fun _ => False) L) : NO (each (fun a => dec (sigKey .h (.atom (2 * a)))) (List.range U) K) [] [] := by
  have bs : ∀ rs L, (∀ s ∈ L, ∃ a, s = sigKey .h (.atom (2 * a))) → BaseFixed P S rs (· ∈ ([] : List (Entry U T))) (fun _ => False) L ∧
      ∀ s ∈ L, Fm (U := U) P S rs (fun _ => False) L s := fun rs L h =>
    ⟨⟨⟨nofun, nofun, fun s m => let ⟨a, q⟩ := h s m; ⟨.r a, trivial, q⟩, nofun⟩, nofun⟩, fun s m => by
      obtain ⟨a, rfl⟩ := h s m; exact .ps _ (.head _) (.atom _) (List.forall_mem_cons.2 ⟨.atom _, fm_ws [5]⟩)⟩
  have : ∀ (l : List Nat) (k : List Nat → Play Tag) L, (∀ s ∈ L, ∃ a, s = sigKey .h (.atom (2 * a))) →
      (∀ vs L, (∀ s ∈ L, ∃ a, s = sigKey .h (.atom (2 * a))) → NO (k vs) L L) →
      NO (each (fun a => dec (sigKey .h (.atom (2 * a)))) l k) L L := by
    intro l; induction l with
    | nil => exact fun k L h g => g _ L h
    | cons a l ih =>
      intro k L h g
      have h' := List.forall_mem_cons.2 ⟨⟨a, rfl⟩, h⟩
      exact .inr ⟨(bs [] L h).1.stay (x := .r a) trivial nofun (List.forall_mem_cons.2
        ⟨.ps _ (.head _) (.atom _) (List.forall_mem_cons.2 ⟨.atom _, fm_ws [5]⟩), (bs [] L h).2⟩),
        fun v => ih (fun vs => k (v :: vs)) _ h' fun _ => g _⟩
  exact this _ _ [] nofun fun rs L h => hK rs L ⟨(bs rs L h).1, rfl, by simp, by simp, by simp⟩ L (bs rs L h).2
theorem no_play (hP : P.Ok) (A : Adv U) (e : A.EarlyOpen ⟨[], [], [], false⟩) : NO (play' P S A) [] [] :=
  no_start fun _ L j => (nk_game hP A _ _ _ _ L j e).toNK
theorem no_stop {N Z} (hP : P.Ok) (hN : 0 < N) (H : Hash Nat) (A : Adv U) (e : A.EarlyOpen ⟨[], [], [], false⟩)
    (c : (gameOne H (play' P S A) .init [] []).Cap Z []) :
    ((gameOne H (play' P S A) .init [] []).named Z []).stops N = 0 :=
  stops_zero hN _ _ (no_go H _ (no_play hP A e)) c
end PrunedLedger
