import Ledger.SideMatchingRules
import PrunedLedger.PairedMoves
import PrunedLedger.PlanOrderRing
/-! The nodes that the paired moves draw, and when two are one -/
namespace PrunedLedger
open Hide
variable {U : Nat}
inductive Id (U : Nat) | r (a : Nat) | co (e : Entry U T) (role i : Nat) | pk (a : Fin U) (k : Nat)
  | nf (a : Fin U) (k : Nat) (rcm ψ : T) (f : Nat) | A (e : Entry U T) (j : Nat)
  | pad (e : Entry U T) (i : Nat) | ot (e : Entry U T) (i : Nat) | cm (e : Entry U T) (i : Option Nat) (pk : T) (v : Nat)
variable (P : Rows) (E : Env U T)
def rcId (e : Entry U T) : Option Nat → Id U | some i => .co e 3 (e.q.ins.length + i) | none => .co e 7 2
def psId (e : Entry U T) : Option Nat → Id U | some i => .pad e i | none => .A e (e.q.c (P.of e.q.ext) - 1)
def tm0 : Id U → T
  | .r a => E.r a | .ot e i => E.H .ot (e.slot P E i) | .co e r i => e.co E r i | .pk a k => (Payee.addr a k).get E
  | .nf a k rcm ψ f => ((E.K a).full E.H k ⟨.w 0, 0, ψ, rcm⟩).nf E.H f
  | .A e j => (popen (P.of e.q.ext) E.H (E.K e.a) e.q e.z e.dec j).desc E.H
  | .pad e i => E.H .pad [rho E.H (E.K e.a) e.q e.z e.dec, e.co E 2 (e.q.ins.length + i)]
  | .cm .. => .w 0
def tm : Id U → T
  | .cm e i pk v => .h .cm [.h .own [tm0 P E (rcId e i), pk], tm0 P E (psId P e i), .w v]
  | x => tm0 P E x
theorem tm_rc (e i) : tm0 P E (rcId e i) = tm P E (rcId e i) := by cases i <;> rfl
theorem tm_ps (e i) : tm0 P E (psId P e i) = tm P E (psId P e i) := by cases i <;> rfl
/-- payee and value of an output; payee of the change -/
def Src (e : Entry U T) (i : Option Nat) (pk : T) (v : Nat) : Prop :=
  match i with | some i => e.q.outs[i]? = some (pk, v) | none => pk = e.q.pks
/-- a node is well formed: its plan is in G (in which, by Ctx.inj, the mask coin fixes the plan), a coin has role 0 or 3, or role 7 below index 3, and a cm matches its source -/
def Id.Wf (G : Entry U T → Prop) : Id U → Prop
  | .co e l i => G e ∧ (l = 0 ∨ l = 3 ∨ l = 7 ∧ i < 3) | .ot e _ => G e | .A e _ => G e | .pad e _ => G e
  | .cm e i y v => G e ∧ Src e i y v | _ => True
def Eqv (n : T → T) (a b : Id U) : Prop := a = b ∨ ∃ c k r p r' p' f,
  a = .nf c k r p f ∧ b = .nf c k r' p' f ∧ n r = n r' ∧ n p = n p'
def Id.tag : Id U → Tag
  | .r _ => .key | .ot .. => .ot | .co .. => .co | .pk .. => .pk | .nf .. => .nf | .A .. => .cell | .pad .. => .pad | .cm .. => .cm

variable (S : Setup) (rs : List Nat) (ω : K Tag Nat → Nat)
structure Ctx (G : Entry U T → Prop) (D : List (Id U × Nat)) (ans : List Nat) (n : T → T) : Prop where
  F : Fix ω (D.map fun y => (tm P (envT S rs) y.1, y.2)) ans n
  wf : ∀ y ∈ D, y.1.Wf G
  inj : ∀ e e', G e → G e' → Same n (e.co (envT S rs) 7 0) (e'.co (envT S rs) 7 0) → e = e'
variable {P S rs ω} {G : Entry U T → Prop} {D ans n}
local notation "ET" => envT S rs
local notation "tt" => tm P (envT S rs)
theorem tm_tag (x : Id U) : ∃ a, tt x = .h x.tag a := by cases x <;> exact ⟨_, rfl⟩
theorem tm_nw (x : Id U) : ¬ (tt x).IsW := by obtain ⟨a, e⟩ := tm_tag (P := P) (S := S) (rs := rs) x; rw [e]; exact id
theorem cast_w (k : Nat) : (k : T) = .w k := rfl
theorem mask_inj {D : List (Id U × Nat)} (F : Fix ω (D.map fun y => (tt y.1, y.2)) ans n) (msk : ∀ e, G e → ∃ v, (.co e 7 0, v) ∈ D) :
    ∀ e e', G e → G e' → Same n (e.co ET 7 0) (e'.co ET 7 0) → e = e' := fun e e' g g' s => by
  obtain ⟨v, m⟩ := msk e g; obtain ⟨v', m'⟩ := msk e' g'
  have a := F.hit _ (List.mem_map.2 ⟨_, m, rfl⟩) _ (Same.rfl' (tm_nw (P := P) (.co e 7 0)))
  have b := F.hit _ (List.mem_map.2 ⟨_, m', rfl⟩) _ s
  have := (List.nodup_cons.1 F.nodup).2; rw [List.map_map] at this
  cases List.inj_on_of_nodup_map this m m' (Tm.w.inj (a.symm.trans b)); rfl
namespace Ctx
variable (C : Ctx P S rs ω G D ans n)
include C
theorem hit {x v} (m : (x, v) ∈ D) : n (tt x) = .w v :=
  C.F.hit _ (List.mem_map.2 ⟨_, m, rfl⟩) _ (Same.rfl' (tm_nw x))
theorem w (v) : n (.w v) = .w v := C.F.w v
/-- no entry of another tag is the same node -/
theorem miss {t a} (h : ∀ y ∈ D, y.1.tag = t → ¬ Same n (.h t a) (tt y.1)) :
    ∀ e ∈ D.map fun y => (tt y.1, y.2), ¬ Same n (.h t a) e.1 := by
  intro e m0 s; obtain ⟨y, m, rfl⟩ := List.mem_map.1 m0
  obtain ⟨b, g⟩ := tm_tag (P := P) (S := S) (rs := rs) y.1
  exact h y m (by simp only [g, Same] at s; exact s.1.symm) s
theorem sec {t a x} (m : x ∈ a) (s : Sec n x) (h : ∀ y ∈ D, y.1.tag = t → ¬ Same n (.h t a) (tt y.1)) :
    Sec n (.h t a) := C.F.sec' (C.miss h) (fun o => s (o x m)) id
theorem free {t a} (f : ∀ y : Id U, y.tag ≠ t) : ∀ y ∈ D, y.1.tag = t → ¬ Same n (.h t a) (tt y.1) :=
  fun y _ e => absurd e (f _)
theorem atom (i) : n (.atom i) = .atom i := C.F.atom i fun e m s => by
  obtain ⟨y, m, rfl⟩ := List.mem_map.1 m
  obtain ⟨b, g⟩ := tm_tag (P := P) (S := S) (rs := rs) y.1
  simp only [g, Same] at s
theorem key {a x} (m : x ∈ a) (s : Sec n x) (h : ∀ y, a.map n ≠ [y, .w 5]) : Sec n (.h .key a) :=
  C.sec m s fun y _ e g => by
    obtain ⟨y, v⟩ := y
    cases y <;> simp [Id.tag] at e
    exact h _ (g.2.trans (by simp only [List.map_cons, List.map_nil, cast_w, C.w]; rfl))
theorem kid (i c) : Sec n (S.kid .h .atom i c) :=
  C.sec (.head _) (by simp [Sec, C.atom, Tm.IsW]) (C.free (by intro y; cases y <;> simp [Id.tag]))
theorem acc {i c l} : Sec n (.h .acc (S.kid .h .atom i c :: l)) := C.sec (.head _) (C.kid i c) (C.free (by intro y; cases y <;> simp [Id.tag]))
theorem ask {i c l} : Sec n (.h .prf (S.kid .h .atom i c :: l)) := C.sec (.head _) (C.kid i c) (C.free (by intro y; cases y <;> simp [Id.tag]))
theorem tk (i) : Sec n (S.tk .h .atom i) := C.sec (.head _) C.ask (C.free (by intro y; cases y <;> simp [Id.tag]))
theorem key_inj {i j c} (e : [S.kid .h .atom i c, .w (S.key i).2.1, .w (S.key i).2.2].map n =
    [S.kid .h .atom j c, .w (S.key j).2.1, .w (S.key j).2.2].map n) : i = j := by
  simp only [List.map_cons, List.cons.injEq, C.w, Tm.w.injEq] at e
  have := (List.cons.inj (C.F.same_sec (C.kid i c) e.1).2).1
  simp [C.atom] at this
  exact S.kinj (Prod.ext this (Prod.ext e.2.1 e.2.2.1))
theorem vr {vk} (x) : Sec n (S.vr .h .atom vk x) := by
  cases x
  · exact C.key (.head _) C.acc (by simp only [List.map_cons, List.map_nil, cast_w, C.w]; simp)
  · exact C.sec (.tail _ (.tail _ (.head _))) C.acc (C.free (by intro y; cases y <;> simp [Id.tag]))
theorem hk (a : Fin U) : Sec n ((ET).K a).hk := C.key (.head _) (C.vr _)
  (by simp only [List.map_cons, List.map_nil, cast_w, C.w]; simp)
theorem nk (a : Fin U) (k) : Sec n (((ET).K a).nk k) := C.key (.head _) (C.vr _) (by simp)
theorem vr_inj {vk} {a b : Fin U} (e : n (S.vr .h .atom vk (S.acct a)) = n (S.vr .h .atom vk (S.acct b))) :
    a = b := by
  refine Fin.ext (S.ainj ?_)
  have s := C.F.same_sec (C.vr _) e
  generalize S.acct a = x at s; generalize S.acct b = y at s
  cases x <;> cases y <;> try exact Tag.noConfusion s.1
  · rw [C.key_inj (C.F.same_sec C.acc (List.cons.inj s.2).1).2]
  · have t := (C.F.same_sec C.acc (List.cons.inj (List.cons.inj (List.cons.inj s.2).2).2).1).2
    simp only [List.map_cons, List.cons.injEq, cast_w, C.w, Tm.w.injEq, Setup.leaves, List.map_map] at t
    obtain ⟨-, -, rfl, rfl, rfl, t⟩ := t
    cases List.map_injective_iff.2 (fun i j q => C.key_inj (C.F.same_sec C.ask (List.cons.inj (C.F.same_sec (C.tk i)
      (List.cons.inj (List.cons.inj (C.F.same_sec (C.sec (.tail _ (.head _)) (C.tk i)
        (C.free (by intro y; cases y <;> simp [Id.tag]))) q).2).2).1).2).1).2) t; rfl
theorem nk_inj {a b : Fin U} {k l} (e : n (((ET).K a).nk k) = n (((ET).K b).nk l)) : a = b ∧ k = l := by
  have := C.F.same_sec (C.nk _ _) e; simp [Same, envT, Setup.env, cast_w, C.w] at this
  exact ⟨C.vr_inj this.1, this.2⟩
theorem co_same {e e' : Entry U T} {r i r' i'} (s : Same n (e.co ET r i) (e'.co ET r' i')) :
    8 * i + r = 8 * i' + r' ∧ (G e → G e' → e = e') := by
  simp only [Entry.co, coin, coinArgs, show (ET : Env U T).H = .h from rfl, Same, List.map_cons, List.map_append, List.cons_append,
    List.cons.injEq, true_and] at s
  obtain ⟨a, b, c⟩ := s
  refine ⟨by simpa [cast_w, C.w] using (List.append_inj' c rfl).2, fun g g' => C.inj e e' g g' ?_⟩
  simp only [Entry.co, coin, coinArgs, show (ET : Env U T).H = .h from rfl, Same, List.map_cons, List.map_append, List.cons_append,
    List.cons.injEq, true_and]
  exact ⟨a, b, by rw [(List.append_inj' c rfl).1]⟩
theorem co {e : Entry U T} {r i} (h : r = 2 ∨ r = 6 ∨ r = 7 ∧ 3 ≤ i) : Sec n (e.co ET r i) :=
  C.sec (.head _) (C.hk e.a) fun y m t s => by
    obtain ⟨y, v⟩ := y
    cases y <;> simp [Id.tag] at t
    have := (C.co_same s).1; have := (C.wf _ m).2; omega
theorem hnk (a : Fin U) (k) : Sec n (.h .nk [((ET).K a).nk k]) :=
  C.sec (.head _) (C.nk a k) (C.free (by intro y; cases y <;> simp [Id.tag]))
theorem mkk {a : Fin U} {k l} : Sec n (.h .mk (((ET).K a).nk k :: l)) :=
  C.sec (.head _) (C.nk a k) (C.free (by intro y; cases y <;> simp [Id.tag]))
omit C in
theorem zt_form (e : Entry U T) (j) : zeta .h ((ET).K e.a) e.q e.z j = e.co ET 6 j ∨
    ∃ l, zeta .h ((ET).K e.a) e.q e.z j = .h .spr (e.co ET 6 j :: l) := by
  unfold zeta; split; exacts [.inl rfl, .inr ⟨_, rfl⟩]
theorem zt {e : Entry U T} {j} : Sec n (zeta .h ((ET).K e.a) e.q e.z j) := by
  rcases zt_form (S := S) (rs := rs) e j with q | ⟨l, q⟩ <;> rw [q]
  exacts [C.co (by simp), C.sec (.head _) (C.co (by simp)) (C.free (by intro y; cases y <;> simp [Id.tag]))]
theorem zt_same {e e' : Entry U T} {j j'} (s : n (zeta .h ((ET).K e.a) e.q e.z j) = n (zeta .h ((ET).K e'.a) e'.q e'.z j')) :
    Same n (e.co ET 6 j) (e'.co ET 6 j') := by
  have s := C.F.same_sec C.zt s
  rcases zt_form (S := S) (rs := rs) e j with q | ⟨l, q⟩ <;> rcases zt_form (S := S) (rs := rs) e' j' with q' | ⟨l', q'⟩ <;>
    rw [q, q'] at s
  exacts [s, Tag.noConfusion s.1, Tag.noConfusion s.1, C.F.same_sec (C.co (by simp)) (List.cons.inj s.2).1]
theorem rng {e : Entry U T} {j l} : Sec n (.h .rng (zeta .h ((ET).K e.a) e.q e.z j :: l)) :=
  C.sec (.head _) C.zt (C.free (by intro y; cases y <;> simp [Id.tag]))
theorem rk {e : Entry U T} {j l l'} : Sec n (.h .rk (.h .rng (zeta .h ((ET).K e.a) e.q e.z j :: l) :: l')) :=
  C.sec (.head _) C.rng (C.free (by intro y; cases y <;> simp [Id.tag]))
theorem eta {e : Entry U T} {i l} : Sec n (.h .eta (e.co ET 7 (3 + 2 * i) :: l)) :=
  C.sec (.head _) (C.co (by simp)) (C.free (by intro y; cases y <;> simp [Id.tag]))
theorem own {x l} (s : Sec n x) : Sec n (.h .own (x :: l)) :=
  C.sec (.head _) s (C.free (by intro y; cases y <;> simp [Id.tag]))
/-- only cm can open -/
theorem closed {x : Id U} (h : x.tag ≠ .cm) : ¬ Opened n (tt x) := by
  cases x with
  | r a => exact fun o => C.acc (o _ (.head _))
  | ot e i => exact fun o => C.eta (o _ (.head _))
  | co e r i => exact fun o => C.hk e.a (o _ (.head _))
  | pk a k => exact fun o => C.hnk a k (o _ (.tail _ (.head _)))
  | nf a k => exact fun o => C.mkk (o _ (.head _))
  | A e j => exact fun o => C.rk (o _ (.head _))
  | pad e i => exact fun o => C.co (.inl rfl) (o _ (.tail _ (.head _)))
  | cm => exact absurd rfl h
theorem same0 {x y : Id U} (wx : x.Wf G) (wy : y.Wf G) (h : x.tag ≠ .cm) (s : Same n (tt x) (tt y)) :
    Eqv n x y := by
  have t : x.tag = y.tag := by
    obtain ⟨a, e⟩ := tm_tag (P := P) (S := S) (rs := rs) x
    obtain ⟨b, g⟩ := tm_tag (P := P) (S := S) (rs := rs) y
    rw [e, g] at s; exact s.1
  cases x <;> cases y <;> simp only [Id.tag, reduceCtorEq] at t h
  · left; rw [C.key_inj (C.F.same_sec C.acc (List.cons.inj s.2).1).2]
  · obtain ⟨a, b⟩ := C.co_same s
    have := wx.2; have := wy.2
    left; rw [b wx.1 wy.1]; congr 1 <;> omega
  · have := C.F.same_sec (C.hnk _ _) (List.cons.inj (List.cons.inj s.2).2).1
    obtain ⟨rfl, rfl⟩ := C.nk_inj (List.cons.inj this.2).1; exact .inl rfl
  · have a := (C.F.same_sec C.mkk (List.cons.inj s.2).1).2
    have b := (List.cons.inj (List.cons.inj s.2).2).1
    simp only [List.map_cons, List.cons.injEq, cast_w, C.w, Tm.w.injEq] at a b
    obtain ⟨rfl, rfl⟩ := C.nk_inj a.1
    exact .inr ⟨_, _, _, _, _, _, _, rfl, by rw [b]; rfl, a.2.2.1, a.2.2.2.1⟩
  · have a := C.F.same_sec C.rk (List.cons.inj s.2).1
    have a := C.F.same_sec C.rng (List.cons.inj a.2).1
    obtain ⟨a, b⟩ := C.co_same (C.zt_same (List.cons.inj a.2).1)
    left; rw [b wx wy]; congr 1; omega
  · obtain ⟨a, b⟩ := C.co_same (C.F.same_sec (C.co (.inl rfl)) (List.cons.inj (List.cons.inj s.2).2).1)
    obtain rfl := b wx wy
    left; congr 1; omega
  · obtain ⟨a, b⟩ := C.co_same (C.F.same_sec (C.co (by simp)) (List.cons.inj (C.F.same_sec C.eta (List.cons.inj s.2).1).2).1)
    left; rw [b wx wy]; congr 1; omega
  · exact absurd rfl h
theorem eqv0 {x y : Id U} (wx : x.Wf G) (wy : y.Wf G) (h : x.tag ≠ .cm) (h' : y.tag ≠ .cm)
    (e : n (tt x) = n (tt y)) : Eqv n x y :=
  C.same0 wx wy h (C.F.same_closed (C.closed h) (tm_nw _) (C.closed h') (tm_nw _) e)
theorem same {x y : Id U} (wx : x.Wf G) (wy : y.Wf G) (s : Same n (tt x) (tt y)) : Eqv n x y := by
  by_cases h : x.tag = .cm
  swap; exact C.same0 wx wy h s
  cases x <;> simp only [Id.tag, reduceCtorEq] at h
  cases y <;> try exact Tag.noConfusion s.1
  rename_i e i pk v e' i' pk' v'
  have a := s.2
  simp only [List.map_cons, List.cons.injEq, C.w, Tm.w.injEq, tm_ps] at a
  have := C.eqv0 (x := psId P e i) (y := psId P e' i') (by cases i <;> exact wx.1) (by cases i' <;> exact wy.1)
    (by cases i <;> simp [psId, Id.tag]) (by cases i' <;> simp [psId, Id.tag]) a.2.1
  have b := wx.2; have c := wy.2
  left; cases i <;> cases i' <;> simp [Eqv, psId] at this
  · obtain rfl := this.1; rw [show pk = _ from b, show pk' = _ from c, a.2.2.1]
  · obtain ⟨rfl, rfl⟩ := this
    have := (show _ = _ from b).symm.trans c; simp at this; simp [this]
theorem of_eqv {x y : Id U} (e : Eqv n x y) : Same n (tt x) (tt y) := by
  rcases e with rfl | ⟨c, k, r, p, r', p', f, rfl, rfl, a, b⟩
  · exact .rfl' (tm_nw _)
  · refine ⟨rfl, ?_⟩
    simp only [List.map_cons, List.cons.injEq, and_true]
    exact C.F.congr ⟨rfl, by simp [Keys.full, a, b]⟩
/-- a node that is a word and not open was drawn -/
theorem entry {x : Id U} {v} (wx : x.Wf G) (o : ¬ Opened n (tt x)) (e : n (tt x) = .w v) :
    ∃ y, (y, v) ∈ D ∧ Eqv n x y := by
  obtain ⟨y, m0, s⟩ := C.F.entry e o (tm_nw _)
  obtain ⟨y, m, g⟩ := List.mem_map.1 m0; cases g
  exact ⟨y.1, m, C.same wx (C.wf _ m) s⟩
theorem fresh {x : Id U} (wx : x.Wf G) (o : ¬ Opened n (tt x)) (h : ∀ y ∈ D, ¬ Eqv n x y.1) : Sec n (tt x) :=
  fun w => by obtain ⟨v, e⟩ := isW_iff.1 w; obtain ⟨y, m, g⟩ := C.entry wx o e; exact h _ m g
theorem uniq {x y v} (a : (x, v) ∈ D) (b : (y, v) ∈ D) : x = y := by
  have := (List.nodup_cons.1 C.F.nodup).2; rw [List.map_map] at this
  exact congrArg Prod.fst (List.inj_on_of_nodup_map this a b rfl)
theorem val {x v v'} (a : (x, v) ∈ D) (b : (x, v') ∈ D) : v = v' := by
  simpa using (C.hit a).symm.trans (C.hit b)
theorem not_ans {x v} (a : (x, v) ∈ D) (o : ¬ Opened n (tt x)) : v ∉ 0 :: ans := by
  have m := List.mem_map_of_mem (f := fun y => (tt y.1, y.2)) a
  rw [List.mem_cons, not_or]
  exact ⟨fun e => (List.nodup_cons.1 C.F.nodup).1 (List.mem_map.2 ⟨_, m, e⟩), fun h => o (C.F.ans _ m h)⟩
theorem cm_closed {e : Entry U T} {i pk v} (s : Sec n (tt (rcId e i))) : ¬ Opened n (tt (.cm e i pk v)) :=
  fun o => C.own (by rwa [tm_rc]) (o _ (.head _))
/-- a call on words under a tag other than cm is answered by ω -/
theorem pub {t a} {vs : List Nat} (h : t ≠ .cm) (e : a.map n = vs.map .w) : n (.h t a) = .w (ω (.call t vs)) :=
  C.F.opn t a vs (C.miss fun y _ g s => C.closed (g ▸ h) (s.opened (by
    rw [opened_map, e]; intro y m; obtain ⟨v, _, rfl⟩ := List.mem_map.1 m; trivial))) e
end Ctx
theorem Eqv.eq {x y : Id U} (e : Eqv n x y) (h : x.tag ≠ .nf ∨ y.tag ≠ .nf) : x = y := by
  rcases e with e | ⟨_, _, _, _, _, _, _, rfl, rfl, _⟩
  · exact e
  · simp [Id.tag] at h
end PrunedLedger
