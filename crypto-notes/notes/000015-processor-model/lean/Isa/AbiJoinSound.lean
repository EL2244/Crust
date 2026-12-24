import Isa.AbiJoin
import Isa.AbiPublicSound
import Isa.LayerPublic
import Isa.Sym.MergeSound
/-! # Soundness of the check of a public function with a branch -/
namespace Isa
open Core X86 Sym

theorem foldl_congr_in {ids : List Nat} {f g : Nat → List W → List W} (h : ∀ i ∈ ids, f i = g i) :
    ∀ (l : List Stmt) (v : Array W), callsIn ids l = true → l.foldl (Stmt.exec f) v = l.foldl (Stmt.exec g) v
  | [], _, _ => rfl
  | s :: l, v, c => by
    simp only [callsIn, List.all_cons, Bool.and_eq_true] at c
    have : Stmt.exec f v s = Stmt.exec g v s := by
      cases s <;> simp only [Stmt.exec]
      rw [h _ (List.contains_iff_mem.1 c.1)]
    rw [List.foldl_cons, List.foldl_cons, this, foldl_congr_in h l _ c.2]

theorem nodes_congr_in {ids : List Nat} {f g : Nat → List W → List W} (h : ∀ i ∈ ids, f i = g i) {A : Fn}
    (c : callsIn ids A.body = true) (x : List W) : A.nodes f x = A.nodes g x := by
  simp only [Fn.nodes, foldl_congr_in h _ _ c]

theorem eval_congr_in {ids : List Nat} {F G : Calls} (h : ∀ i ∈ ids, F.fn i = G.fn i) {A : Fn}
    (c : callsIn ids A.body = true) (x : List W) : A.eval F x = A.eval G x := by
  simp only [Fn.eval, nodes_congr_in h c]

theorem atCall_eq {f : Nat} : ∀ {l p a k r}, atCall f l = some (p, a, k, r) → l = p ++ .app f a k :: r
  | s :: l, p, a, k, r, h => by
    have step : ((atCall f l).map fun x => (s :: x.1, x.2)) = some (p, a, k, r) → s :: l = p ++ .app f a k :: r := fun h => by
      obtain ⟨⟨p', q⟩, e, h⟩ := Option.map_eq_some_iff.1 h
      cases h
      rw [atCall_eq e]; rfl
    cases s with
    | app g b j =>
      simp only [atCall] at h
      split at h
      · cases h; subst g; rfl
      · exact step h
    | _ => exact step h

theorem ok_of_total {F : Calls} (t : ∀ i x, F.pre i x) (σ : Nat → W) (l : List Stmt) : Ok F σ (stripAsserts l) := fun s hs => by
  have := (List.mem_filter.1 hs).2
  cases s with
  | app g a k => exact t _ _
  | assert a => cases this
  | _ => trivial

theorem ValidR.weaken {env p c P R} {post' : List (Place × Val)} (h : ValidR env p c P R)
    (hc : c.coarser post' = true) : ValidR env p { c with post := post' } P R := fun β x s u L pre px => by
  simp only [Contract.coarser, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Bool.or_eq_true, beq_iff_eq,
    List.contains_iff_mem] at hc
  obtain ⟨n, s', tr, y, a1, a2, r, a3⟩ := h β x s u ⟨L.data, L.nowrap, L.align, L.sep⟩ ⟨pre.rip, pre.data, pre.places⟩ px
  refine ⟨n, s', tr, y, a1, ⟨a2.rip, fun e he => ?_, fun l hl => a2.regs l fun v hv => ?_, fun a => ?_⟩, r, a3⟩
  · rcases hc.1 e he with k | k
    · obtain ⟨pl, v⟩ := e
      cases k
      cases pl with
      | reg l => trivial
      | cell b k => exact let ⟨w, i⟩ := cellIs_exists β _ s'.mem b k; ⟨w, trivial, i⟩
    · exact a2.places e k
  · obtain ⟨e, m, k⟩ := hc.2 _ hv
    exact hl e.2 (by rw [← show e.1 = .reg l from k]; exact m)
  · rcases a2.mem a with k | ⟨r, r1, r2, o, o1, o2, v, hv⟩
    · exact Or.inl k
    · obtain ⟨e, m, k⟩ := hc.2 _ hv
      exact Or.inr ⟨r, r1, r2, o, o1, o2, e.2, by rw [← show e.1 = .cell _ _ from k]; exact m⟩

/-- A family of tables of functions that differ in function `J` and in those that call it. -/
structure Family (G : (List W → List W) → Calls) (J : Nat) (ids : List Nat) : Prop where
  total : ∀ f i x, (G f).pre i x
  hole : ∀ f, (G f).fn J = f
  same : ∀ f g, ∀ i ∈ ids, (G f).fn i = (G g).fn i
  apart : J ∉ ids

variable {env : Env} {p : Program} {G : (List W → List W) → Calls} {J : Nat} {ids : List Nat}
  {RJ : List W → List W → Prop} {f0 : List W → List W}

theorem joinCheckL_sound {α : Type} {G : α → Calls} {Q : α → Prop} {F : Calls} {rel R ja jb c T E M t e} (hl : Loaded env p)
    (h : joinCheckL p rel ids ja jb c T E M t e = true) (adm : Admits F rel R F) (total : ∀ i x, F.pre i x) (apart : ∀ i ∈ ids, i ∉ rel)
    (back : ∀ F', Admits F rel R F' → ∃ a, Q a ∧ ∀ i ∈ rel ++ ids, F'.fn i = (G a).fn i)
    (ht : ∀ f x, (G f).fn t x = T.eval (G f) x) (he : ∀ f x, (G f).fn e x = E.eval (G f) x)
    (hu : ∀ u, u ∈ ja.uses ∨ u ∈ jb.uses → if u.f ∈ rel then u.ValidR env p F R else u.Valid env p F) :
    ValidR env p c (fun _ => True) fun x y => ∃ a, Q a ∧ y = M.eval (G a) x := by
  unfold joinCheckL at h
  split at h
  case h_2 => cases h
  rename_i ca A cb B ea eb
  simp only [Bool.and_eq_true, Option.any_eq_true] at h
  obtain ⟨⟨⟨jo, cA⟩, cB⟩, ⟨pa, a', ra⟩, ep, cp⟩ := h
  obtain ⟨a, br, -, -, -, n, -, wb, e1, e2, c1, c2, -⟩ := joinOk_parts jo
  have va := (checkR_sound hl ea adm fun u m => hu u (.inl m)).weaken c1
  have vb := (checkR_sound hl eb adm fun u m => hu u (.inr m)).weaken c2
  rw [← e1] at va
  rw [← e2] at vb
  have cond : ∀ F' x, Admits F rel R F' → a.eval (A.nodes F'.fn x) = a.eval (A.nodes F.fn x) := fun F' x A' => by
    unfold branchOf at br
    rw [ep] at br
    split at br
    case h_2 => cases br
    rename_i k1 k2
    cases k1
    split at br
    case isFalse => cases br
    rename_i hc
    cases br
    refine Atom.eval_congr (fun i hi => ?_) hc.2.2.1
    have pre := foldl_congr_in (f := F'.fn) (g := F.fn) (fun i m => A'.same i (apart i m))
      pa ((List.range A.nIn).map (x.getD · 0)).toArray cp
    have hs : i < (pa.foldl (Stmt.exec F.fn) ((List.range A.nIn).map (x.getD · 0)).toArray).size := by
      rw [foldl_size]; simpa using hi
    simp only [Fn.nodes, (atAssert_eq ep).1]
    rw [List.foldl_append (l := pa), List.foldl_append (l := pa), pre, foldl_exec_old _ _ _ _ hs, foldl_exec_old _ _ _ _ hs]
  have tot : ∀ F', Admits F rel R F' → ∀ i x, F'.pre i x := fun F' A' => A'.pre ▸ total
  have fin : ∀ F' x, Admits F rel R F' →
      ∃ k, Q k ∧ M.eval (G k) x = if a.eval (A.nodes F.fn x) = 0 then B.eval F' x else A.eval F' x := fun F' x A' => by
    obtain ⟨k, q, agree⟩ := back F' A'
    obtain ⟨a2, b2, ev⟩ := join_eval jo (ht k) (he k)
    cases b2.symm.trans br
    exact ⟨k, q, by rw [ev, ← nodes_congr_in agree cA, cond F' x A', ← eval_congr_in agree cA, ← eval_congr_in agree cB]⟩
  refine (va.join vb).mono (fun x _ => ?_) fun x y _ r => ?_
  · by_cases z : a.eval (A.nodes F.fn x) = 0
    · exact .inr fun F' A' => (branchOf_spec br n wb F' x).2.2 ⟨ok_of_total (tot F' A') _ _, (cond F' x A').trans z⟩
    · exact .inl fun F' A' => (branchOf_spec br n wb F' x).1.2 ⟨ok_of_total (tot F' A') _ _, cond F' x A' ▸ z⟩
  · rcases r with ⟨pr, F', A', rfl⟩ | ⟨pr, F', A', rfl⟩ <;> obtain ⟨k, q, e⟩ := fin F' x A'
    · exact ⟨k, q, by rw [e, ite_eq_right ((branchOf_spec br n wb _ x).1.1 (pr _ adm)).2]⟩
    · exact ⟨k, q, by rw [e, ite_eq_left ((branchOf_spec br n wb _ x).2.1 (pr _ adm)).2]⟩

theorem joinCheck_sound {ja jb c T E M t e} (hl : Loaded env p) (h : joinCheck p J ids ja jb c T E M t e = true)
    (fam : Family G J ids) (q0 : ∀ x, RJ x (f0 x))
    (ht : ∀ f x, (G f).fn t x = T.eval (G f) x) (he : ∀ f x, (G f).fn e x = E.eval (G f) x)
    (hu : ∀ u, u ∈ ja.uses ∨ u ∈ jb.uses →
      if u.f ∈ [J] then u.ValidR env p (G f0) (fun _ => RJ) else u.Valid env p (G f0)) :
    ValidR env p c (fun _ => True) fun x y => ∃ f, (∀ a, RJ a (f a)) ∧ y = M.eval (G f) x := by
  refine joinCheckL_sound (Q := fun f => ∀ a, RJ a (f a)) hl h ⟨rfl, fun _ _ => rfl, fun f m x => ?_⟩ (fam.total f0)
    (fun i m k => fam.apart (List.mem_singleton.1 k ▸ m)) (fun F' A' => ⟨F'.fn J, A'.rel J (List.mem_singleton.2 rfl), fun i m => ?_⟩) ht he hu
  · cases List.mem_singleton.1 m; rw [fam.hole]; exact q0 x
  · rcases List.mem_cons.1 m with rfl | m
    · rw [fam.hole]
    · rw [A'.same i fun k => fam.apart (List.mem_singleton.1 k ▸ m)]; exact fam.same _ _ i m

theorem Entry.call {α : Type} {G : α → Calls} {f0 : α} {low : Bool} {e : Entry} {f1 f2 : Fn} {w : Wiring} {tail : Nat} {spec}
    {Q : α → Prop} (hl : Loaded env p) (h : e.checkR p f1 f2 w tail ids low = true) (total : ∀ i x, (G f0).pre i x)
    (same : ∀ f g, ∀ i ∈ ids, (G f).fn i = (G g).fn i) (q0 : Q f0) (out : tail ∉ ids)
    (h1 : ∀ u ∈ e.first.uses, u.Valid env p (G f0))
    (h2 : ∀ u ∈ e.second.uses, if u.f ∈ [tail] then
      u.ValidR env p (G f0) (fun _ x y => ∃ f, Q f ∧ y = (G f).fn tail x) else u.Valid env p (G f0))
    (hw : ∀ f, Q f → WordSpec w (f1.eval (G f)) (f2.eval (G f)) (f1.Pre (G f)) (f2.Pre (G f)) spec)
    (n2 : f2.body.all (!isAssert ·) = true) (s u) (pre : e.sig.Pre env p s)
    (mx : low = true → (s.reg Loc.mxcsr).toNat < 2 ^ 16) :
    ∃ n s' tr, run env n u s = some (s', tr) ∧ e.sig.Post s s' ∧
      spec (e.sig.bufs false s.reg s.mem) (s'.reg rax) (e.sig.bufs true s.reg s'.mem) ∧ ∀ x ∈ tr, e.sig.Safe env p s.reg x := by
  simp only [Entry.checkR, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Option.any_eq_true] at h
  obtain ⟨⟨⟨⟨h5, h6⟩, h7⟩, k1⟩, ⟨pa, ar, k, ra⟩, ec, k2, k3⟩ := h
  have al := pre.align
  have lt := Nat.mod_lt (s.reg rsp).toNat h6
  have m8 : (s.reg rsp).toNat % e.m % 16 = 8 := by rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero h5)]; exact al
  have := h7 ((s.reg rsp).toNat % e.m / 16) (by omega)
  rw [show 16 * ((s.reg rsp).toNat % e.m / 16) + 8 = (s.reg rsp).toNat % e.m by omega] at this
  unfold Entry.checkAtR at this
  split at this
  case h_2 => cases this
  rename_i c1 g1 c2 g2 e1 e2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  obtain ⟨⟨⟨rfl, rfl⟩, ha⟩, rfl⟩ := this
  have adm : Admits (G f0) [tail] (fun _ x y => ∃ f, Q f ∧ y = (G f).fn tail x) (G f0) :=
    ⟨rfl, fun _ _ => rfl, fun f m x => by cases List.mem_singleton.1 m; exact ⟨f0, q0, rfl⟩⟩
  have v1 := (check_sound hl e1 h1).toR.noPub
  have v2 := (checkR_sound hl e2 adm h2).noPub
  suffices w : WordSpecR (wiring e.sig p.data.length { c1 with pub := [] } { c2 with pub := [] } g2.nIn) _ _ _ _ spec by
    cases low
    · exact Abi.sysVPublicAt_of_check v1 v2 ha w s u pre rfl
    · exact Abi.sysVCall_of_check v1 v2 ha w s u pre (mx rfl) rfl
  refine fun x1 => ⟨(hw f0 q0 x1).1, ?_⟩
  rintro _ rfl x2 wired
  refine ⟨fun F' A' t m => ?_, ?_⟩
  · have := List.all_eq_true.1 n2 t m
    cases t with
    | app g a k => show F'.pre _ _; rw [A'.pre]; exact total _ _
    | assert a => cases this
    | _ => trivial
  · rintro _ ⟨F', A', rfl⟩ st hst
    have off : ∀ f, ∀ i ∈ ids, F'.fn i = (G f).fn i := fun f i m =>
      (A'.same i fun k => out (List.mem_singleton.1 k ▸ m)).trans (same _ _ i m)
    obtain ⟨f, qf, ef⟩ := A'.rel tail (List.mem_singleton.2 rfl)
      (ar.map (·.eval fun i => (pa.foldl (Stmt.exec F'.fn) ((List.range g2.nIn).map (x2.getD · 0)).toArray).getD i 0))
    have ev : g2.eval F' x2 = g2.eval (G f) x2 := by
      simp only [Fn.eval, Fn.nodes, atCall_eq ec, List.foldl_append, List.foldl_cons]
      rw [foldl_congr_in (off f) ra _ k3, ← foldl_congr_in (off f) pa _ k2]
      simp only [Stmt.exec, ef]
    rw [ev] at hst ⊢
    refine ((hw f qf x1).2 x2 fun i => ?_).2 st hst
    rw [← eval_congr_in (same f0 f) k1]; exact wired i

/-- A function whose second part calls one routine that is some member of a family meets a specification
that holds for all members, in the sense of `SysVPublic`: nothing on time or on clearing. -/
theorem Entry.sysVPublic {e : Entry} {f1 f2 : Fn} {w : Wiring} {tail : Nat} {spec} {Q : (List W → List W) → Prop}
    (hl : Loaded env p) (h : e.checkR p f1 f2 w tail ids = true) (fam : Family G J ids) (q0 : Q f0) (out : tail ∉ ids)
    (h1 : ∀ u ∈ e.first.uses, u.Valid env p (G f0))
    (h2 : ∀ u ∈ e.second.uses, if u.f ∈ [tail] then
      u.ValidR env p (G f0) (fun _ x y => ∃ f, Q f ∧ y = (G f).fn tail x) else u.Valid env p (G f0))
    (hw : ∀ f, Q f → WordSpec w (f1.eval (G f)) (f2.eval (G f)) (f1.Pre (G f)) (f2.Pre (G f)) spec)
    (n2 : f2.body.all (!isAssert ·) = true) : SysVPublic env p e.sig spec :=
  fun s u pre => Entry.call hl h (fam.total f0) fam.same q0 out h1 h2 hw n2 s u pre nofun

theorem Entry.sysVCall {e : Entry} {f1 f2 : Fn} {w : Wiring} {tail : Nat} {spec} {Q : (List W → List W) → Prop}
    (hl : Loaded env p) (h : e.checkR p f1 f2 w tail ids true = true) (fam : Family G J ids) (q0 : Q f0) (out : tail ∉ ids)
    (h1 : ∀ u ∈ e.first.uses, u.Valid env p (G f0))
    (h2 : ∀ u ∈ e.second.uses, if u.f ∈ [tail] then
      u.ValidR env p (G f0) (fun _ x y => ∃ f, Q f ∧ y = (G f).fn tail x) else u.Valid env p (G f0))
    (hw : ∀ f, Q f → WordSpec w (f1.eval (G f)) (f2.eval (G f)) (f1.Pre (G f)) (f2.Pre (G f)) spec)
    (n2 : f2.body.all (!isAssert ·) = true) : SysVCall env p e.sig spec :=
  fun s u pre mx => Entry.call hl h (fam.total f0) fam.same q0 out h1 h2 hw n2 s u pre fun _ => mx

theorem Entry.rel_sound {e : Entry} {f2 : Fn} {rel : List Nat} {F : Calls} {R} {S : List W → List W → Prop}
    (hl : Loaded env p) (h : e.rel p f2 rel = true) (A : Admits F rel R F) (tot : ∀ i x, F.pre i x)
    (hu : ∀ u ∈ e.second.uses, if u.f ∈ rel then u.ValidR env p F R else u.Valid env p F)
    (hs : ∀ F', Admits F rel R F' → ∀ x, S x (f2.eval F' x))
    (hx : ∀ x y, S ((List.range f2.nIn).map (x.getD · 0)) y → S x y) :
    ValidR env p (e.sig.contract p.data.length true) (fun _ => True) fun x y => S (x.take f2.nIn) y := by
  simp only [Entry.rel, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true (l := List.range _), List.mem_range,
    List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨h5, h6⟩, h7⟩, u1⟩, na⟩, ow⟩, len⟩ := h
  rw [← len] at hx ⊢
  refine SysVPublic.validR (fun s u pre => ?_) ow hx
  have al := pre.align
  have lt := Nat.mod_lt (s.reg rsp).toNat h6
  have m8 : (s.reg rsp).toNat % e.m % 16 = 8 := by rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero h5)]; exact al
  have := h7 ((s.reg rsp).toNat % e.m / 16) (by omega)
  rw [show 16 * ((s.reg rsp).toNat % e.m / 16) + 8 = (s.reg rsp).toNat % e.m by omega] at this
  unfold Entry.relAt at this
  split at this
  case h_2 => cases this
  rename_i c1 g1 c2 g2 e1 e2
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at this
  obtain ⟨⟨⟨b1, rfl⟩, ha⟩, pl⟩ := this
  have v1 := (check_sound (F := F) hl e1 (by show ∀ u ∈ e.first.uses, _; rw [u1]; nofun)).toR
  refine Abi.sysVPublicAt_of_check (n := g2.nIn) v1 (checkR_sound hl e2 A hu) ha
    (fun x1 => ⟨fun t m => (by rw [b1] at m; cases m), ?_⟩) s u pre rfl
  rintro _ rfl x2 wired
  refine ⟨fun F' A' t m => ?_, ?_⟩
  · have := List.all_eq_true.1 na t m
    cases t with
    | app g a k => show F'.pre _ _; rw [A'.pre]; exact tot _ _
    | assert a => cases this
    | _ => trivial
  · rintro _ ⟨F', A', rfl⟩ st hst
    have := ((wordSpec_computes (F := F') (g1 := g1.eval F) (P1 := fun _ => True) (P2 := fun _ => True) pl (fun _ => trivial)
      (fun _ => trivial) x1).2 x2 wired).2 st hst
    unfold Relates
    rw [show _ = _ from this]
    exact hs F' A' _

theorem ValidR.havoc {c P R} {cells : List Place} (h : ValidR env p c P R) (no : ∀ e ∈ c.post, ∀ k, e.2 ≠ .out k)
    (ex : ∀ k, c.exit ≠ .out k) (cs : ∀ pl ∈ cells, ∀ l, pl ≠ .reg l) :
    ValidR env p (c.havoc cells) P fun _ _ => True := fun β x s u L pre px => by
  obtain ⟨n, s', tr, y, a, b, _, d⟩ := h β x s u ⟨L.data, L.nowrap, L.align, L.sep⟩ ⟨pre.rip, pre.data, pre.places⟩ px
  have k : ∀ (v : Val) w z, (∀ k, v ≠ .out k) → v.Is env β x y w → v.Is env β x z w := fun v w z q i => by
    cases v <;> first | exact i | exact absurd rfl (q _)
  refine ⟨n, s', tr, cells.map (cellWord β s'.mem), a, ⟨k _ _ _ ex b.rip, fun e he => ?_,
    fun l hn => b.regs l fun v hv => hn v (List.mem_append_right _ hv), fun a => ?_⟩, trivial, d⟩
  · rcases List.mem_append.1 he with he | he
    · obtain ⟨⟨pl, j⟩, m, rfl⟩ := List.mem_map.1 he
      have m := zipIdx_mem.1 m
      cases pl with
      | reg l => exact absurd rfl (cs _ (List.mem_of_getElem? m) l)
      | cell b c =>
        exact ⟨rd s'.mem β b (8 * c) 8, by show _ = _; rw [List.getD_eq_getElem?_getD, List.getElem?_map, m]; rfl,
          fun _ _ j hj _ => (byteOf_rd _ _ _ _ _ _ hj (Nat.le_refl _)).symm⟩
    · have := b.places e he
      obtain ⟨pl, v⟩ := e
      cases pl with
      | reg l => exact k _ _ _ (no _ he) this
      | cell b c => exact let ⟨w, i, j⟩ := this; ⟨w, k _ _ _ (no _ he) i, j⟩
  · rcases b.mem a with q | ⟨r, r1, r2, o, o1, o2, v, hv⟩
    · exact .inl q
    · exact .inr ⟨r, r1, r2, o, o1, o2, v, List.mem_append_right _ hv⟩

end Isa
