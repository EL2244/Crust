import Proof.NoteSupply
/-! Named signed data, plans and accounts; no loss. -/
namespace ReadStatement
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Safe.Fam CompiledCircuits List
variable {c : Cfg} {o : LedgerRules.Ops W4} {P : Par} {Hs : Hist} {F : Fam o P Hs} {D : List (LedgerRules.Safe.Call W4)} {Sg : W4 × W4 → Prop} {ca : Blks} {Z : List (WB W4)} {z : WB W4} {n : Note}
theorem signed_inj (x : Cx o P D) {s t : Signed} (a : mC o (toHd s) ⊆ D) (b : mC o (toHd t) ⊆ D) (u : s.Fits) (v : t.Fits) (e : (toHd s).m o P = (toHd t).m o P) : s = t := by
  simp only [mC, toHd, cons_subset, append_subset, length_map] at a b; simp only [Hd.m, toHd, uN_on x.ok.on, u_on x.ok.on, length_map] at e; simp only [Signed.Fits, forall_mem_cons] at u v
  have := (x.nc.args a.1 b.1 e).2; simp only [cons.injEq, and_true] at this
  obtain ⟨e1, e2, e5, e6, e3, e4⟩ := this; obtain ⟨f1, f2, f3, f4⟩ := x.num.pk e1; obtain ⟨l1, l2⟩ := x.num.n2 e2
  have l1 := nat_inj u.2.2.2.2.1 v.2.2.2.2.1 l1; have l2 := nat_inj u.2.2.2.2.2.1 v.2.2.2.2.2.1 l2; have i := map_injective_iff.2 fun _ _ => toW_inj
  have e4 := i (x.tree a.2.1.1 b.2.1.1 (by simp [l1]) e4); simp only [memoRoot, length_map] at e3
  have e3 := congrArg flatten (x.nc.map (f := id) (fun _ _ => id) a.2.2 b.2.2 (x.tree a.2.1.2 b.2.1.2 (by simp [chunks_len, l2]) e3))
  rw [chunks_flat, chunks_flat, take_of_length_le (by simp; omega), take_of_length_le (by simp; omega)] at e3
  cases s; cases t; congr
  exacts [nat_inj u.1 v.1 f1, nat_inj u.2.1 v.2.1 f2, nat_inj u.2.2.1 v.2.2.1 f3, nat_inj u.2.2.2.1 v.2.2.2.1 f4, toW_inj (W4.toNat_inj (x.num _ _ (W4.toNat_lt _) (W4.toNat_lt _) e5)), toW_inj e6, i e3]
namespace Wd
variable (s : Wd c F D Sg ca Z) (m : z ∈ Z)
include s m
theorem txid (t) : toW ((toBody t z.b).s.m c) = z.b.m o P := by rw [(s.w.signed s.x.ok.on _).1, toHd_body t (s.H.body z m).1.short]
/-- the words under B of group j -/
theorem desc {j r} (l : j < z.c) (u : r < 4) : let y := (descs o (F.at' z.t) (z.x o (F.at' z.t) j) (z.vw j))[r]?; z.b.pairs[4 * j + r]? = none ∧ y = some (zero o) ∨ ∃ a ∈ z.cell o (F.at' z.t) j, z.b.pairs[4 * j + r]? = some a.g ∧
    (z.vw j).pos[r]? = some a.p ∧ ∃ t w, (t, w) ∈ D ∧ y = some (o.H t w) ∧ (t < 128 → a.isV o (F.at' z.t) = false ∧ (t, w) = (if a.p.sp then 10 else 11, [a.p.z, a.cm o P])) := by
  have b := (s.H.body z m).1; have C := s.w.C z.t; obtain ⟨p, q⟩ : ∃ p, (z.vw j).pos[r]? = some p := ⟨_, getElem?_eq_getElem (by rw [b.plen l, C]; omega)⟩
  have e : (descs o (F.at' z.t) (z.x o (F.at' z.t) j) (z.vw j))[r]? = some (if (z.b.pairs[4 * j + r]?).isSome then p.a (LedgerRules.ChainCircuits.val o) (F.at' z.t) (z.vw j).rho else zero o) := by
    rw [descs, getElem?_append_left (by simp [VPub.on, WB.glen, b.plen l, C, u]), getElem?_map, (getElem?_zip_eq_some (z := ((z.b.pairs[4 * j + r]?).isSome, p))).2 ⟨?_, q⟩]; rfl
    simp only [VPub.on, WB.x, LedgerRules.ChainCircuits.Body.vpub, C, getElem?_map, getElem?_range u, Option.map_some, Nat.mul_comm j]; cases z.b.pairs[4 * j + r]? <;> rfl
  rw [e]; cases g : z.b.pairs[4 * j + r]? with
  | none => exact .inl ⟨rfl, rfl⟩
  | some g' =>
    obtain ⟨-, p', q', k⟩ := s.cell m g; rw [show (4 * j + r) / 4 = j by omega] at q' k; rw [show (4 * j + r) % 4 = r by omega, q] at q'; cases q'; have y := b.cell l k
    refine .inr ⟨_, k, rfl, q, ?_⟩; cases v : AP.isV o (F.at' z.t) ⟨g', (z.vw j).rho, p⟩
    · exact ⟨_, _, y.pos (by cases h : p.sp <;> simp [LedgerRules.Safe.posC, h]), congrArg some (real_eq (cx s.x _).ok.on v _ 0).1, fun _ => ⟨rfl, rfl⟩⟩
    · obtain ⟨t, l, w, a, e⟩ := (F.N z.t).va (isV_on v) p.o p.row
      exact ⟨t, w, (y.virt v).1 a, by rw [← e, Pos.a, show p.isV _ _ = true from v]; rfl, by omega⟩
theorem plan {q : Plan} (f : q.Fits) (d : (q.msgs c).map toC ⊆ D) {t j A} {l : List Note} (dn : ∀ n ∈ l, Nd c D ca n) : let b := toBody t z.b; let ch := toChain ca; b.s.As[j]? = some A → A = ReadStatement.H c 16 ((q.msgs c).headD default).2 →
    b.x ≤ q.last ∧ q.acts.length = min 4 (b.s.n - 4 * j) ∧ (q.fee ≠ none ↔ j + 1 = b.s.As.length) ∧ (∀ f ∈ q.fee, b.fee ≤ f.2.2 ∧ f.2.2 ≤ f.2.1 ∧ b.cmF = ReadStatement.H c 5 [f.1, A, num (f.2.1 - b.fee)]) ∧ ∀ x ∈ q.acts.zipIdx (4 * j),
    (if x.1.1 then x.1.2.2 ∈ ch.leaves c else (b.pairs[x.2]?).map (·.1) = x.1.2.2) ∧ ∀ o ∈ l, o.cm c ∈ ch.leaves c → (x.1.1 ∧ x.1.2.2 = o.cm c ↔ b.Shows c x.2 o) := by
  intro b ch hA e; obtain ⟨h, an⟩ := s.H.body z m; have x := cx (F := F) s.x z.t
  obtain ⟨A', hA', rfl⟩ := Option.map_eq_some_iff.1 (getElem?_map.symm.trans hA); have lt : j < z.c := (List.getElem?_eq_some_iff.1 hA').1; have eA : z.A o j = A' := by simp [WB.A, hA']
  obtain ⟨-, k, e1⟩ := h.lkC lt; obtain ⟨v, -, cs, ex⟩ := h.v j lt; simp only [Plan.Fits, forall_mem_cons] at f
  simp only [Plan.msgs, cons_append, map_cons, map_append, cons_subset, append_subset, toC, headD_cons, LedgerRules.Safe.linkC] at d e k
  obtain ⟨-, e2⟩ := x.two k.2.1 d.1 (e1.symm.trans (eA.trans ((congrArg toW e).trans (s.w.h _)))); simp only [LedgerRules.ChainCircuits.Link.rest, u_on x.ok.on, uN_on x.ok.on] at e2
  have e2 := (x.nc.args k.1 d.2.1 (e2.trans (s.w.h _))).2; simp only [cons.injEq, s.w.pk] at e2
  have e3 := (x.nc.args (cs (show (DomainTagNumber.B, descs o _ (z.x o _ j) (z.vw j)) ∈ _ from .tail _ (.tail _ (.head _)))) d.2.2.1 (e2.1.trans (s.w.h _))).2
  have act : ∀ r < 4, z.b.pairs[4 * j + r]? = none ∧ q.acts[r]? = none ∨ ∃ a ∈ z.cell o (F.at' z.t) j, z.b.pairs[4 * j + r]? = some a.g ∧ (z.vw j).pos[r]? = some a.p ∧ a.isV o (F.at' z.t) = false ∧ q.acts[r]? = some (a.p.sp, ofW a.p.z, ofW (a.cm o P)) := fun r u => by
    have y := s.desc m lt u; rw [e3, show _[r]? = some (toW (((q.acts.map fun x => ((if x.1 then 10 else 11, [x.2.1, x.2.2]) : Msg)).map fun m => ReadStatement.H c m.1 m.2).getD r 0)) by interval_cases r <;> rfl] at y
    cases g : q.acts[r]? with
    | none => simp only [getD, getElem?_map, g, Option.map_none, Option.getD_none, ← s.w.z] at y; exact y.imp (⟨·.1, rfl⟩) fun ⟨_, _, _, _, _, _, a, e, _⟩ => (x.nc.ne a (Option.some.inj e).symm).elim
    | some w =>
      have a := d.2.2.2.1 (mem_map_of_mem (mem_map_of_mem (mem_of_getElem? g))); have ct : ledgerTag (if w.1 then 10 else 11) := by split <;> decide
      simp only [getD, getElem?_map, g, Option.map_some, Option.getD_some, s.w.h [_, _] ct] at y
      refine .inr (y.elim (fun e => (x.nc.ne a (Option.some.inj e.2)).elim) fun ⟨p, p1, p2, p3, _, _, a', e, i⟩ => ⟨p, p1, p2, p3, ?_⟩)
      obtain ⟨rfl, rfl⟩ := x.nc.args a a' (Option.some.inj e); obtain ⟨i, i'⟩ := i (by dsimp only; split <;> decide); simp only [Prod.mk.injEq, map_cons, cons.injEq] at i'
      refine ⟨i, congrArg some (Prod.ext ?_ (Prod.ext (toW_inj i'.2.1) (toW_inj i'.2.2.1)))⟩; revert i'; cases w.1 <;> cases p.p.sp <;> simp
  have e4 : (if j + 1 = z.c then feeDesc (LedgerRules.ChainCircuits.val o) (F.at' z.t) (z.vw j).kF (z.vw j).w (z.vw j).cap else zero o) = toW (((q.fee.toList.map fun x => ((12, [x.1, num x.2.1 x.2.2]) : Msg)).map fun m => ReadStatement.H c m.1 m.2).getD 0 0) := by
    have := congrArg getLast? e3; rw [descs, getLast?_concat] at this; simp only [WB.x, LedgerRules.ChainCircuits.Body.vpub, beq_iff_eq] at this; exact Option.some.inj this
  have fc : feeC o (z.vw j).kF (z.vw j).w (z.vw j).cap ∈ D := cs (by simp [callsV]); simp only [feeDesc, u_on x.ok.on, uN_on x.ok.on] at e4
  have n4 : ∀ r < 4, (r < q.acts.length ↔ 4 * j + r < z.b.n.toNat) := fun r u => by
    rw [← h.count.2.2.1]; rcases act r u with ⟨a, b⟩ | ⟨_, _, a, _, _, b⟩; simp at a b; omega; exact iff_of_true (List.getElem?_eq_some_iff.1 b).1 (List.getElem?_eq_some_iff.1 a).1
  refine ⟨?_, by have := n4 0; have := n4 1; have := n4 2; have := n4 3; show _ = min 4 (z.b.n.toNat - _); omega, and_assoc.1 ⟨?_, fun ⟨w, i⟩ u => ?_⟩⟩
  · have := v.win; rw [ex, show (z.vw j).x1 = .ofNat q.last from congrArg W4.c e2.2.2.1, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat'] at this; exact this.trans (Nat.mod_le ..)
  · rw [show b.s.As.length = z.c from length_map _]; cases g : q.fee with
    | none => simp only [g] at e4; split at e4; exact (x.nc.ne fc (e4.trans s.w.z.symm)).elim; simpa
    | some y =>
      simp only [g, Option.toList, map_cons, map_nil, getD_cons_zero, s.w.h (t := 12) [_, _], flatMap_singleton, forall_mem_cons, cons_subset] at e4 d f; split at e4; swap; exact (x.nc.ne d.2.2.2.2.1 e4.symm).elim
      next l =>
      obtain ⟨g1, g2⟩ := x.two fc d.2.2.2.2.1 e4; rw [Alg.n2, s.w.pk] at g2; have g3 : (z.vw j).w = .ofNat y.2.1 := congrArg W4.a g2; have g4 : (z.vw j).cap = .ofNat y.2.2 := congrArg W4.b g2
      obtain ⟨a, -, a1, a2, -⟩ := h.chg x; simp only [WB.chg, Mk.cm, ← l, Nat.add_sub_cancel, g1, g3, g4, eA, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat'] at a a1 a2
      have a3 : z.b.fee.toNat ≤ y.2.2 ∧ y.2.2 ≤ y.2.1 := by omega
      refine ⟨by simpa, fun _ u => ?_⟩; cases u
      exact ⟨a3.1, a3.2, toW_inj (a.trans (by rw [s.w.cm, show b.fee = z.b.fee.toNat from rfl, UInt64.ofNat_sub (a3.1.trans a3.2), UInt64.ofNat_toNat]; rfl))⟩
  obtain ⟨u1, u2⟩ := mem_zipIdx_iff_le_and_getElem?_sub.1 u; obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le u1; rw [Nat.add_sub_cancel_left] at u2; have r4 := (List.getElem?_eq_some_iff.1 u2).1.trans_le f.1
  obtain ⟨-, y⟩ | ⟨a, k, g, p, i, y⟩ := act r r4; cases y.symm.trans u2
  cases y.symm.trans u2; have y := h.cell lt k; have g' : b.pairs[4 * j + r]? = some (.map ofW ofW a.g) := getElem?_map.trans (congrArg _ g); have k' := WB.mem_aps lt k
  refine ⟨?_, fun n u l => ⟨fun ⟨e, e'⟩ => ⟨_, g', .inl (s.spent (dn n u) m k' e (congrArg toW e'))⟩, fun ⟨_, e, e'⟩ => ?_⟩⟩
  · dsimp only; split
    · next sp => obtain ⟨_, l, el, u, _⟩ := s.H.under s.x an lt (y.path x sp).1 y.len (y.path x sp).2 (x.nz y.cmT); exact s.leaf.2 (mem_flatten.2 ⟨l, mem_of_getElem? el, u⟩)
    · next sp => rw [g']; exact congrArg (some <| ofW ·) (y.out x (by rw [LedgerRules.Safe.AP.out, i, Bool.eq_false_iff.2 sp]; rfl)).1
  · cases g'.symm.trans e; have := s.hit (dn n u) m k' e'; exact ⟨this.1, toW_inj (s.same (dn n u) m k' this l)⟩
theorem acct {Ver} (g : ∀ x, Sg x → SgQ o 4 1 Ver D x) {a : Acct} (f : a.t < 2 ^ 64 ∧ a.ks.length ≤ 16) (d : (a.msgs c).map toC ⊆ D) (dn : Nd c D ca n) (e : n.ak = ReadStatement.H c 1 ((a.msgs c).headD default).2) {t i} (h : (toBody t z.b).Shows c i n) :
    ∃ lo hi, ∃ s : List ℕ, lo ≤ i / 4 ∧ i / 4 < hi ∧ hi < 2 ^ 64 ∧ s.Nodup ∧ max 1 a.t ≤ s.length ∧ ∀ p ∈ s, ∃ k ∈ a.ks[p]?, Ver (toW k.1, toW (ReadStatement.H c 20 [(toBody t z.b).s.m c, num lo hi])) := by
  obtain ⟨l, y, k, -, -, u⟩ := s.shows dn m h; have b := (s.H.body z m).1; have x := cx (F := F) s.x z.t; obtain ⟨v, -, sg⟩ := b.s _ l
  let p : Quo W4 := ⟨.ofNat a.t, a.ks.map (.map toW toW), toW a.hv⟩
  have lv : ((a.ks.map fun k => ((194, [k.1, k.2]) : Msg)).map fun m => ReadStatement.H c m.1 m.2).map toW = p.lv o := by simp only [Quo.lv, p, map_map]; exact map_congr_left fun _ _ => s.w.h (t := 194) [_, _]
  obtain ⟨r, r'⟩ := s.w.tree (t := 193) (by decide) 4 ((a.ks.map fun k => ((194, [k.1, k.2]) : Msg)).map fun m => ReadStatement.H c m.1 m.2) (by simpa using f.2); rw [lv] at r r'
  replace e := congrArg toW e; have w : toW (num a.t 1 4) = (LedgerRules.ChainCircuits.val o).pk p.t 1 (.ofNat 4) 0 := (s.w.pk ..).symm
  simp only [Acct.msgs, cons_append, map_cons, map_append, cons_subset, append_subset, toC, headD_cons, s.w.h (t := 1) [_, _], s.w.h (t := 192) [_, _, _], r, w] at d e
  have cl := s.calls dn; simp only [cons_subset, e] at cl
  have au := x.owner (K := ⟨p.au o 4, toW a.bl, toW n.nk, .z⟩) b l k u.1 (cons_subset.2 ⟨d.1, cons_subset.2 ⟨cl.2.2.2.1, cons_subset.2 ⟨cl.2.2.1, nil_subset _⟩⟩⟩)
    (by simp only [AP.note, PK.pk, u_on x.ok.on, (sp_eq (o := o) x.ok.on u.1 y.rho).1, u.2.1, u.2.2.1, e]; rfl)
  obtain ⟨z', n1, n2, n3, n4⟩ := g _ sg p (cons_subset.2 ⟨d.2.1, append_subset.2 ⟨List.Subset.trans r' d.2.2.2, by have := d.2.2.1; rw [map_map] at this ⊢; exact this⟩⟩) au.symm
  have rg := v.rng; have cn := (b.cells x).2.2; have := z.b.n.toNat_lt; have := length_pos_iff.2 n2
  simp only [Hd.spub, p, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat'] at rg n3
  refine ⟨(z.sw (i / 4)).lo.toNat, (z.sw (i / 4)).hi.toNat, z', by omega, by omega, UInt64.toNat_lt _, n1, by omega, fun j q => ?_⟩
  obtain ⟨_, q1, q2⟩ := n4 j q; obtain ⟨k, q3, rfl⟩ := Option.map_eq_some_iff.1 (getElem?_map.symm.trans q1)
  refine ⟨k, q3, ?_⟩; simp only [SWit.msg, msgOf, u_on x.ok.on, Alg.n2, s.w.pk] at q2
  simp only [s.w.h (t := 20) [_, _], map_cons, s.txid m, num, UInt64.ofNat_toNat]; exact q2
end Wd
theorem noLoss : NoLoss := fun c o P Hs F Sg Ver D ca N w tm f d ⟨x, Z, eb, H, L⟩ g => by
  have s : Wd c F D Sg ca Z := ⟨w, x, eb, H, L⟩
  simp only [Claims.msgs, map_append, append_subset, map_flatMap, ch_len] at d
  have sub : ∀ {α} {l : List α} {f : α → List (LedgerRules.Safe.Call W4)} {a}, l.flatMap f ⊆ D → a ∈ l → f a ⊆ D := fun h m _ q => h (mem_flatMap.2 ⟨_, m, q⟩)
  have dn : ∀ n ∈ N.notes, Nd c D ca n := fun n m => ⟨f.1 n m, by rw [map_append]; exact (sub d.1.1.1 m :)⟩
  rintro (e | e | (e | ⟨b, m, e⟩) | ⟨a, m, n, u, e, -, b, k, i, h, q⟩); exact s.noSup dn e; exact s.noDbl dn e
  · refine e (.of_map toW ?_); rw [map_map, ch_map (g := (·.m o P)) fun t y m => ?_, ← eb, map_map]; exact L.oneTx
    obtain ⟨z, k, rfl⟩ := mem_map.1 (eb ▸ m); exact s.txid k t
  · have := tm b m; obtain ⟨z, k, y⟩ := s.mem m; have h := (H.body z k).1
    rcases e with e | e | ⟨t, u, e, r⟩ | ⟨q, u, j, A, a, e, r⟩; omega; omega
    · have sh := h.short; simp only [Hd.short, Bool.and_eq_true, decide_eq_true_eq] at sh; rw [y] at e r
      exact r (signed_inj x (List.Subset.trans (w.signed x.ok.on t).2 (sub d.1.1.2 u :)) (toHd_body _ h.short ▸ mC_sub h.hd) (f.2.1 t u) (by simp only [Signed.Fits, toBody, forall_mem_cons, UInt64.toNat_lt, length_map]; simp; omega)
        ((w.signed x.ok.on t).1.symm.trans ((congrArg toW e).trans (w.signed x.ok.on _).1)))
    · rw [y] at a r; exact r (s.plan k (f.2.2.1 q u) (sub d.1.2 u :) dn a e)
  · obtain ⟨z, k, y⟩ := s.mem k; rw [y] at h q; exact q (s.acct k g (f.2.2.2 a m) (sub d.2 m :) (dn n u) e h)
#print axioms noLoss
end ReadStatement
