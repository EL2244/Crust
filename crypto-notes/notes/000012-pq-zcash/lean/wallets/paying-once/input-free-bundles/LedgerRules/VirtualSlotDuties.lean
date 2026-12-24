import LedgerRules.SafeChain
import LedgerRules.VirtualRowDuties
import LedgerRules.VirtualPairDuty
/-! The instance virtLock meets the slot's duties on every witnessed chain, for any history and authority slot. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.VirtSlotLock List
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {Au : Auth} {age : U} {d : Nat}
theorem vt_of {D y} (h : VirtSlotLock.VT o D y) : Safe.VT o D y := let ⟨t, x, m, e, l, _⟩ := h; ⟨t, l, x, m, e⟩
def Slot.u (N : Sound o P Hs) (hV : P.vt = virtLock age d) : Slot o P Hs where
  toSound := N
  aC q r := VirtSlotLock.aC o r q
  gC q x r := vC o r q x
  va _ q r := by rw [hV]; exact vt_of a_tag
  vg _ q x r := by
    rw [hV]; split
    · exact vt_of key_tag
    · next h => exact (g_tag (Bool.eq_false_iff.2 h)).imp vt_of vt_of
variable (o) in
abbrev AP.lk (a : AP W) : Bool := VirtSlotLock.lk (val o) a.p.row
variable (o) in
abbrev AP.step (a : AP W) : Bool := VirtSlotLock.step (val o) a.p.row
variable (o) in
abbrev AP.c (a : AP W) : W := VirtSlotLock.key (val o) a.p.row a.p.o
variable {N : Sound o P Hs} {hV : P.vt = virtLock age d} {Sg : W × W → Prop} {D : List (Call W)} {z : WB W}
  {lv : List (List W)} {vs : List (View W)} {Z : List (WB W)}
/-- a virtual action of a witnessed body -/
structure VAct (o : Ops W) (P : Par) (Hs : Hist) (age : U) (d : Nat) (D : List (Call W)) (x : U) (a : AP W) : Prop where
  ok : Ok o a.p.row a.p.o x age
  calls : vC o a.p.row a.p.o x ⊆ D
  len : a.p.row.path.length = d
  desc : a.p.a (val o) P a.rho = VirtSlotLock.a (val o) a.p.row a.p.o
  nk : a.nk o P x = (a.lk o, a.c o, n (val o) a.p.row)
  leaf : a.p.leaf (val o) P a.rho x = (a.step o, VirtSlotLock.leaf (val o) a.p.row a.p.o x)
  lock : a.lk o = true → a.g = (Hs.Nf (val o) (a.c o) x, Hs.Nf (val o) (a.c o) (x + 1))
  pair : a.lk o = false → a.g = (word (val o) a.p.row a.p.o x 0, word (val o) a.p.row a.p.o x 1)
theorem step_lk {r : Rw W} (s : VirtSlotLock.step (val o) r = true) : VirtSlotLock.lk (val o) r = false ∧ nz (val o) r = true := by
  simpa [VirtSlotLock.step] using s
variable (c : Cx o P D)
include c
theorem APk.vact {k a} (p : APk (.u N hV) D z k a) (v : a.isV o P = true) : VAct o P Hs age d D z.b.x a := by
  obtain ⟨sp, _, ck⟩ := p.ok.kind v
  have iv : a.p.isV (val o) P = true := v
  have ky : a.p.key (val o) P z.b.x = (a.lk o, a.c o, n (val o) a.p.row) := by simp only [Pos.key, iv, sp, hV]; rfl
  have g0 := p.ok.g0; have g1 := p.ok.g1; have sh := p.row
  simp only [Pos.g0, Pos.g1, p.e, ky, iv] at g0 g1
  simp only [Par.ok, c.ok.on, Bool.false_or, p.e] at ck
  rw [hV] at ck sh
  refine ⟨chk_iff.1 ck, (p.virt v).2, congrArg (·.2.2.2) sh, by simp only [Pos.a, iv, hV]; rfl, ky, by simp only [Pos.leaf, iv, sp, hV]; rfl,
    fun l => ?_, fun l => ?_⟩
  · rw [l] at g0 g1; exact Prod.ext g0 g1
  · rw [l, hV] at g0 g1; exact Prod.ext g0 g1
/-- Bind covers every handle: it opens on the au that the cell's S names, and that au signed -/
theorem BOk.bind {N : Slot o P Hs} (h : BOk Au N Sg D z) {k} (hk : k < z.c) :
    (z.vw k).pos.map (·.o) = (z.sw k).blinds.map (owOf (val o) (z.sw k).au) ∧ (∀ b ∈ (z.sw k).blinds, (DomainTagNumber.ow, [(z.sw k).au, b]) ∈ D) ∧
    Sg ((z.sw k).au, (z.sw k).msg (val o) P (z.b.spub o P k)) := by
  obtain ⟨s, cs, g⟩ := h.s k hk; obtain ⟨_, l, e⟩ := h.lkC hk; obtain ⟨_, _, cv, _⟩ := h.v k hk
  simp only [callsS, append_subset, cons_subset] at cs
  have := (c.two (l (.tail _ (.head _))) cs.1.2.1 (e.symm.trans s.opn)).1
  exact ⟨(c.rk (cv (by simp [callsV])) cs.1.1 this).2, fun b m => cs.2 (mem_map_of_mem m), g⟩
theorem BOk.handle {N : Slot o P Hs} (h : BOk Au N Sg D z) {k a} (p : APk N D z k a) :
    ∃ b ∈ (z.sw k).blinds, owOf (val o) (z.sw k).au b = a.p.o :=
  mem_map.1 ((h.bind c p.lt).1 ▸ mem_map_of_mem (f := (·.o)) (of_mem_zip p.mem).2)
/-- a W word is shown by a STEP or ROOT with that key, date and slot -/
theorem BOk.wword (h : BOk Au (.u N hV) Sg D z) {a} (m : a ∈ z.aps o P) {mu x i b} (q : wC o mu x i b ∈ D)
    (e : wOf (val o) mu x i b = a.g.1 ∨ wOf (val o) mu x i b = a.g.2) : a.isV o P = true ∧ a.lk o = false ∧ a.c o = mu ∧
      xp (val o) a.p.row z.b.x = x ∧ ip (val o) a.p.row = i := by
  have t : Tag o D DomainTagNumber.vw (wOf (val o) mu x i b) := ⟨_, q, rfl⟩
  have nf : ∀ {k j}, N.nfC k j ⊆ D → wOf (val o) mu x i b ≠ Hs.Nf (val o) k j := fun s e => by
    obtain ⟨_, r, t'⟩ := nf_tag (.u N hV) s; cases c.tag t (e ▸ t'); exact absurd r (by decide)
  obtain ⟨k, _, p⟩ := h.ap m
  cases v : a.isV o P
  · cases s : a.p.sp
    · obtain ⟨e0, _, e2, e3⟩ := p.out c (by simp [AP.out, v, s])
      rcases e with e | e
      · cases c.tag t (e ▸ e0 ▸ p.cmT)
      · cases c.tag t ⟨_, e2, e.trans e3⟩
    · have f := p.nf; have g := p.shows c s; rw [p.spk c s] at f
      simp only [Shows, UInt64.ofNat_toNat] at g
      exact (e.elim (fun e => nf f.1 (e.trans g.1)) fun e => nf f.2 (e.trans g.2)).elim
  · have u := p.vact c v; have f := p.nf; rw [u.nk] at f
    cases l : a.lk o
    · have w := mem_step l u.calls; rw [u.pair l] at e
      rcases e with e | e
      · have := w_inj c.nc c.num q w.2.2.2.1 e; exact ⟨rfl, rfl, this.1.symm, this.2.1.symm, this.2.2.1.symm⟩
      · have := w_inj c.nc c.num q w.2.2.2.2.1 e; exact ⟨rfl, rfl, this.1.symm, this.2.1.symm, this.2.2.1.symm⟩
    · rw [u.lock l] at e; exact (e.elim (nf f.1) (nf f.2)).elim
/-- a W word whose mu opens on H_ow(au, bl) lies in a cell that au signed -/
theorem BOk.u3 (h : BOk Au (.u N hV) Sg D z) {k a} (hk : k < z.c) (m : a ∈ z.cell o P k) {au bl lam x i b}
    (q1 : (DomainTagNumber.ow, [au, bl]) ∈ D) (q2 : (DomainTagNumber.mu, [owOf (val o) au bl, lam]) ∈ D) (q3 : wC o (muOf (val o) (owOf (val o) au bl) lam) x i b ∈ D)
    (e : wOf (val o) (muOf (val o) (owOf (val o) au bl) lam) x i b = a.g.1 ∨ wOf (val o) (muOf (val o) (owOf (val o) au bl) lam) x i b = a.g.2) :
    a.p.o = owOf (val o) au bl ∧ (z.sw k).au = au ∧ Sg (au, (z.sw k).msg (val o) P (z.b.spub o P k)) := by
  obtain ⟨v, l, e, _⟩ := h.wword c (WB.mem_aps hk m) q3 e
  have p := h.cell hk m
  have e := (c.two (mem_step l (p.vact c v).calls).2.1 q2 ((step_eq l).1.symm.trans e)).1
  obtain ⟨b, mb, eb⟩ := h.handle c p; obtain ⟨_, ow, g⟩ := h.bind c hk
  have := (c.two (ow b mb) q1 (eb.trans e)).1
  exact ⟨e, this, this ▸ g⟩
variable (o P) in
abbrev allA (Z : List (WB W)) : List (WB W × AP W) := Z.flatMap fun z => (z.aps o P).map (z, ·)
omit c in
variable (Au) in
/-- what the slot's theorems use of a witnessed chain with mints M -/
structure UOk (N : Slot o P Hs) (Sg : W × W → Prop) (D : List (Call W)) (lv : List (List W)) (vs : List (View W)) (Z : List (WB W))
    (M : List (Nat × Mk W)) : Prop where
  body : ∀ z ∈ Z, BOk Au N Sg D z ∧ ∃ n ≤ z.t, n < 2 ^ P.dH ∧ P.x n = z.b.x.toNat
  once : PairOnce o P Hs → (ChainCircuits.acts vs).Nodup
  acts : ChainCircuits.acts vs = Z.flatMap fun z => z.b.pairs.map (z.b.x.toNat, ·)
  age : ∀ z ∈ Z, 0 < z.b.pairs.length → z.t / P.E ≤ z.b.x.toNat + 1
  key_once : (allA o P Z).Pairwise fun x y => (x.2.nk o P x.1.b.x).1 = true → (y.2.nk o P y.1.b.x).1 = true →
    (x.2.nk o P x.1.b.x).2.1 = (y.2.nk o P y.1.b.x).2.1 → ¬ ∃ m ≤ x.1.t, P.x m = x.1.b.x.toNat ∧ (y.2.nk o P y.1.b.x).2.2.toNat ≤ (m - 1) / P.E
  under : ∀ {z k a g}, z ∈ Z → APk N D z k a → a.p.leaf (val o) P a.rho z.b.x = (true, g) → g ≠ zero o →
    ∃ i, ((∃ y ∈ Z, y.t = i ∧ g ∈ y.b.leaves) ∨ ∃ n, (i, n) ∈ M ∧ n.cm o = g) ∧ ∃ n ≤ z.t, i < n ∧ P.x n = z.b.x.toNat
  roots : Z.Pairwise fun y z => ∀ r ∈ z.roots o P, r ∉ y.roots o P
  spend : ∀ y ∈ Z, ∀ z ∈ Z, ∀ a ∈ y.sps o P, ∀ b ∈ z.sps o P, a.mkk o P = b.mkk o P → a.cm o P = b.cm o P
  born : ∀ z ∈ Z, ∀ a ∈ z.sps o P, (∃ y ∈ Z, y.t < z.t ∧ ∃ n ∈ y.mks o P, n.psi = a.p.f) ∨ Tag o D DomainTagNumber.mt a.p.f
  mint : ∀ m ∈ M, cmC o m.2.k m.2.psi m.2.v ∈ D
variable {M : List (Nat × Mk W)}
theorem Fam.Ok.dated {F : Fam o P Hs} (H : F.Ok Sg D lv vs Z M) (m : z ∈ Z) :
    (∃ n ≤ z.t, n < 2 ^ P.dH ∧ P.x n = z.b.x.toNat) ∧ (0 < z.b.pairs.length → z.t / P.E ≤ z.b.x.toNat + 1) := by
  have f : ∀ {vs s}, Run o P Hs vs s → vs.length < 2 ^ P.dH ∧ ∀ g ∈ ChainCircuits.actsT vs, g.1 ≤ Hs.exp g.2.1 := fun r => by
    induction r with
    | nil => exact ⟨Nat.two_pow_pos _, nofun⟩
    | snoc _ f _ ih =>
      simp only [ChainCircuits.actsT, zipIdx_append, flatMap_append, forall_mem_append] at ih ⊢
      exact ⟨by simpa using f.1, ih.2, fun g m => by simp at m; obtain ⟨a, b, e, q, rfl⟩ := m; exact (f.2.2 _ q).2⟩
  obtain ⟨_, r⟩ := H.run; have k := (H.body z m).1.count
  obtain ⟨n, a, b, e, _⟩ := (H.body z m).2 0 ((H.body z m).1.cells (Fam.cx c _)).1
  refine ⟨⟨n, a, Nat.lt_of_le_of_lt b (f r).1, e⟩, fun ps => ?_⟩
  have := (f r).2 _ (H.actsT ▸ mem_flatMap.2 ⟨z, m, mem_map_of_mem (getElem_mem ps)⟩)
  have x : Hs.exp _ + _ + 1 = (_ + 2) * P.E := (F.N 0).exp.2 z.b.x.toNat
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 (show z.t < (z.b.x.toNat + 2) * P.E by simp only at this; omega))
theorem Fam.Ok.uok {N : Slot o P Hs} (H : (Fam.const Au N c.ok).Ok Sg D lv vs Z M) : UOk Au N Sg D lv vs Z M where
  body z m := ⟨(H.body z m).1, (H.dated c m).1⟩
  once po := let ⟨_, r⟩ := H.run; po r
  acts := H.acts
  age _ m := (H.dated c m).2
  key_once := (H.key_once c :)
  under an p e n := by
    have a := p.climb; have b := p.ok.path; rw [← p.rho, p.e, e] at b; rw [e] at a
    obtain ⟨i, l, e, m, _, r⟩ := H.under c (H.body _ an).2 p.lt a p.len (b rfl) n
    exact ⟨i, H.leaf i l e _ m, r⟩
  roots := (H.roots c :)
  spend y my z mz _ a _ b e := (note_cm (mem_filter.1 a).2).symm.trans ((congrArg (Note.cm o)
    (H.same_note c (H.body y my).1 (H.body y my).2 (H.body z mz).1 (H.body z mz).2 a b (.inr e))).trans (note_cm (mem_filter.1 b).2))
  born z m _ a := by
    obtain ⟨_, l, n, ⟨y, my, rfl, mn⟩ | mn, _, _, _, e, _⟩ := H.birth c (H.body z m).1 (H.body z m).2 a
    · exact .inl ⟨y, my, l, n, mn, e⟩
    · exact .inr (e ▸ (H.mint _ mn).2.2.2)
  mint m a := (H.mint m a).1
theorem COk.uok {N : Slot o P Hs} (H : COk Au N Sg D lv vs Z) : UOk Au N Sg D lv vs Z [] := (H.fam c).uok c
variable (H : UOk Au (.u N hV) Sg D lv vs Z M)
include H
theorem UOk.vact {x} (m : x ∈ allA o P Z) (v : x.2.isV o P = true) : VAct o P Hs age d D x.1.b.x x.2 := by
  obtain ⟨z, mz, m⟩ := mem_flatMap.1 m; obtain ⟨a, ma, rfl⟩ := mem_map.1 m
  obtain ⟨_, _, p⟩ := (H.body z mz).1.ap ma; exact p.vact c v
/-- at most one LOCK for each key on a chain -/
theorem UOk.u1 : (allA o P Z).Pairwise fun x y => x.2.isV o P = true → y.2.isV o P = true → x.2.lk o = true → y.2.lk o = true →
    x.2.c o ≠ y.2.c o := H.key_once.imp_of_mem fun {x _} mx my r v v' l l' e => by
  have u := H.vact c mx v; have u' := H.vact c my v'
  rw [u.nk, u'.nk] at r
  refine r l l' e ?_
  rw [← (key_birth c.nc c.num l l' (aC_sub.trans u.calls) (aC_sub.trans u'.calls) e).2]
  obtain ⟨z, mz, m⟩ := mem_flatMap.1 mx; obtain ⟨_, _, rfl⟩ := mem_map.1 m
  obtain ⟨n, a, _, b⟩ := (H.body z mz).2
  exact ⟨n, a, b, Nat.le_trans (u.ok.lock l).1 (Nat.le_trans (Nat.le_of_eq b.symm) (Nat.div_le_div_right (Nat.sub_le ..)))⟩
theorem UOk.pair_once (po : PairOnce o P Hs) : (allA o P Z).Pairwise fun x y => x.1.b.x = y.1.b.x → x.2.g ≠ y.2.g := by
  have e : ((allA o P Z).map fun x => (x.1.b.x.toNat, x.2.g)) <+ ChainCircuits.acts vs := by
    rw [H.acts, map_flatMap]
    exact Fam.flat_sub fun z m => by
      have := ((H.body z m).1.aps_sub c).map (z.b.x.toNat, ·); rw [map_map] at this; rw [map_map]; exact this
  have := (H.once po).sublist e; rw [Nodup, pairwise_map] at this
  exact this.imp fun n a b => n (by rw [a, b])
/-- no word of a STEP is shown by another action, earlier or later -/
theorem UOk.u2 (po : PairOnce o P Hs) : (allA o P Z).Pairwise fun x y => x.2.isV o P = true ∧ x.2.step o = true ∨
    y.2.isV o P = true ∧ y.2.step o = true → ∀ g, g = x.2.g.1 ∨ g = x.2.g.2 → g = y.2.g.1 ∨ g = y.2.g.2 → False := by
  have one : ∀ x ∈ allA o P Z, ∀ y ∈ allA o P Z, x.2.isV o P = true → x.2.step o = true → ∀ g, g = x.2.g.1 ∨ g = x.2.g.2 →
      g = y.2.g.1 ∨ g = y.2.g.2 → x.1.b.x = y.1.b.x ∧ x.2.g = y.2.g := fun x mx y my v s g a b => by
    have u := H.vact c mx v; obtain ⟨l, t⟩ := step_lk s; have w := mem_step l u.calls
    obtain ⟨z, mz, m⟩ := mem_flatMap.1 my; obtain ⟨a', ma, rfl⟩ := mem_map.1 m
    obtain ⟨v', l', e1, e2, e3⟩ : a'.isV o P = true ∧ a'.lk o = false ∧ VirtSlotLock.key (val o) a'.p.row a'.p.o = x.2.c o ∧
        xp (val o) a'.p.row z.b.x = xp (val o) x.2.p.row x.1.b.x ∧ ip (val o) a'.p.row = ip (val o) x.2.p.row := by
      rw [u.pair l] at a
      rcases a with rfl | rfl
      · exact (H.body z mz).1.wword c ma w.2.2.2.1 b
      · exact (H.body z mz).1.wword c ma w.2.2.2.2.1 b
    refine ⟨?_, by rw [u.pair l, (H.vact c my v').pair l']; simp only [word, e1, e2, e3]⟩
    cases t' : nz (val o) a'.p.row
    · have := (u.ok.gap s).1; rw [(root_eq (x := 0) t').2, (slot_eq (x := 0) t).2] at e3
      rw [← e3] at this; exact absurd this (by simp)
    · rw [(slot_eq t').1, (slot_eq t).1] at e2; exact e2.symm
  exact (H.pair_once c po).imp_of_mem fun mx my r s g a b => s.elim (fun s => let e := one _ mx _ my s.1 s.2 g a b; r e.1 e.2)
    fun s => let e := one _ my _ mx s.1 s.2 g b a; r e.1.symm e.2.symm
/-- the parent slot of a STEP is a leaf of an earlier body y or a mint, dated before the anchor -/
theorem UOk.u4 (ho : Gap.Ord o.lt) (h : BOk Au (.u N hV) Sg D z) (an : z ∈ Z) {a} (m : a ∈ z.aps o P) (v : a.isV o P = true)
    (s : a.step o = true) : let g := VirtSlotLock.leaf (val o) a.p.row a.p.o z.b.x
    ∃ i, ((∃ y ∈ Z, y.t = i ∧ g ∈ y.b.leaves) ∨ ∃ n, (i, n) ∈ M ∧ n.cm o = g) ∧ ∃ n ≤ z.t, i < n ∧ P.x n = z.b.x.toNat := by
  obtain ⟨k, _, p⟩ := h.ap m; have u := p.vact c v
  exact H.under an p (s ▸ u.leaf) (leaf_nz c.nc c.num ho s u.calls)
end LedgerRules.Safe
#print axioms LedgerRules.Safe.UOk.u1
#print axioms LedgerRules.Safe.UOk.u2
#print axioms LedgerRules.Safe.BOk.u3
#print axioms LedgerRules.Safe.UOk.u4
