import LedgerRules.SpreadQuorum
import LedgerRules.SafeAcct
import LedgerRules.ProfileRefine
/-! The spread quorum: a bundle's S evidence gives the box's S under SgQ, cell by cell; honest rows pass; naturality. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits
/-- a proof device -/
def spreadBare (C r d : Nat) (alg : UInt64 := 1) : Auth := { spreadAu C r d alg with met := fun _ _ _ _ => [] }
theorem RS_s {W : Type} [DecidableEq W] {o : Ops W} {P Hs r d alg x w l} : RS o P Hs r d alg (.s x) (.s w) = some l ↔
    R o P Hs (spreadBare P.C r d alg) (.s x) (.s w) = some l ∧ P.ok (spreadMet (val o) P r d alg x w) = true := by
  rw [R_s, RS, SS, Par.ok, List.all_append]; simp only [Option.ite_none_right_eq_some, Bool.and_eq_true]
  exact ⟨fun ⟨⟨a, b, c⟩, e⟩ => ⟨⟨⟨a, b⟩, e⟩, c⟩, fun ⟨⟨⟨a, b⟩, e⟩, c⟩ => ⟨⟨a, b, c⟩, e⟩⟩
end LedgerRules.ChainCircuits
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {D : List (Call W)} {r d : Nat} {alg : U} {Ver : W × W → Prop}
theorem times_val (x : U) : ∀ n, times (val o) x n = .ofNat (x.toNat * n)
  | 0 => rfl | 1 => by simp [times]
  | n + 2 => by rw [times, times_val x (n + 1), vadd, Nat.mul_succ x.toNat (n + 1), UInt64.ofNat_add, UInt64.ofNat_toNat]
theorem ltN {j} {t : U} (a : j < 2 ^ 64) : (UInt64.ofNat j < t) ↔ j < t.toNat := by rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat', Nat.mod_eq_of_lt a]
def plc (o : Ops W) (l : List (Ro W)) (i : Nat) : U := (l.map (·.place (val o))).getD i 0
theorem riseS_iff (t b : U) (kr : W) (l : List (Ro W)) : ∀ (j : Nat) (y : Ro W), j + l.length < 2 ^ 64 → (allOk (riseS (val o) t kr b (.ofNat j) (y.place (val o)) l) ↔
    (∀ u ∈ l, (u.under (val o) kr).2.ok) ∧ (∀ i < l.length, j + i < t.toNat → plc o (y :: l) i < plc o (y :: l) (i + 1)) ∧
    (j + l.length < t.toNat → plc o (y :: l) l.length ≤ b)) := by
  induction l with
  | nil => intro j y a; simp only [allOk, riseS, forall_mem_singleton]; simp [Chk.ok, plc, ltN (show j < _ from a), imp_iff_not_or]
  | cons u l ih =>
    intro j y a
    have e : (val o).inc (.ofNat j) = .ofNat (j + 1) := by rw [vinc, UInt64.ofNat_add]; rfl
    simp only [length_cons] at a
    have ih := ih (j + 1) u (by omega)
    simp only [allOk, riseS, forall_mem_cons, e, length_cons, Nat.forall_lt_succ_left] at ih ⊢
    rw [ih]
    simp only [Chk.ok, vlt, ltN (show j < 2 ^ 64 by omega), plc, map_cons, getD_cons_succ, getD_cons_zero, Nat.add_zero, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq, ← imp_iff_not_or, Nat.add_assoc, Nat.add_comm 1]
    tauto
variable (o P) in
def gamC (r : Nat) (z : W) (k b lo hi : U) : List (Call W) := [(DomainTagNumber.al, [o.H DomainTagNumber.sq [z, (val o).pk k b (.ofNat r) 0], (val o).n2 lo hi]), (DomainTagNumber.sq, [z, (val o).pk k b (.ofNat r) 0])]
def pre (k hi : U) : U := (if 0 < k then k else hi) - 1
variable (o P r d alg) in
/-- the calls of the rows -/
def spC (x : SPub W U) (w : SWit W U Bool) : List (Call W) := match w.auth with
  | ⟨kr :: hv :: z :: zP :: rP :: bl :: hs, [t, b, bP], _, _⟩ :: l => let g := gam (val o) r zP (pre x.k w.hi) bP w.lo w.hi; let os := owOf (val o) w.au bl :: hs
    [(DomainTagNumber.au, [(val o).pk t (algW alg) (.ofNat d) 0, kr, hv]), (DomainTagNumber.ow, [w.au, bl]), (DomainTagNumber.rk, g :: os), (DomainTagNumber.A, [rkOf (val o) P g os, rP])] ++
    gamC o r z x.k b w.lo w.hi ++ gamC o r zP (pre x.k w.hi) bP w.lo w.hi ++ rowC o l
  | _ => []
/-- what the checks say, in numbers -/
theorem met_iff (on : ∀ c, P.off c = false) (rl : r < 2 ^ 32) {x : SPub W U} {w : SWit W U Bool} {kr hv z zP rP bl hs t b bP e f y l} {k : Nat}
    (a : w.auth = ⟨kr :: hv :: z :: zP :: rP :: bl :: hs, [t, b, bP], e, f⟩ :: y :: l) (xk : x.k = .ofNat k) (kl : k < 2 ^ 16) (ln : l.length + 1 = r) :
    P.ok (spreadMet (val o) P r d alg x w) = true ↔ let j := if r < t.toNat then k * r else 0
      w.au = auOf (val o) alg d t [kr, hv] ∧ (r < t.toNat → w.al = gam (val o) r z x.k b w.lo w.hi) ∧
      (r < t.toNat → x.Ap = cellOf (val o) (rkOf (val o) P (gam (val o) r zP (pre x.k w.hi) bP w.lo w.hi) (owOf (val o) w.au bl :: hs)) rP) ∧
      (r < t.toNat → t ≤ .ofNat (w.hi.toNat * r)) ∧ (r < t.toNat → 0 < k → j < t.toNat → bP < plc o (y :: l) 0) ∧
      (∀ u ∈ y :: l, (u.under (val o) kr).2.ok) ∧ (∀ i, i + 1 < r → j + 1 + i < t.toNat → plc o (y :: l) i < plc o (y :: l) (i + 1)) ∧
      (j + r < t.toNat → plc o (y :: l) (r - 1) ≤ b) := by
  have m : k * r < 2 ^ 48 := Nat.lt_of_lt_of_eq (Nat.mul_lt_mul'' kl rl) (by decide)
  have kn : x.k.toNat = k := by rw [xk, UInt64.toNat_ofNat']; omega
  have up : (0 : U) < x.k ↔ 0 < k := by rw [UInt64.lt_iff_toNat_lt, kn]; rfl
  obtain ⟨j, ej, jl⟩ : ∃ j, j = (if r < t.toNat then k * r else 0) ∧ j < 2 ^ 48 := ⟨_, rfl, by split <;> omega⟩
  have e1 : (if r < t.toNat then UInt64.ofNat (k * r) else 0) = .ofNat j := by rw [ej]; split <;> rfl
  have e2 : UInt64.ofNat j + 1 = .ofNat (j + 1) := by rw [UInt64.ofNat_add]; rfl
  have h := riseS_iff (o := o) t b kr l (j + 1) y (by omega)
  simp only [← ej, spreadMet, a, Par.ok, on, Bool.false_or, all_append, all_cons, all_nil, Bool.and_eq_true, all_eq_true, vlt, vcN, vselN, times_val, kn,
    ltN (show r < 2 ^ 64 by omega), decide_eq_true_eq, e1, vinc, e2, h, forall_mem_cons, vtt, vsub, vand, vle, Bool.and_true, ltN (show j < 2 ^ 64 by omega)]
  simp only [Chk.ok, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, ← imp_iff_not_or, beq_iff_eq, pre, up, Bool.not_true, Bool.false_eq_true, false_or,
    Bool.and_eq_false_imp, Bool.and_eq_true, ← ln, Nat.add_sub_cancel, Nat.add_lt_add_iff_right, Nat.add_assoc, Nat.add_comm 1 l.length, plc, map_cons, getD_cons_zero]
  simp only [and_assoc]
  exact and_congr_right' (and_congr_right' (and_congr_right' (and_congr_right' (and_congr_left' (by tauto)))))
variable (o P Hs D r d alg Ver) in
def SpOk (x : SPub W U) (w : SWit W U Bool) : Prop :=
  (∃ l, RS o P Hs r d alg (.s x) (.s w) = some l ∧ ∀ y ∈ l, Ver y) ∧ callsS o P x w ⊆ D ∧ spC o P r d alg x w ⊆ D
variable (o D r) in
def Gam (al : W) (k b lo hi : U) : Prop := ∃ z, gamC o r z k b lo hi ⊆ D ∧ al = gam (val o) r z k b lo hi
variable (c : Cx o P D)
include c
theorem Cx.gam {al k b lo hi k' b' lo' hi'} (x : Gam o D r al k b lo hi) (y : Gam o D r al k' b' lo' hi') : k = k' ∧ b = b' ∧ lo = lo' ∧ hi = hi' := by
  obtain ⟨z, s, rfl⟩ := x; obtain ⟨z', s', e⟩ := y
  obtain ⟨e1, e2⟩ := c.two (s (.head _)) (s' (.head _)) e
  have := c.num.pk (c.two (s (.tail _ (.head _))) (s' (.tail _ (.head _))) e1).2
  exact ⟨this.1, this.2.1, c.num.n2 e2⟩
theorem SpOk.inv {x w} (h : SpOk o P Hs D r d alg Ver x w) : w.blinds.length = P.C ∧ SOk o P box x w ∧ w.auth.map Row.shape = (spreadBare P.C r d alg).shape ∧
    P.ok (spreadMet (val o) P r d alg x w) = true ∧ ∀ y ∈ w.auth.tail, Ver (y.key (val o), w.msg (val o) P x) := by
  obtain ⟨⟨l, e, v⟩, _⟩ := h
  obtain ⟨e, m⟩ := RS_s.1 e
  simp only [R, c.ok.on, Option.ite_none_right_eq_some, Bool.and_eq_true, beq_iff_eq, Option.some.injEq] at e
  obtain ⟨⟨⟨a, sh⟩, ok⟩, rfl⟩ := e
  have ok := S_ok c.ok.on ok
  exact ⟨a, ⟨ok.opn, ok.rng, rfl⟩, sh, m, fun y q => v _ (mem_map_of_mem q)⟩
omit c in
variable (o P D r Ver) in
/-- one cell of policy p: bounds b, bP, places ix -/
structure Cel (p : Quo W) (k : Nat) (x : SPub W U) (w : SWit W U Bool) (v : U × U × (Nat → Nat)) : Prop where
  key : ∀ i < r, ∃ y, p.ks[v.2.2 i]? = some y ∧ Ver (y.1, w.msg (val o) P x)
  step : ∀ i, i + 1 < r → (if r < p.t.toNat then k * r else 0) + 1 + i < p.t.toNat → (UInt64.ofNat (v.2.2 i)) < .ofNat (v.2.2 (i + 1))
  ends : r < p.t.toNat → (0 < k → k * r < p.t.toNat → v.2.1 < .ofNat (v.2.2 0)) ∧ (k * r + r < p.t.toNat → .ofNat (v.2.2 (r - 1)) ≤ v.1)
  own : r < p.t.toNat → Gam o D r w.al x.k v.1 w.lo w.hi ∧ p.t ≤ .ofNat (w.hi.toNat * r)
  prev : r < p.t.toNat → ∀ x' w', x'.A = x.Ap → SOk o P box x' w' → callsS o P x' w' ⊆ D → w'.au = w.au ∧ Gam o D r w'.al (pre x.k w.hi) v.2.1 w.lo w.hi
theorem SpOk.cel (rl : r < 2 ^ 32) {x w k} (h : SpOk o P Hs D r d alg Ver x w) (xk : x.k = .ofNat k) (kl : k < 2 ^ 16) {p : Quo W}
    (pc : polQ o d alg p ⊆ D) (e : p.au o d alg = w.au) : 0 < r ∧ ∃ v, Cel o P D r Ver p k x w v := by
  obtain ⟨_, _, sh, m, v⟩ := h.inv c
  have cs := h.2.2
  have m0 := m
  unfold spreadMet at m0; split at m0
  case h_2 => simp [Par.ok, c.ok.on, Chk.ok] at m0
  rename_i kr hv z zP rP bl hs t b bP f g y l a
  clear m0
  simp only [spC, a, append_subset, cons_subset] at cs
  simp only [polQ, cons_subset, append_subset] at pc
  rw [a] at sh v
  replace sh : (y :: l).map Row.shape = replicate r (2, 0, 0, d) := (cons.inj sh).2
  have ln : l.length + 1 = r := by simpa using congrArg length sh
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8⟩ := (met_iff c.ok.on rl a xk kl ln).1 m
  have q := (c.nc.args pc.1 cs.1.1.1.1 (e.trans m1)).2
  simp only [cons.injEq, and_true] at q
  obtain rfl := (c.num.pk q.1).1
  obtain ⟨-, rfl, rfl⟩ := q
  have pl : ∀ i < r, plc o (y :: l) i = .ofNat (AppendTrees.idx ((y :: l).getD i y).path) := fun i u => by
    rw [plc, getD_eq_getElem?_getD, getD_eq_getElem?_getD, getElem?_map, getElem?_eq_getElem (show i < (y :: l).length by rw [length_cons, ln]; exact u)]
    simp only [Option.map_some, Option.getD_some, Row.place, val, ofBits_idx]
  refine ⟨by omega, (b, bP, fun i => AppendTrees.idx ((y :: l).getD i y).path), fun i u => ?_, fun i u t => by rw [← pl i (by omega), ← pl _ u]; exact m7 i u t,
    fun s => by rw [if_pos s] at m5 m8; exact ⟨fun u t => pl 0 (by omega) ▸ m5 s u t, fun t => pl (r - 1) (by omega) ▸ m8 t⟩,
    fun s => ⟨⟨z, cs.1.1.2, m2 s⟩, m4 s⟩, fun s x' w' ea ok cw => ?_⟩
  · have mu : (y :: l).getD i y ∈ y :: l := by
      rw [getD_eq_getElem?_getD, getElem?_eq_getElem (show i < (y :: l).length by rw [length_cons, ln]; exact u)]; exact getElem_mem _
    simp only; generalize (y :: l).getD i y = u at mu
    have pl : u.path.length = d := by
      have := mem_map_of_mem (f := Row.shape) mu; rw [sh] at this
      simpa [Row.shape] using congrArg (·.2.2.2) (eq_of_mem_replicate this)
    have z := c.nc.climb (fun _ z => cs.2 (mem_flatMap.2 ⟨u, mu, .tail _ z⟩)) pc.2.1 pl
      (by rw [← climb_val, ← root_tr]; simpa [Row.under, Chk.ok, Alg.tt, val] using m6 u mu)
    rw [getD_eq_getElem?_getD] at z
    have g := cs.2 (mem_flatMap.2 ⟨u, mu, .head _⟩)
    cases w : p.ks[AppendTrees.idx u.path]? with
    | none => simp [Quo.lv, w] at z; exact (c.nc.ne g z).elim
    | some s =>
      simp [Quo.lv, w] at z
      refine ⟨s, rfl, ?_⟩
      have := v u mu
      rwa [Row.key, (c.nc.args g (pc.2.2 (mem_map_of_mem (mem_of_getElem? w))) z).2] at this
  · simp only [callsS, append_subset, cons_subset] at cw
    obtain ⟨e1, e2⟩ := c.rk cw.1.1 cs.1.1.1.2.2.1 (c.two cw.1.2.1 cs.1.1.1.2.2.2.1 (ok.opn.symm.trans (ea.trans (m3 s)))).1
    refine ⟨?_, zP, cs.1.2, e1⟩
    match w'.blinds, e2, cw.2 with
    | u :: _, e2, cw => exact (c.two (cw (.head _)) cs.1.1.1.2.1 (cons.inj e2).1).1
omit c in
theorem met_of {p : Quo W} {Q : W → Prop} (g : Nat → Nat) (a : ∀ n < max p.t.toNat 1, ∃ y, p.ks[g n]? = some y ∧ Q y.1)
    (s : ∀ n, n + 1 < p.t.toNat → (UInt64.ofNat (g n)) < .ofNat (g (n + 1))) : Met p Q := by
  have mono : ∀ n m, m < n → n < p.t.toNat → (UInt64.ofNat (g m)) < .ofNat (g n) := fun n => by
    induction n with
    | zero => nofun
    | succ n ih => intro m u t; exact (Nat.lt_succ_iff_lt_or_eq.1 u).elim (fun u => UInt64.lt_trans (ih m u (by omega)) (s n t)) fun u => u ▸ s n t
  refine ⟨(range (max p.t.toNat 1)).map g, pairwise_map.2 (pairwise_lt_range.imp_of_mem fun {m n} _ hn u e => ?_), by simp, by simp; omega,
    fun i m => by obtain ⟨n, hn, rfl⟩ := mem_map.1 m; exact a n (mem_range.1 hn)⟩
  have := mono n m u (by have := mem_range.1 hn; omega); rw [e] at this; exact UInt64.lt_irrefl _ this
/-- SOUND. If every cell of a head has S evidence, each cell's message has max(1, t) distinct places of its policy. -/
theorem spread_sound (rl : r < 2 ^ 32) {b : Hd W} (bl : b.As.length < 2 ^ 16) {sw : Nat → SWit W U Bool}
    (h : ∀ k < b.As.length, SpOk o P Hs D r d alg Ver (b.spub o P k) (sw k)) {k} (lt : k < b.As.length) :
    SgQ o d alg Ver D ((sw k).au, (sw k).msg (val o) P (b.spub o P k)) := fun p pc e => by
  classical
  have r0 := ((h k lt).cel c rl rfl (by omega) pc e).1
  have ex : ∀ j, ∃ v, j < b.As.length → p.au o d alg = (sw j).au → Cel o P D r Ver p j (b.spub o P j) (sw j) v := fun j =>
    if u : j < b.As.length ∧ p.au o d alg = (sw j).au then ((h j u.1).cel c rl rfl (by omega) pc u.2).2.imp fun _ t _ _ => t
    else ⟨(0, 0, id), fun a b => (u ⟨a, b⟩).elim⟩
  choose v hv using ex
  by_cases s : r < p.t.toNat; swap
  · exact met_of (v k).2.2 (fun n u => (hv k lt e).key n (by omega)) fun n u => (hv k lt e).step n (by omega) (by rw [if_neg s]; omega)
  let G (j : Nat) := p.au o d alg = (sw j).au ∧ (sw j).lo = (sw k).lo ∧ (sw j).hi = (sw k).hi
  have back : ∀ j i, j < b.As.length → i = (if j = 0 then b.As.length else j) - 1 → G j → G i ∧ pre (.ofNat j) (sw k).hi = .ofNat i ∧ (v j).2.1 = (v i).1 := fun j i l ei g => by
    have li : i < b.As.length := by split at ei <;> omega
    obtain ⟨a, q⟩ := (hv j l g.1).prev s (b.spub o P i) (sw i) (by rw [ei]; rfl) ((h i li).inv c).2.1 (h i li).2.1
    obtain ⟨a1, a2, a3, a4⟩ := c.gam q ((hv i li (g.1.trans a.symm)).own s).1
    exact ⟨⟨g.1.trans a.symm, a3 ▸ g.2.1, a4 ▸ g.2.2⟩, g.2.2 ▸ a1, a2⟩
  have down : ∀ n j, j + n < b.As.length → G (j + n) → G j := fun n => by
    induction n with
    | zero => exact fun _ _ => id
    | succ n ih => exact fun j l g => ih j (by omega) (back (j + (n + 1)) (j + n) l (by simp) g).1
  obtain ⟨gl, hi, -⟩ := back 0 (b.As.length - 1) (by omega) rfl (down k 0 (by omega) (by rw [Nat.zero_add]; exact ⟨e, rfl, rfl⟩))
  have all : ∀ j < b.As.length, G j := fun j l => down (b.As.length - 1 - j) j (by omega) (by rwa [show j + (b.As.length - 1 - j) = b.As.length - 1 by omega])
  have hn : (sw k).hi.toNat = b.As.length := by
    have := congrArg UInt64.toNat hi; have := (sw k).hi.toNat_lt
    simp only [pre, show ¬ (0 : U) < UInt64.ofNat 0 by decide, ite_false, UInt64.toNat_sub, UInt64.toNat_ofNat', UInt64.toNat_one] at *; omega
  have cap : p.t.toNat ≤ b.As.length * r := by
    have := ((hv k lt e).own s).2
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', hn] at this; exact Nat.le_trans this (Nat.mod_le ..)
  have dv : ∀ n < p.t.toNat, n / r < b.As.length := fun n u => (Nat.div_lt_iff_lt_mul r0).2 (by omega)
  refine met_of (fun n => (v (n / r)).2.2 (n % r)) (fun n u => ?_) fun n u => ?_
  · have l := dv n (by omega); have g := all _ l
    simpa only [SWit.msg, g.2.1, g.2.2, Hd.spub] using (hv _ l g.1).key _ (Nat.mod_lt n r0)
  · have l := dv n (by omega); have l' := dv _ u
    have := Nat.div_add_mod' n r; have := Nat.mod_lt n r0
    by_cases z : n % r + 1 < r
    · obtain ⟨e1, e2⟩ := (Nat.div_mod_unique (a := n + 1) (d := n / r) (c := n % r + 1) r0).2 ⟨by rw [Nat.mul_comm]; omega, z⟩
      simp only [e1, e2]; exact (hv _ l (all _ l).1).step _ z (by rw [if_pos s]; omega)
    · obtain ⟨e1, e2⟩ := (Nat.div_mod_unique (a := n + 1) (d := n / r + 1) (c := 0) r0).2 ⟨by rw [Nat.mul_succ, Nat.mul_comm]; omega, r0⟩
      rw [e1] at l'
      have a := ((hv _ l (all _ l).1).ends s).2 (by omega)
      have q := ((hv _ l' (all _ l').1).ends s).1 (Nat.succ_pos _) (by rw [Nat.succ_mul]; omega)
      rw [(back _ (n / r) l' (by simp) (all _ l')).2.2] at q
      simp only [e1, e2, show n % r = r - 1 by omega]; exact UInt64.lt_of_le_of_lt a q
variable {N : Slot o P Hs}
theorem BOk.spread (rl : r < 2 ^ 32) {Au Sg z} (h : BOk Au N Sg D z) (s : ∀ k < z.c, SpOk o P Hs D r d alg Ver (z.b.spub o P k) (z.sw k)) :
    BOk Au N (SgQ o d alg Ver D) D z :=
  { h with s := fun k l => ⟨(h.s k l).1, (h.s k l).2.1, spread_sound c rl (by have := h.short; simp [Hd.short] at this; omega) s l⟩ }
omit c in
variable (r d alg) in
def witSp (N : SC o P Hs) (y : Fact W × Wit W) : List (Call W) := witC N y ++ match y with | (.s x, .s w) => spC o P r d alg x w | _ => []
/-- REFINEMENT. The evidence of a whole bundle gives the box's facts under SgQ, cell by cell. -/
theorem refine_S (rl : r < 2 ^ 32) {b : Body W} {a} (sh : b.short = true)
    (h : ∀ f ∈ b.facts o P a, ∃ w l, RS o P Hs r d alg f w = some l ∧ (∀ y ∈ l, Ver y) ∧ witSp r d alg N.sc (f, w) ⊆ D) :
    ∀ f ∈ b.facts o P a, ∃ w, True1 o P Hs box (SgQ o d alg Ver D) (f, w) ∧ witC N.sc (f, w) ⊆ D := fun f mf => by
  have ex : ∀ k, ∃ w, k < b.As.length → SpOk o P Hs D r d alg Ver (b.spub o P k) w := fun k => by
    by_cases l : k < b.As.length
    · obtain ⟨w, s, e, v, cs⟩ := h _ (mem_facts c.ok l).2
      cases w with
      | s w => exact ⟨w, fun _ => ⟨⟨s, e, v⟩, append_subset.1 cs⟩⟩
      | v => cases e
      | d => cases e
    · exact ⟨⟨a, a, a, [], 0, 0, []⟩, fun g => (l g).elim⟩
  choose sw hs using ex
  obtain ⟨w, s, e, -, cs⟩ := h f mf
  obtain ⟨k, mk, m⟩ := mem_flatMap.1 mf
  simp only [c.ok.on, Bool.false_eq_true, ite_false, cons_append, nil_append, mem_cons, not_mem_nil, or_false] at m
  rcases m with rfl | rfl
  · exact ⟨w, ⟨Option.isSome_of_eq_some e, nofun⟩, (append_subset.1 cs).1⟩
  · have g := hs k (mem_range.1 mk); have i := g.inv c
    exact ⟨.s { sw k with auth := [] }, ⟨R_box i.1 rfl ⟨i.2.1.opn, i.2.1.rng, rfl⟩, by
      rintro _ _ ⟨⟩ ⟨⟩; exact spread_sound c rl (by simp [Hd.short] at sh; omega) hs (mem_range.1 mk)⟩, g.2.1⟩
/-- ACCOUNTS, for any t <= 2^d, on the plain press. -/
theorem account_S (rl : r < 2 ^ 32) {F : Fam o P Hs} {Sg z a} {K : PK W} {Lg : List (Pr W × List (W × W))} {iss : W → List (Card W)} {bad : W → Prop} {p : Quo W}
    (lg : ∀ x ∈ Lg, x.1.Ok F D d x.2) (is : ∀ sd, ∀ x ∈ iss sd, cardC o d sd x ⊆ D ∧ Small x) (h : F.B Sg D z)
    (s : ∀ k < z.c, SpOk o (F.at' z.t) (upH Hs (F.h z.t)) D r d 1 (fun y => bad y.1 ∨ ∃ x ∈ Lg, y ∈ x.2) (z.b.spub o (F.at' z.t) k) (z.sw k))
    (m : a ∈ F.sps z) (kc : keyC o K ⊆ D) (pk : (a.note o P).pk = K.pk o P) (pc : polQ o d 1 p ⊆ D) (au : p.au o d = K.au) :
    Met p fun k => bad k ∨ ∃ x ∈ Lg, x.1.c.key = k ∧ x.1.c.avk o d x.1.sd = p.au o d ∧ x.1.q.hd = z.b.toHd ∧ a.note o P ∈ x.1.q.acts true ∧
      Shown o (F.at' z.t) z x.1.q ∧ (asRead o x.1.sd x.1.c ∈ (iss x.1.sd).map (asRead o x.1.sd) ∨ x.1.en = x.1.c.tag o d x.1.sd ∧ x.1.en ∉ (iss x.1.sd).map (·.tag o d x.1.sd)) :=
  account c lg is (BOk.spread (Fam.cx c z.t) rl h s) m kc pk pc au
omit c
/-- FULL, one cell. s: places, rising below t. Narrow: nothing else is asked. Wide: the openings, t <= r hi, and bounds between the signers' places. -/
theorem spread_full (on : ∀ c, P.off c = false) (rl : r < 2 ^ 32) (r0 : 0 < r) (dl : d ≤ 64) (p : Quo W) (n : p.ks.length ≤ 2 ^ d) {s : Nat → Nat}
    (a : ∀ i, s i < p.ks.length) (up : ∀ i, i + 1 < p.t.toNat → s i < s (i + 1)) {x : SPub W U} {w : SWit W U Bool} {k z zP rP bl hs b bP}
    (xk : x.k = .ofNat k) (kl : k < 2 ^ 16) (hl : hs.length + 1 = P.C) (au : w.au = p.au o d alg)
    (e : w.auth = p.spreadRows o r d s (if r < p.t.toNat then k else 0) (z :: zP :: rP :: bl :: hs) b bP)
    (wide : r < p.t.toNat → w.al = gam (val o) r z x.k b w.lo w.hi ∧
      x.Ap = cellOf (val o) (rkOf (val o) P (gam (val o) r zP (pre x.k w.hi) bP w.lo w.hi) (owOf (val o) w.au bl :: hs)) rP ∧ p.t ≤ .ofNat (w.hi.toNat * r) ∧
      (0 < k → k * r < p.t.toNat → bP.toNat < s (k * r)) ∧ (k * r + r < p.t.toNat → s (k * r + (r - 1)) ≤ b.toNat)) :
    w.auth.map Row.shape = (spreadBare P.C r d alg).shape ∧ P.ok (spreadMet (val o) P r d alg x w) = true ∧
      ∀ m, ∀ y ∈ ports (val o) m w.auth, ∃ i, y = ((p.ks.getD (s i) (zero o, zero o)).1, m) := by
  have c := fun k => path_tr (o := o) DomainTagNumber.kn d (p.lv o) (s k) (by simpa [Quo.lv] using a k) (by have := a k; omega)
  have pw := Nat.pow_le_pow_right (by decide : 0 < 2) dl
  have pv : ∀ k, ((p.row o d (s k)).place (val o)).toNat = s k := fun k => by
    have := a k; simp only [Row.place, Quo.row, val, ofBits]; rw [path_idx _ _ _ _ _ (by omega), UInt64.toNat_ofNat']; omega
  obtain ⟨j, ej⟩ : ∃ j, j = (if r < p.t.toNat then k else 0) * r := ⟨_, rfl⟩
  have ej' : (if r < p.t.toNat then k * r else 0) = j := by rw [ej]; split <;> simp
  rw [Quo.spreadRows, ← ej] at e
  have pl : ∀ i < r, (plc o ((range' j r).map fun n => p.row o d (s n)) i).toNat = s (j + i) := fun i u => by
    rw [← pv]; simp [plc, getD_eq_getElem?_getD, u]
  refine ⟨?_, ?_, fun m y q => ?_⟩
  · rw [e]; simp only [spreadBare, map_cons, map_map]
    refine congrArg₂ _ (by simp [Row.shape]; omega) (eq_replicate_iff.2 ⟨by simp, ?_⟩)
    simp only [forall_mem_map]; intro k _; simp [Row.shape, Quo.row, (c k).2]
  · obtain ⟨y, l, el⟩ : ∃ y l, ((range' j r).map fun n => p.row o d (s n)) = y :: l := exists_cons_of_ne_nil (by simp; omega)
    have ln : l.length + 1 = r := by simpa using (congrArg length el).symm
    refine (met_iff on rl (el ▸ e) xk kl ln).2 ?_
    simp only [ej', ← el, UInt64.lt_iff_toNat_lt]
    refine ⟨au, fun g => (wide g).1, fun g => (wide g).2.1, fun g => (wide g).2.2.1, fun g u v => ?_, ?_, fun i u v => ?_, fun v => ?_⟩
    · rw [if_pos g] at ej'; rw [pl 0 r0, ← ej']; exact (wide g).2.2.2.1 u (ej' ▸ v)
    · simp only [forall_mem_map]; intro k _
      have := (c k).1; simpa [Row.under, Quo.row, Chk.ok, Alg.tt, getD_eq_getElem?_getD, a k, Quo.lv, val] using this
    · rw [pl i (by omega), pl _ u]; exact up _ (by omega)
    · have g : r < p.t.toNat := by omega
      rw [if_pos g] at ej'; rw [UInt64.le_iff_toNat_le, pl _ (by omega), ← ej']; exact (wide g).2.2.2.2 (ej' ▸ v)
  · rw [e] at q; simp only [ports, tail_cons, map_map, mem_map] at q
    obtain ⟨i, _, rfl⟩ := q; exact ⟨i, rfl⟩
end LedgerRules.Safe
namespace LedgerRules.ChainCircuits
variable {W N B W' N' B' : Type} {f : Fn W N B W' N' B'} {A : Alg W N B} {A' : Alg W' N' B'} (h : Hom f A A')
include h
theorem times_hom (x) : ∀ n, f.n (times A x n) = times A' (f.n x) n
  | 0 => h.cN _ | 1 => rfl | n + 2 => by rw [times, times, h.add, times_hom x (n + 1)]
theorem riseS_hom (t kr b l) : ∀ j p, mapC f (riseS A t kr b j p l) = riseS A' (f.n t) (f.w kr) (f.n b) (f.n j) (f.n p) (l.map (rowMap f)) := by
  induction l with
  | nil => intros; hom h [riseS]
  | cons r l ih => intros; simp only [mapC] at ih; simp only [mapC, riseS, List.map_cons, ih, q_under h, q_place h]; hom h []
theorem spread_hom (P r d alg x w) : spreadMet A' P r d alg (x.map f) (w.map f) = mapC f (spreadMet A P r d alg x w) := by
  obtain ⟨au, al, rest, blinds, lo, hi, auth⟩ := w
  show spreadMet A' P r d alg _ ⟨_, _, _, _, _, _, auth.map (rowMap f)⟩ = _
  rcases auth with _ | ⟨⟨_ | ⟨kr, _ | ⟨hv, _ | ⟨z, _ | ⟨zP, _ | ⟨rP, _ | ⟨bl, hs⟩⟩⟩⟩⟩⟩, _ | ⟨t, _ | ⟨b, _ | ⟨bP, _ | _⟩⟩⟩, e, g⟩, _ | ⟨y, l⟩⟩ <;>
    first
    | (simp only [spreadMet, List.map_cons, List.map_nil, rowMap]; hom h []; done)
    | skip
  have u := q_under h y kr; have v := q_place h y
  rw [List.map_cons, List.map_cons]; generalize rowMap f y = y' at u v
  simp only [spreadMet, rowMap, List.map_cons, List.map_nil, mapC_app, riseS_hom h, u, v]
  hom h [auOf, gam, cellOf_hom h, rkOf_hom h, owOf_hom h, times_hom h, SPub.map]
omit h in
theorem spreadBare_nat (C r d alg) : (spreadBare C r d alg).Nat := ⟨fun _ _ _ _ => rfl, fun h _ m l => (ports_hom h m l).symm⟩
theorem SS_hom (P r d alg x w) : SS A' P r d alg (x.map f) (w.map f) = mapC f (SS A P r d alg x w) := by
  rw [SS, SS, mapC_app, spread_hom h]; exact congrArg (· ++ _) (S_hom h P (spreadBare_nat P.C r d alg) x w)
end LedgerRules.ChainCircuits
#print axioms LedgerRules.Safe.spread_sound
#print axioms LedgerRules.Safe.refine_S
#print axioms LedgerRules.Safe.account_S
#print axioms LedgerRules.Safe.spread_full
#print axioms LedgerRules.ChainCircuits.SS_hom
