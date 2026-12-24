import SignedFloor.FloorRows
import LedgerRules.SafeNode
import LedgerRules.SafeAuth
/-! V' = V and flr, so every safety theorem of V holds of V' (BOk and Fam.Ok are premises below). -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List Fam
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {D : List (Call W)} {t : Nat}
def lft (o : Ops W) (p : List (Bool × W)) : List (Bool × W) := p.map fun s => (s.1, if s.1 then s.2 else zero o)
local notation "UP" => AppendTrees.up (nd o t) (zero o)
local notation "RT" => AppendTrees.root (nd o t) (zero o)
local notation "CL" => AppendTrees.climb (nd o t)
theorem getD_out {l : List W} {i} (h : l.length ≤ i) : l.getD i (zero o) = zero o := by rw [getD_eq_getElem?_getD, getElem?_eq_none h]; rfl
theorem lft_path (d) : ∀ (xs ys : List W) i, i < xs.length → ys.length = i + 1 → (∀ j < i, ys.getD j (zero o) = xs.getD j (zero o)) →
    lft o (AppendTrees.path (nd o t) (zero o) d xs i) = AppendTrees.path (nd o t) (zero o) d ys i := by
  induction d with
  | zero => exact fun _ _ _ _ _ _ => rfl
  | succ d ih =>
    intro xs ys i a b e
    refine cons_eq_cons.2 ⟨Prod.ext rfl ?_, ih (UP xs) (UP ys) (i / 2) (by simp; omega) (by simp; omega) fun j l => ?_⟩
    · simp only [AppendTrees.sib, beq_iff_eq]; split; exact (e _ (by omega)).symm; exact (getD_out (by omega)).symm
    · rw [AppendTrees.up_getD _ _ _ _ (by omega), AppendTrees.up_getD _ _ _ _ (by omega), e _ (by omega), e _ (by omega)]
/-- a floor on the grid is proved on every longer list -/
theorem flr_path (g d k) (k0 : 0 < k) (kd : k ≤ 2 ^ d) : ∀ xs : List W, k * 2 ^ g ≤ xs.length → ∃ x p, p.length = d ∧ CL x p = RT (d + g) xs ∧ CL x (lft o p) = RT (d + g) (xs.take (k * 2 ^ g)) := by
  induction g with
  | succ g ih => intro xs h; rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 2] at h ⊢; rw [← Nat.add_assoc, AppendTrees.root_up, AppendTrees.root_up, AppendTrees.up_take]; exact ih _ (by simp; omega)
  | zero =>
    intro xs h; simp only [Nat.pow_zero, Nat.mul_one, Nat.add_zero] at h ⊢
    have e : ∀ j < k, (xs.take k).getD j (zero o) = xs.getD j (zero o) := fun j l => by simp [l]
    refine ⟨_, _, AppendTrees.path_length .., AppendTrees.climb_path _ _ d xs (k - 1) (by omega) (by omega), ?_⟩
    rw [lft_path d xs (xs.take k) _ (by omega) (by simp; omega) fun j l => e j (by omega), ← e _ (by omega)]
    exact AppendTrees.climb_path _ _ d _ _ (by simp; omega) (by omega)
variable (nc : NC o.H (zero o) D)
include nc
theorem NC.opn {xs a b j} (x : ndC t (AppendTrees.pairs (zero o) xs) ⊆ D) (k : (t, [a, b]) ∈ D) (e : o.H t [a, b] = (UP xs).getD j (zero o)) :
    2 * j < xs.length ∧ a = xs.getD (2 * j) (zero o) ∧ b = xs.getD (2 * j + 1) (zero o) := by
  have l : 2 * j < xs.length := Nat.lt_of_not_le fun l => nc.ne k (e.trans (getD_out (by simp; omega)))
  rw [AppendTrees.up_getD _ _ _ _ l] at e
  simpa only [l, cons.injEq, and_true, true_and] using (nc.args k (x (mem_map_of_mem (AppendTrees.pairs_mem _ xs _ l))) e).2
theorem NC.down {xs ys i} (x : ndC t (AppendTrees.pairs (zero o) xs) ⊆ D) (y : ndC t (AppendTrees.pairs (zero o) ys) ⊆ D) (e : (UP xs).getD (i / 2) (zero o) = (UP ys).getD (i / 2) (zero o)) :
    xs.getD i (zero o) = ys.getD i (zero o) ∧ (i < ys.length → 2 * (i / 2) < xs.length) := by
  have f : ∀ {xs ys}, ndC t (AppendTrees.pairs (zero o) xs) ⊆ D → ndC t (AppendTrees.pairs (zero o) ys) ⊆ D → (UP xs).getD (i / 2) (zero o) = (UP ys).getD (i / 2) (zero o) → 2 * (i / 2) < xs.length →
      2 * (i / 2) < ys.length ∧ xs.getD i (zero o) = ys.getD i (zero o) := fun {xs _} x y e l => by
    rw [AppendTrees.up_getD _ _ _ _ l] at e
    obtain ⟨a, b, c⟩ := nc.opn y (x (mem_map_of_mem (AppendTrees.pairs_mem _ xs _ l))) e
    refine ⟨a, ?_⟩; rcases Nat.mod_two_eq_zero_or_one i with q | q
    · rwa [show 2 * (i / 2) = i by omega] at b
    · rwa [show 2 * (i / 2) + 1 = i by omega] at c
  refine ⟨?_, fun l => (f y x e.symm (by omega)).1⟩
  by_cases a : 2 * (i / 2) < xs.length; exact (f x y e a).2
  by_cases b : 2 * (i / 2) < ys.length; exact (f y x e.symm b).2.symm
  rw [getD_out (by omega), getD_out (by omega)]
theorem NC.two (p : List (Bool × W)) : ∀ {x y xs ys}, climbC o t x p ⊆ D → climbC o t y (lft o p) ⊆ D → treeC o (zero o) t p.length xs ⊆ D → treeC o (zero o) t p.length ys ⊆ D →
    CL x p = RT p.length xs → CL y (lft o p) = RT p.length ys → x = xs.getD (AppendTrees.idx p) (zero o) ∧ y = ys.getD (AppendTrees.idx p) (zero o) ∧
      ∀ i < 2 ^ p.length, (i < AppendTrees.idx p → xs.getD i (zero o) = ys.getD i (zero o)) ∧ (AppendTrees.idx p < i → ys.getD i (zero o) = zero o) ∧
        (i < ys.length → i / 2 ≤ AppendTrees.idx p / 2 ∧ (0 < p.length → 2 * (AppendTrees.idx p / 2) < xs.length)) := by
  induction p with
  | nil => intro _ _ _ _ _ _ _ _ a b; exact ⟨a.trans (AppendTrees.root_zero ..), b.trans (AppendTrees.root_zero ..), fun i l => by simp at l; simp [l, AppendTrees.idx]⟩
  | cons s p ih =>
    intro x y xs ys c1 c2 t1 t2 a b; obtain ⟨f, s⟩ := s
    simp only [climbC, treeC, ndC, lft, length_cons, AppendTrees.tcalls, AppendTrees.calls, map_cons, map_append, cons_subset, append_subset, AppendTrees.root_up] at c1 c2 t1 t2 a b
    obtain ⟨u, v, w⟩ := ih c1.2 c2.2 t1.2 t2.2 a b
    have g : ∀ i < 2 ^ (p.length + 1), (i / 2 < AppendTrees.idx p → xs.getD i (zero o) = ys.getD i (zero o)) ∧ (AppendTrees.idx p < i / 2 → ys.getD i (zero o) = zero o) := fun i l =>
      ⟨fun q => (nc.down t1.1 t2.1 ((w _ (by omega)).1 q)).1, fun q => (nc.down (ys := []) t2.1 (nil_subset _) ((w _ (by omega)).2.1 q)).1⟩
    have m : ∀ i < 2 ^ (p.length + 1), i < ys.length → i / 2 ≤ AppendTrees.idx p := fun i l m => Nat.le_of_not_lt fun q => by
      cases (nc.down (xs := []) (nil_subset _) t2.1 ((w _ (by omega)).2.1 q).symm).2 m
    cases f <;> obtain ⟨u0, u1, u2⟩ := nc.opn t1.1 c1.1 u <;> obtain ⟨_, v1, v2⟩ := nc.opn t2.1 c2.1 v <;>
      simp only [AppendTrees.idx, Bool.toNat_false, Bool.toNat_true, Nat.zero_add, Nat.add_comm 1, length_cons]
    · exact ⟨u1, v1, fun i l => ⟨fun q => (g i l).1 (by omega), fun q => if e : i = 2 * AppendTrees.idx p + 1 then e ▸ v2.symm else (g i l).2 (by omega), fun q => by have := m i l q; omega⟩⟩
    · exact ⟨u2, v2, fun i l => ⟨fun q => if e : i = 2 * AppendTrees.idx p then e ▸ u1.symm.trans v1 else (g i l).1 (by omega), fun q => (g i l).2 (by omega), fun q => by have := m i l q; omega⟩⟩
theorem NC.grid {p : List (Bool × W)} {x} (c1 : climbC o t x p ⊆ D) (c2 : climbC o t x (lft o p) ⊆ D) (g) : ∀ {xs ys}, treeC o (zero o) t (p.length + g) xs ⊆ D →
    treeC o (zero o) t (p.length + g) ys ⊆ D → CL x p = RT (p.length + g) xs → CL x (lft o p) = RT (p.length + g) ys → ∀ i < 2 ^ (p.length + g), i < ys.length →
      (0 < g ∨ ys.getD i (zero o) ≠ zero o ∨ (i + 1 < ys.length ∨ i % 2 = 0) ∧ ys.length ≤ 2 ^ p.length → xs.getD i (zero o) = ys.getD i (zero o)) ∧ (0 < p.length + g → 2 * (i / 2) < xs.length) := by
  induction g with
  | zero =>
    intro xs ys t1 t2 a b i l m; obtain ⟨u, v, w⟩ := nc.two p c1 c2 t1 t2 a b
    refine ⟨fun n => ?_, fun n => by have := (w i l).2.2 m; have := this.2 n; omega⟩
    rcases Nat.lt_trichotomy i (AppendTrees.idx p) with q | rfl | q
    · exact (w i l).1 q
    · exact u.symm.trans v
    · obtain ⟨a, b⟩ := (n.resolve_left nofun).resolve_left (· ((w i l).2.1 q)); have := ((w (ys.length - 1) (by omega)).2.2 (by omega)).1; omega
  | succ g ih =>
    intro xs ys t1 t2 a b i l m
    simp only [← Nat.add_assoc, treeC, ndC, AppendTrees.tcalls, map_append, append_subset, AppendTrees.root_up] at t1 t2 a b l
    have := nc.down t1.1 t2.1 ((ih t1.2 t2.2 a b (i / 2) (by omega) (by simp; omega)).1 (.inr (.inl (by
      rw [AppendTrees.up_getD _ _ _ _ (by omega)]; exact nc.ne (t2.1 (mem_map_of_mem (AppendTrees.pairs_mem _ ys _ (by omega))))))))
    exact ⟨fun _ => this.1, fun _ => this.2 m⟩
theorem NC.same (d) : ∀ {xs ys}, treeC o (zero o) t d xs ⊆ D → treeC o (zero o) t d ys ⊆ D → RT d xs = RT d ys → ∀ i < 2 ^ d, xs.getD i (zero o) = ys.getD i (zero o) := by
  induction d with
  | zero => intro _ _ _ _ e i l; cases (by omega : i = 0); simpa using e
  | succ d ih =>
    intro xs ys a b e i l; simp only [treeC, ndC, AppendTrees.tcalls, map_append, append_subset, AppendTrees.root_up] at a b e
    exact (nc.down a.1 b.1 (ih a.2 b.2 e _ (by omega))).1
omit nc
variable {Hs : Hist} {Au : Auth} {N : Slot o P Hs} {Sg : W × W → Prop} {z : WB W}
/-- each rho of a body (any run, any ground) is opened in a cell that clears -/
theorem BOk.clears (c : Cx o P D) (h : BOk Au N Sg D z) {k} (hk : k < z.c) : ∃ j < z.c, (z.vw j).clr (val o) (z.x o P j) = true ∧ (DomainTagNumber.r, [(z.vw j).tr, (z.vw j).gr]) ∈ D ∧
    (z.vw k).rho = o.H DomainTagNumber.r [(z.vw j).tr, (z.vw j).gr] := by
  obtain ⟨n, en⟩ : ∃ n, z.c = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (h.cells c).1).symm⟩
  have pv : ∀ j < n, (z.vw (j + 1)).prev = z.lk o P j := fun j hj => by simpa using h.prev c (show j + 1 < z.c by omega)
  refine roots_good (fun r => ∃ j < z.c, (z.vw j).clr (val o) (z.x o P j) = true ∧ (DomainTagNumber.r, [(z.vw j).tr, (z.vw j).gr]) ∈ D ∧ r = o.H DomainTagNumber.r [(z.vw j).tr, (z.vw j).gr]) (fun j => (z.vw j).rho)
    (fun j => (z.lk o P j).owed) n (fun j hj e => ?_) (fun j hj e => ?_) ?_ k (by omega)
  · have lt : j < z.c := by omega
    obtain ⟨v, _, cs, _⟩ := h.v j lt
    cases cl : (z.vw j).clr (val o) (z.x o P j) with
    | true => exact .inl ⟨j, lt, cl, cs (by simp [callsV]), v.rho cl⟩
    | false =>
      simp only [WB.lk, VWit.link, cl, vand, vor, vnot, Bool.not_false, Bool.and_true, Bool.or_eq_false_iff] at e
      cases j with
      | zero => have := v.new1 rfl; simp [e.1] at this
      | succ i => exact .inr ⟨i, rfl, pv i (by omega) ▸ e.2, by rw [v.keep e.1, pv i (by omega)]; rfl⟩
  · have v := (h.v (j + 1) (by omega)).1
    cases nw : (z.vw (j + 1)).nw with
    | true => have := v.newOk nw; rw [pv j hj] at this; simp [this] at e
    | false => rw [v.keep nw, pv j hj]; rfl
  · have v := (h.v 0 (by omega)).1
    have := v.newOk (v.new1 rfl)
    rw [h.prev c (by omega)] at this; simpa [en] using this
variable (o) in
def flrC (r : FRow W Bool) : List (Call W) := (DomainTagNumber.fl, [r.t, r.X (val o)]) :: (climbC o DomainTagNumber.nd r.x r.p ++ climbC o DomainTagNumber.nd r.x (lft o r.p))
variable (o P D) in
/-- every cell of z has its two rows, paths of dH - g steps -/
def Flr (g : Nat) (z : WB W) : Prop := ∀ k < z.c, ∃ r, r.p.length + g = P.dH ∧ P.ok (flr (val o) (z.x o P k) (z.vw k) r) = true ∧ flrC o r ⊆ D
abbrev rt2 (o : Ops W) (P : Par) (ls : List (List W)) : W := AppendTrees.root2 (nd o DomainTagNumber.nd) (zero o) P.dH P.dI ls
/-- FLOOR. z: ANY witnessed form at an anchor of a chain with leaves lv (an is part of Anch, which covers lifts), one of whose cells has the rho of floor X = root of
    the h blocks ls (ANY list). Then for an anchor length n <= z.t: n >= h - 1 and blocks below h - 1 have the leaves of ls, place by place, absence included.
    If h is odd or the last block of ls has a root other than 0 (the host's choice, no row): n >= h, and block h - 1 too. -/
theorem floor_bind (c : Cx o P D) (h : BOk Au N Sg D z) {lv : List (List W)} {g} (an : ∀ k < z.c, ∃ n ≤ z.t, (z.vw k).rt = rt2 o P (lv.take n)) (tr : ∀ n, tree2C o (zero o) DomainTagNumber.nd P.dH P.dI (lv.take n) ⊆ D) (f : Flr o P D g z)
    {ls} (tl : tree2C o (zero o) DomainTagNumber.nd P.dH P.dI ls ⊆ D) (ne : ls ≠ []) (hi : ls.length ≤ 2 ^ P.dH) {k s y} (hk : k < z.c) (c1 : (DomainTagNumber.fl, [s, rt2 o P ls]) ∈ D)
    (c2 : (DomainTagNumber.r, [o.H DomainTagNumber.fl [s, rt2 o P ls], y]) ∈ D) (e : (z.vw k).rho = o.H DomainTagNumber.r [o.H DomainTagNumber.fl [s, rt2 o P ls], y]) : ∃ n ≤ z.t, n ≤ lv.length ∧
      ∀ i < ls.length, i + 1 < ls.length ∨ i % 2 = 0 ∨ AppendTrees.root (nd o DomainTagNumber.nd) (zero o) P.dI (ls.getD i []) ≠ zero o → i < n ∧ ∀ j < 2 ^ P.dI, (lv.getD i []).getD j (zero o) = (ls.getD i []).getD j (zero o) := by
  obtain ⟨j, lj, cl, k1, k2⟩ := h.clears c hk; obtain ⟨r, l, ok, k3⟩ := f j lj; obtain ⟨n, ln, rt⟩ := an j lj
  simp only [Par.ok, flr, c.ok.on, cl, all_cons, all_nil, Chk.ok, vand, Bool.false_or, Bool.not_true, Bool.true_and, Bool.and_true, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, climb_val] at ok
  simp only [flrC, cons_subset, append_subset] at k3
  have X := (c.two k3.1 c1 (ok.1.symm.trans (c.two k1 c2 (k2.symm.trans e)).1)).2
  have t1 := append_subset.1 (tr n); have t2 := append_subset.1 tl; have pos := length_pos_iff.2 ne; have := c.ok.d; have := c.ok.lg
  simp only [FRow.X, vsel, climb_val, rt2, AppendTrees.root2] at X rt; rw [← l] at X rt t1 t2 hi
  have on : r.on = true := (Bool.eq_false_or_eq_true _).resolve_right fun q => by
    have := (c.nc.grid (p := []) (xs := []) (nil_subset _) (nil_subset _) (r.p.length + g) (by simp [treeC, ndC, tcalls_nil]) (by simpa using t2.2) (AppendTrees.root_nil ..).symm
      (by rw [q] at X; rw [length_nil, Nat.zero_add]; exact X) 0 (Nat.two_pow_pos _) (by simpa)).2 (by simp; omega)
    cases this
  have G := c.nc.grid k3.2.1 k3.2.2 g t1.2 t2.2 ((ok.2.resolve_left (by simp [on])).symm.trans rt) (by rw [on] at X; exact X)
  have q : ∀ (L : List (List W)) i, L.flatMap (treeC o (zero o) DomainTagNumber.nd P.dI) ⊆ D → (L.map (AppendTrees.root (nd o DomainTagNumber.nd) (zero o) P.dI)).getD i (zero o) = AppendTrees.root (nd o DomainTagNumber.nd) (zero o) P.dI (L.getD i []) ∧
      treeC o (zero o) DomainTagNumber.nd P.dI (L.getD i []) ⊆ D := fun L i a => by
    simp only [getD_eq_getElem?_getD, getElem?_map]
    cases b : L[i]? with
    | none => simp [treeC, ndC, tcalls_nil]
    | some v => exact ⟨rfl, fun _ m => a (mem_flatMap.2 ⟨v, mem_of_getElem? b, m⟩)⟩
  refine ⟨min n lv.length, by omega, by omega, fun i li w => ?_⟩
  have a := (G i (by omega) (by simpa)).1 (if e : g = 0 then .inr (by rw [(q _ i t2.1).1]; simp only [length_map, e, Nat.add_zero] at hi ⊢; grind) else .inl (by omega))
  have b := (G (ls.length - 1) (by omega) (by simp; omega)).2 (by omega); simp only [length_map, length_take] at b
  have lt : i < min n lv.length := Nat.lt_of_not_le fun z => by
    rw [getD_out (by simpa), (q _ i t2.1).1] at a; exact (w.resolve_left (by omega)).resolve_left (by omega) a.symm
  rw [(q _ i t1.1).1, (q _ i t2.1).1] at a
  exact ⟨lt, by simpa only [getD_eq_getElem?_getD, getElem?_take, show i < n by omega, ite_true] using c.nc.same _ (q _ i t1.1).2 (q _ i t2.1).2 a⟩
/-- the txid binds every rho: hd is a planned header, l the opening of its cell k; no form need exist yet -/
theorem rho_plan (c : Cx o P D) (h : BOk Au N Sg D z) {hd : Hd W} (m : mC o hd ⊆ D ∧ hd.short = true) (e : hd.m o P = z.b.m o P) {k : Nat} {l : Lk W}
    (a : hd.As[k]? = some (l.cell (val o) P)) (b : linkC o P l ⊆ D) : k < z.c ∧ (z.vw k).rho = l.rho := by
  cases c.hd m.1 (mC_sub h.hd) m.2 h.short e
  have lt : k < z.c := (List.getElem?_eq_some_iff.1 a).1; obtain ⟨u, v⟩ := c.bodyO h lt
  exact ⟨lt, congrArg ChainCircuits.Link.rho (c.link u.1 b (by rw [← v, WB.A, getD_eq_getElem?_getD, a]; rfl))⟩
/-- EVERY FORM. A plan floored on view ls, h odd or last block full. Any body with its txid, by any prover, mined on any valid chain under any
    schedule, lies at height >= h above the leaves of ls. So a chain that differs below h never mines it. -/
theorem Fam.Ok.floor_form {F : Fam o P Hs} {lv vs Z M g} (c : Cx o P D) (H : F.Ok Sg D lv vs Z M) (mz : z ∈ Z) (f : Flr o (F.at' z.t) D g z)
    {hd : Hd W} (m : mC o hd ⊆ D ∧ hd.short = true) (id : hd.m o P = z.b.m o P) {k : Nat} {l : Lk W} (la : hd.As[k]? = some (l.cell (val o) P)) (lc : linkC o P l ⊆ D)
    {ls} (tl : tree2C o (zero o) DomainTagNumber.nd P.dH P.dI ls ⊆ D) (ne : ls ≠ []) (hi : ls.length ≤ 2 ^ P.dH)
    (od : ls.length % 2 = 1 ∨ AppendTrees.root (nd o DomainTagNumber.nd) (zero o) P.dI (ls.getD (ls.length - 1) []) ≠ zero o) {s y} (c1 : (DomainTagNumber.fl, [s, rt2 o P ls]) ∈ D)
    (c2 : (DomainTagNumber.r, [o.H DomainTagNumber.fl [s, rt2 o P ls], y]) ∈ D) (e : l.rho = o.H DomainTagNumber.r [o.H DomainTagNumber.fl [s, rt2 o P ls], y]) :
    ls.length ≤ z.t ∧ ∀ i < ls.length, ∀ j < 2 ^ P.dI, (lv.getD i []).getD j (zero o) = (ls.getD i []).getD j (zero o) := by
  obtain ⟨h, an⟩ := H.body z mz; obtain ⟨a, b⟩ := rho_plan (cx c _) h m id la lc; have := length_pos_iff.2 ne
  obtain ⟨n, l, _, q⟩ := floor_bind (cx c _) h (fun k l => let ⟨n, u, _, _, v, _⟩ := an k l; ⟨n, u, v⟩) H.tree f tl ne hi a c1 c2 (b.trans e)
  have q := fun i (li : i < ls.length) => q i li (if e : i = ls.length - 1 then .inr (od.imp (by omega) (e ▸ ·)) else .inl (by omega))
  exact ⟨by have := (q (ls.length - 1) (by omega)).1; omega, fun i li => (q i li).2⟩
/-- COMPLETE. At any anchor whose blocks lv extend the floor (h = k 2^g), and with no floor (k = 0, X = 0), the rows have a witness. -/
theorem floor_complete (on : ∀ c, P.off c = false) {g k} (gd : g ≤ P.dH) {lv : List (List W)} (a : k * 2 ^ g ≤ lv.length) (b : k ≤ 2 ^ (P.dH - g)) {x w s} (rt : w.rt = rt2 o P lv)
    (e : w.tr = o.H DomainTagNumber.fl [s, rt2 o P (lv.take (k * 2 ^ g))]) : ∃ r : FRow W Bool, r.p.length + g = P.dH ∧ P.ok (flr (val o) x w r) = true := by
  simp only [Par.ok, flr, FRow.X, on, all_cons, all_nil, Chk.ok, vand, vsel, climb_val, rt, e, rt2, AppendTrees.root2, map_take]
  by_cases k0 : k = 0
  · exact ⟨⟨s, s, false, replicate (P.dH - g) (false, s)⟩, by simp; omega, by simp [k0]⟩
  · obtain ⟨y, p, l, u, v⟩ := flr_path (o := o) (t := DomainTagNumber.nd) g _ k (by omega) b (lv.map (AppendTrees.root (nd o DomainTagNumber.nd) (zero o) P.dI)) (by simpa)
    rw [Nat.sub_add_cancel gd] at u v
    exact ⟨⟨s, y, true, p⟩, by simp; omega, by rw [← u, ← v]; simp; exact .inr rfl⟩
end LedgerRules.Safe
#print axioms LedgerRules.Safe.floor_bind
#print axioms LedgerRules.Safe.Fam.Ok.floor_form
#print axioms LedgerRules.Safe.floor_complete
