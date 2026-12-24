import Acceptance.AcceptanceProofs.FrontHonest
import Acceptance.AcceptanceProofs.BackInterface
/-! Front, honest side: the levels, the last step, the top theorem. -/
open Finset Module
open scoped Classical
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace ByteValidator.SealFront
open XP SealLevels Prog _root_.Seal
variable {ι : Type} {wd : ι → V → Array V} {Y : ℕ → ℕ → ℕ → F} {L : ℕ}
def Un.a (u : Un ι) (i : ℕ) : ℕ := (u.al.at i).1
def Dy.Fin (d : ℕ) (x : Dy ι) : Prop := x.r.length ≤ 32 ∧ ∃ s, Sup s x.o ∧ x.u.G.fin x.u.bat (x.u.G.sims x.u.a x.u.md d s)
def Dy.Mid (d : ℕ) (x : Dy ι) : Prop := x.r.length ≤ 32 ∧ x.T.size = x.u.md.ents[d]!.length ∧
  ∃ s, Sup s x.o ∧ Tin (On s) x.T ∧ x.u.G.fin x.u.bat (x.u.G.sims x.u.a x.u.md d s)
theorem cp_down1 (d) {x : Dy ι} {v C} (h : x.Inv wd Y L) (f : x.Fin (d + 1)) (n : v = x.claim wd Y + C) :
    Cp (down1 d x v) 576 fun s => ((s.1.Inv wd Y L ∧ s.1.Mid d) ∧ s.1.u = x.u) ∧ s.2 = s.1.pend wd Y + C := by
  obtain ⟨u, o, r, _, _⟩ := x
  obtain ⟨wf, st, si, sz, ln⟩ := h
  obtain ⟨rl, s, sp, fi⟩ := f
  dsimp only [down1] at *
  have tk := Sup.take (G := u.G) (al := u.al) (· ∈ u.G.tg u.md.ents[d]!) u.md.ents[d]! (t := #[])
    ((Sup.fold (l := u.md.sums[d]!) (fun _ _ z _ h => h.expand (G := u.G) (al := u.al) z) sp).off u.G.n) (fun _ m => by simp at m) fun _ => id
  generalize e1 : List.foldl (u.G.expand u.al) o _ = o1 at tk ⊢
  generalize e2 : u.G.take _ _ _ _ = t at tk ⊢
  have md : ∀ r : List F, r.length ≤ 32 → Dy.Mid d ⟨u, t.1, r, t.2, 0⟩ := fun r l => ⟨l, by simpa using tk.2.2, _, (ons _ _).2 tk.1,
    fun e m => ⟨(ons (o := #[]) _ _).1 _ (.inr (tk.2.1 e m).1), fun z y => (ons (o := #[]) _ _).1 _ (.inr ((tk.2.1 e m).2 z y))⟩, fi⟩
  have mv := fun i => ((Mv.fold (l := u.md.sums[d]!) (fun o z _ => (st i).expand wf o z) o).trans
    ((Mv.acc (st i).out _ u.G.n o1[u.G.n]!).trans ((st i).take u.md.ents[d]! _ #[]))) sz
  simp only [e1, e2] at mv
  have b : Bil (fun i => En t.1 (u.Xt wd Y i) + Tv t.2 (u.Xt wd Y i) + C) fun r => En t.1 (u.Xr wd Y r) + Tv t.2 (u.Xr wd Y r) + C :=
    ((((Bil.lin _).congr (fun _ => rfl) fun r => (ml_En r _ _).symm).add (.sum _ fun j _ => (Bil.mul (u.Xt wd Y · t.2[j]!.1)
      fun i => Bv t.2[j]!.2 (u.Xt wd Y i)).congr (fun _ => rfl) fun r => congrArg _ (ml_Bv r _ _).symm)).add (.const C))
  have n' : v + o1[u.G.n]! * ByteValidator.sum u.its.size ((eqL r)[·]!) = ml r fun i => En t.1 (u.Xt wd Y i) + Tv t.2 (u.Xt wd Y i) + C := by
    refine by_contra fun y => ne_add (a := o1[u.G.n]! * ByteValidator.sum u.its.size ((eqL r)[·]!)) (t := v) (v := ml r _) (fun z => y (by rw [z, add_comm])) (Eq.trans ?_ n.symm)
    have := u.live (wd := wd) (Y := Y) ln (f := (· u.G.n)) rfl (g := fun _ => 1) fun _ _ => X_n _ _
    simp only [mul_one] at this
    rw [add_comm, sum_eq, ← this, ml_add, ml_const, ← add_assoc, ← ml_mul, ← ml_add]
    refine (congrArg (· + C) ((ml_En _ _ _).symm.trans (congrArg _ (funext fun i => ?_)))).symm
    rw [(mv i).2, show Tv #[] _ = 0 from rfl]
    simp only [List.map_const', List.sum_replicate, smul_zero, zero_add]
    rw [add_assoc, add_assoc, aa, add_zero, add_left_comm, aa, add_zero]
  split_ifs with z
  · refine .pure ⟨⟨⟨⟨wf, st, si, (mv 0).1, ln⟩, md r rl⟩, rfl⟩, n'.trans ?_⟩
    simp only [Dy.pend, Tv, z, sum_range_zero, add_zero, ml_add, ml_const, ml_En]; rfl
  · exact ((b.ceqs r n').bind (m := 0) fun s y => .pure ⟨⟨⟨⟨wf, st, si, (mv 0).1, y.1 ▸ ln⟩, md _ (y.1 ▸ rl)⟩, rfl⟩, y.2⟩).mono (by omega) fun _ => id
theorem cp_downs (d) : ∀ (l : List (Dy ι)) {v C}, (∀ x ∈ l, x.Inv wd Y L ∧ x.Fin (d + 1)) → v = (l.map (·.claim wd Y)).sum + C →
    Cp (downs d l v) (576 * l.length) fun s => ((∀ x ∈ s.1, x.Inv wd Y L ∧ x.Mid d) ∧ s.1.map (·.u) = l.map (·.u)) ∧ s.2 = (s.1.map (·.pend wd Y)).sum + C
  | [], _, _, _, n => .pure ⟨⟨nofun, rfl⟩, n⟩
  | x :: l, _, C, h, n => ((cp_down1 d (h x (.head _)).1 (h x (.head _)).2 (n.trans (add_assoc ..))).bind fun o y =>
    (cp_downs d l (C := o.1.pend wd Y + C) (fun z m => h z (.tail _ m)) (y.2.trans (add_left_comm ..))).bind (m := 0) fun _ z =>
    .pure ⟨⟨List.forall_mem_cons.2 ⟨y.1.1, z.1.1⟩, congrArg₂ List.cons y.1.2 z.1.2⟩, z.2.trans ((add_left_comm ..).trans (add_assoc ..).symm)⟩).mono
    (by simp; omega) fun _ => id
theorem cp_level (d) {l : List (Dy ι)} {v} (h : ∀ x ∈ l, x.Inv wd Y L ∧ x.Fin (d + 1)) (l4 : l.length ≤ 8)
    (pl : placed ((l.map (·.u)).map fun u => (d == 1 && u.md.fold, u.md.ents[d]!.length))) (n : v = (l.map (·.claim wd Y)).sum) :
    Cp (level d l v) 5100 fun s => ((∀ x ∈ s.1, x.Inv wd Y L ∧ x.Fin d) ∧ s.1.map (·.u) = l.map (·.u)) ∧ s.2 = (s.1.map (·.claim wd Y)).sum := by
  refine ((cp_downs d l h (n.trans (add_zero _).symm)).bind (m := 452) fun s ⟨⟨a, us⟩, b⟩ => ?_).mono (by omega) fun _ => id
  rw [← us, List.map_map, ← List.map_congr_left (f := fun x => (d == 1 && x.u.md.fold, x.T.size)) fun x m => by rw [(a x m).2.2.1]; rfl] at pl
  replace pl := of_decide_eq_true pl
  dsimp only at pl ⊢
  generalize places _ = p at pl ⊢
  rw [List.zipIdx_map, List.map_map, List.pairwise_map, List.forall_mem_map] at pl
  have t1 : (s.1.zipIdx.map fun z => {z.1 with off := p.1[z.2]!}).Pairwise Dy.Apart := List.pairwise_map.2 pl.1
  have t2 : ∀ x ∈ s.1.zipIdx.map fun z => ({z.1 with off := p.1[z.2]!} : Dy ι), x.off + x.T.size ≤ p.2.1 := List.forall_mem_map.2 pl.2.1
  generalize e : s.1.zipIdx.map _ = l' at t1 t2 ⊢
  have a : ∀ x ∈ l', x.Inv wd Y L ∧ x.Mid d := e ▸ List.forall_mem_map.2 fun z m =>
    have := a _ (List.fst_mem_of_mem_zipIdx m); ⟨⟨this.1.1, this.1.2, this.1.3, this.1.4, this.1.5⟩, this.2⟩
  replace b : s.2 = (l'.map (·.pend wd Y)).sum := by
    rw [← e, List.map_map]; rwa [add_zero, ← List.zipIdx_map_fst 0 s.1, List.map_map] at b
  replace us : l'.map (·.u) = l.map (·.u) := by rw [← e, List.map_map]; rwa [← List.zipIdx_map_fst 0 s.1, List.map_map] at us
  refine .test (decide_eq_true ⟨t1, t2⟩) ?_
  split_ifs with z
  · exact .pure ⟨⟨fun x m => ⟨(a x m).1, (a x m).2.1, (a x m).2.2.2.imp fun _ y => ⟨y.1, y.2.2⟩⟩, us⟩, b.trans (lcongr fun x m => by
      rw [Dy.pend, Tv, show x.T.size = 0 by have := t2 x m; omega, sum_range_zero, add_zero])⟩
  let A := fun (x : Dy ι) (j : ℕ) => x.u.Xr wd Y x.r x.T[j]!.1
  let B := fun (x : Dy ι) (j : ℕ) => Bv x.T[j]!.2 (x.u.Xr wd Y x.r)
  have mv := fun (U V : V) x m => give_mv (X := x.u.Xr wd Y x.r) (fun i y => (congrArg _ (funext fun k => ((a x m).1.sat k).out i y)).trans (ml_const _ 0))
    U V x.off x.T x.o (a x m).1.size
  refine ((cp_cross (l'.map (·.claim wd Y)).sum _ _ 1 _ (fun q => (l'.map (seg A q)).sum) (fun q => (l'.map (seg B q)).sum) one_ne_zero pl.2.2.2 (b.trans ?_)).bind (m := 0)
    fun w y => .pure ⟨⟨List.forall_mem_map.2 fun x m => have := (a x m).1; ⟨⟨this.1, this.2, this.3, (mv _ _ x m).1, this.5⟩, (a x m).2.1,
      (a x m).2.2.2.imp fun _ y => ⟨y.1.give y.2.1 _ _ _, y.2.2⟩⟩, by rw [List.map_map]; exact us⟩, y.trans ?_⟩).mono (by omega) fun _ => id
  · rw [one_mul, seg_sum _ _ _ t2, add_comm, ← List.sum_map_add]
    exact lcongr fun x m => congrArg _ (sum_congr rfl fun j k => by rw [seg_own A (mem_range.1 k) l' t1 m])
  · rw [seg_sum _ _ _ t2, seg_sum _ _ _ t2, add_comm, ← List.sum_map_add, ← List.sum_map_add, List.map_map]
    exact lcongr fun x m => ((mv _ _ x m).2.trans (by rw [sum_add_distrib]; rfl)).symm
theorem cp_levels : ∀ d {l : List (Dy ι)} {v}, (∀ x ∈ l, x.Inv wd Y L ∧ x.Fin d) → l.length ≤ 8 →
    (∀ e < d, placed ((l.map (·.u)).map fun u => (e == 1 && u.md.fold, u.md.ents[e]!.length))) → v = (l.map (·.claim wd Y)).sum →
    Cp (levels d l v) (5100 * d) fun s => (∀ x ∈ s.1, x.Inv wd Y L ∧ x.Fin 0) ∧ s.2 = (s.1.map (·.claim wd Y)).sum
  | 0, _, _, h, _, _, n => .pure ⟨h, n⟩
  | d + 1, _, _, h, l, p, n => ((cp_level d h l (p d d.lt_succ_self) n).bind fun _ y => cp_levels d y.1.1
    (by simpa using (congrArg List.length y.1.2).trans_le (by simpa using l)) (fun e m => y.1.2 ▸ p e (by omega)) y.2).mono (by omega) fun _ => id
def Claim (Y : ℕ → ℕ → ℕ → F) (L : ℕ) (a : Front) : Prop := a.r.size = L ∧ a.v = ∑ n ∈ range 1600, (a.UF[n]! * ml a.r.toList (Y · (2 * (n / 64) + 1) (n % 64)) +
  a.UB[n]! * ml a.r.toList (Y · (2 * (n / 64)) (n % 64)))
theorem cp_last {l : List (Dy ι)} {v} (h : ∀ x ∈ l, x.Inv wd Y L ∧ x.Fin 0) (n : v = (l.map (·.claim wd Y)).sum) : Cp (last wd L l v) (18 * L) (Claim Y L) := by
  have t : ∀ x ∈ l, x.done := fun x m => List.all_eq_true.2 fun w y => by
    obtain ⟨-, s, sp, f⟩ := (h x m).2
    have := List.all_eq_true.1 f w (sp.1 ▸ y)
    cases e : s[w]!
    · simp [sp.2 w e]
    · simp only [sims, e, Bool.not_true, Bool.false_or] at this
      rw [Bool.or_assoc, Un.pub, this, Bool.or_true]
  refine .test (List.all_eq_true.2 t) ?_
  obtain ⟨f, b, e⟩ := Sm.list l fun x m => sm_Φ (h x m).1
  refine (b.csums L 0 ?_).bind (m := 0) fun s y => .pure ⟨y.1, y.2.trans ?_⟩
  · rw [← e, n, lsum_eq, ← List.sum_map_add]
    exact lcongr fun x m => by rw [claim_eq (h x m).1 (t x m), add_right_comm, aa, zero_add]
  · have := forms (fun q z => ml s.1 (Y · q z)) (l.map (·.form (eqL s.1))) (m := 25) (k := 1600) (k' := 3200) (by norm_num) (by norm_num)
    rw [List.map_map, Function.comp_def, lcongr fun x m => form_eq (h x m).1.wf (eqL s.1) fun q z => ml s.1 (Y · q z)] at this
    simp only [List.toList_toArray]
    rw [this]
theorem units_fin (g : Grp ι) (c : g.G.clean true ∧ g.G.clean false) (th et) {r : List F} (l : r.length ≤ 32) :
    (∀ x ∈ g.units wd th et r, x.Fin 5) ∧ ((g.units wd th et r).map (·.u)).map (·.md) = g.G.mods g.its.size := by
  unfold Grp.units mods
  dsimp only
  by_cases b : 2 < g.its.size
  · have e : g.bat = true := decide_eq_true b
    rw [if_pos e, if_pos b]
    exact ⟨List.forall_mem_singleton.2 ⟨l, _, sup_start _, by simp only [Grp.mk1, Un.md, e]; exact c.1⟩, by simp [Grp.mk1, Un.md, e]⟩
  · have e : g.bat = false := decide_eq_false b
    rw [if_neg (by simp [e]), if_neg b]
    refine ⟨List.forall_mem_map.2 fun z _ => ⟨Nat.zero_le _, _, sup_start _, ?_⟩, List.eq_replicate_iff.2 ⟨by simp, by simp [Grp.mk1, Un.md, e]; exact fun _ _ _ _ => Eq.symm⟩⟩
    have := c.2
    unfold Un.a
    simp only [Grp.mk1, Un.md, e, alias_fst g.G (wd _ _) noW]
    exact this
theorem maxL_le {n} : ∀ {l}, (∀ a ∈ l, a ≤ n) → maxL l ≤ n
  | [], _ => n.zero_le
  | _ :: _, h => max_le (h _ (.head _)) (maxL_le fun a m => h a (.tail _ m))
theorem cp_front {W} (wl : WLin wd W) {gs : List (Grp ι)} (k : ∀ g ∈ gs, g.G.Wf ∧ (g.G.clean true ∧ g.G.clean false) ∧ lg g.G.P.nr ≤ 16 ∧ lg g.its.size ≤ 13)
    (n2 : gs.length ≤ 4) (sh : shape (gs.flatMap fun g => g.G.mods g.its.size)) (si : sites gs ≤ 2 ^ L)
    (ok : ∀ g ∈ gs, ∀ j < g.G.P.nr, ∀ i, g.R W Y g.its g.c j i = 0) : Cp (front wd gs L) (16 + (5100 * 5 + 18 * L)) (Claim Y L) := by
  have h1 := maxL_le (l := gs.map fun g => lg g.G.P.nr) (List.forall_mem_map.2 fun g m => (k g m).2.2.1)
  have h2 := maxL_le (l := gs.map fun g => lg g.its.size) (List.forall_mem_map.2 fun g m => (k g m).2.2.2)
  have h3 : lg gs.length ≤ 2 := by revert n2; generalize gs.length = n; intro; interval_cases n <;> decide
  unfold front
  generalize maxL _ = RB at h1 ⊢
  generalize maxL _ = IB at h2 ⊢
  generalize lg gs.length = GB at h3 ⊢
  refine .test (decide_eq_true (by omega)) (.round ⟨by decide, by omega, Nat.zero_le _⟩ fun co _ _ => ?_)
  have u := fun g y a => units_ok Y wl (k g y).1 (pwt (co[·]!) 1 RB) a (r := (List.range (lg g.its.size)).map (co[RB + GB + ·]!))
    (by simpa using le_lg _) ((le_maxL (List.mem_map_of_mem (f := fun g => g.c + g.len) y)).trans si)
  have f := fun g y a => units_fin (wd := wd) g (k g y).2.1 (pwt (co[·]!) 1 RB) a (r := (List.range (lg g.its.size)).map (co[RB + GB + ·]!))
    (by have := (k g y).2.2.2; simp; omega)
  dsimp only
  generalize e : gs.zipIdx.flatMap _ = l
  have md : (l.map (·.u)).map (·.md) = gs.flatMap fun g => g.G.mods g.its.size := by
    rw [← e, List.map_flatMap, List.map_flatMap, List.flatMap_congr fun z y => (f _ (List.fst_mem_of_mem_zipIdx y) _).2,
      ← List.flatMap_map (f := Prod.fst) (g := fun g : Grp ι => g.G.mods g.its.size), List.zipIdx_map_fst]
  refine (cp_levels 5 (e ▸ List.forall_mem_flatMap.2 fun z y x m => ⟨(u _ (List.fst_mem_of_mem_zipIdx y) _).1 x m, (f _ (List.fst_mem_of_mem_zipIdx y) _).1 x m⟩)
    ?_ (fun d m => ?_) ?_).bind fun s y => cp_last y.1 y.2
  · have := congrArg List.length md
    have b : ∀ g : Grp ι, (g.G.mods g.its.size).length ≤ 2 := fun g => by unfold mods; split <;> simp; omega
    rw [List.length_map, List.length_map] at this
    have c : ∀ l : List (Grp ι), (l.flatMap fun g => g.G.mods g.its.size).length ≤ 2 * l.length := fun l => by
      induction l with
      | nil => rfl
      | cons g l i => have := b g; rw [List.flatMap_cons, List.length_append, List.length_cons]; omega
    have := c gs
    omega
  · have := List.all_eq_true.1 sh d (List.mem_range.2 m)
    rwa [← md, List.map_map] at this
  · rw [← e, flat_sum, lcongr fun z y => (u _ (List.fst_mem_of_mem_zipIdx y) _).2]
    exact (List.sum_eq_zero (List.forall_mem_map.2 fun z y => sum_eq_zero fun j m => by
      rw [show z.1.R W Y z.1.its z.1.c j = fun _ => 0 from funext (ok _ (List.fst_mem_of_mem_zipIdx y) j (mem_range.1 m)), ml_const, mul_zero])).symm
theorem mem_shapes : ∀ {Ps} {gs : List (Grp ι)}, (gs.map (·.G)).Sublist Ps → (gs.flatMap fun g => g.G.mods g.its.size) ∈ shapes Ps
  | [], [], _ => .head _
  | P :: _, gs, h => by
    rcases List.sublist_cons_iff.1 h with h | ⟨r, e, h⟩
    · exact List.mem_flatMap.2 ⟨0, by decide, List.mem_map.2 ⟨_, mem_shapes h, rfl⟩⟩
    · obtain ⟨g, l, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 e
      refine List.mem_flatMap.2 ⟨min g.its.size 3, List.mem_range.2 (by omega), List.mem_map.2 ⟨_, mem_shapes h, congrArg (· ++ _) ?_⟩⟩
      simp only [mods]; split_ifs <;> first | rfl | omega | rw [min_eq_left (by omega)]
/-- Groups on up to four programs, of up to 8,192 items whose rows vanish at their sites. -/
theorem frontC {W} (wl : WLin wd W) {Ps} (c : covers Ps) (n4 : Ps.length ≤ 4) {gs : List (Grp ι)} (sub : (gs.map (·.G)).Sublist Ps) (n : ∀ g ∈ gs, g.its.size ≤ 8192) (In : ℕ → St)
    (ok : ∀ g ∈ gs, ∀ i (l : i < g.its.size), Item0 W g.G g.its[i] In (g.c + i * g.s)) : FrontC (sites gs) (front wd gs) In := fun l _ l21 si => by
  simp only [covers, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at c
  refine (cp_front (Y := fun c q z => .ofBool (ubit (if q % 2 = 1 then perm (In c) else In c)[q / 2]! z)) wl (fun g m => have := c.1 _ (sub.subset (List.mem_map_of_mem m))
    ⟨wf_of this.1.1, this.1.2, this.2, lg_eq _ ▸ (Nat.clog_le_iff_le_pow one_lt_two).2 (n g m)⟩) (by simpa using sub.length_le.trans n4) (c.2 _ (mem_shapes sub)) si
    fun g m j y i => ?_).mono (by omega) ?_
  · rw [Grp.R]
    by_cases b : i < g.its.size
    · rw [Array.getElem?_eq_getElem b]
      refine Eq.trans (congrArg (g.G.P.row _ · _ _) (funext₂ fun l z => ?_)) (ok g m i b j y)
      rw [xs, Nat.mod_mod_of_dvd _ (by decide), show l % 50 / 2 = l / 2 % 25 by omega]; rfl
    · rw [Array.getElem?_eq_none (by omega)]; rfl
  · rintro a ⟨rfl, y⟩
    refine ⟨((fun i => a.r[i.1]!, ∑ n, (a.UF[eno n]! • LinearMap.proj (.inl n) + a.UB[eno n]! • LinearMap.proj (.inr n))), a.v),
      ⟨rfl, by ext <;> simp, fun n => by simp [Pi.single_apply]; exact ⟨rfl, rfl⟩⟩, y.trans ?_⟩
    have e : ∀ t : ℕ → KN ⊕ KN → F, ∀ n, mle (fun c => t (Nat.ofBits c)) (fun i : Fin a.r.size => a.r[i.1]!) n = ml a.r.toList (t · n) := fun t n =>
      Eq.trans (by simp [mle]) (ml_mle (ξ := fun i : Fin a.r.size => a.r[i.1]!) rfl (fun i => by simp [getElem!_def]) (t · n))
    simp only [sum_vec, LinearMap.sum_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, e fun c => Seal.up F (ioB (In c))]
    refine sum_congr rfl fun n _ => ?_
    have := n.2.2.2
    simp only [show eno n / 64 = lno n by unfold eno; omega, show eno n % 64 = n.2.2 by unfold eno; omega, show (2 * lno n + 1) % 2 = 1 by omega,
      show (2 * lno n + 1) / 2 = lno n by omega, show ¬ 2 * lno n % 2 = 1 by omega, show 2 * lno n / 2 = lno n by omega, if_true, if_false, ofBool_eq]
    rfl
end ByteValidator.SealFront
