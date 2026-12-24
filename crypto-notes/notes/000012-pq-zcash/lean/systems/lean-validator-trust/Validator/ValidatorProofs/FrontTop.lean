import Validator.ValidatorProofs.FrontSteps
import Validator.ValidatorProofs.FrontIface
/-! The front: its first step and the top theorem. -/
open Finset Module
open scoped Classical
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace ByteValidator.SealFront
open XP SealLevels Prog _root_.Seal
theorem start_eq {G : Prog} (k : G.Wf) {al x w} {nu : V} {W : ℕ → ℕ → F} (s : G.Sat al (G.X x w)) (h : ∀ c, (c % 2 = 0 → ∀ j, w c = W j c) ∧
    (c % 2 = 1 → w c = ∑ j ∈ range G.P.nr, nu[j]! * W j c)) : En (G.start al nu) (G.X x w) = ∑ j ∈ range G.P.nr, nu[j]! * G.P.row G.fw x (W j) j := by
  have fr := fun j => X_free x k fun c e => (h c).1 e j
  have p5 : ∀ u v : ℕ, G.P.W[u]!.t = 5 ∧ G.free[v]! = true → G.X x w u * G.X x w v = ∑ j ∈ range G.P.nr, nu[j]! * (G.X x (W j) u * G.X x (W j) v) := fun u v t => by
    rw [X_pub _ _ (by omega), (h _).2 (by rw [PFile.key, if_pos t.1]; split <;> omega), sum_mul]
    exact sum_congr rfl fun j _ => by rw [X_pub _ (W j) (by omega), ← fr j v t.2, mul_assoc]
  have on : ∀ i < G.P.az.size, G.P.one i → G.X x w G.P.az[i]! = ∑ j ∈ range G.P.nr, nu[j]! * G.X x (W j) G.P.az[i]! := fun i l o => by
    have a := (k.az i l).2
    rw [if_pos o] at a
    simp only [PFile.one, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at o
    obtain ⟨⟨⟨⟨⟨⟨-, t⟩, c⟩, e1⟩, e2⟩, -⟩, -⟩ := o
    simp only [X_sum _ _ k t, rhs, c, e1, e2, List.map_nil, List.sum_nil, zero_mul, zero_add]
    rw [lcongr fun u m => (a u m).elim (p5 _ _) fun y => by simpa only [mul_comm (G.X x _ u.2)] using p5 _ _ y]
    induction G.P.W[G.P.az[i]!]!.ps <;> simp [mul_add, sum_add_distrib, *]
  rw [Prog.start, (((Mv.fold (fun o j _ => s.add o G.P.az[j]! (if G.P.one j then 1 else nu[j]!)) _).trans (Mv.fold (fun o j _ =>
    (Mv.acc s.out o (G.n + 1 + j) nu[G.P.az.size + j]!).trans (Mv.acc s.out _ G.n (nu[G.P.az.size + j]! * G.P.fx[j]!.2))) _)) Array.size_replicate).2,
    En_zero, zero_add, sum_range_list, sum_range_list]
  simp only [PFile.row, mul_add, sum_add_distrib (s := range G.P.nr), PFile.ones, lsum_eq, sum_filter_list, sum_range_list, mul_sum]
  rw [sum_comm, PFile.nr, sum_range_add, add_right_comm, ← sum_add_distrib]
  congr 1 <;> refine sum_congr rfl fun j m => ?_ <;> rw [mem_range] at m
  · have a := k.az j m
    simp only [if_pos m, ← X_lt _ _ a.1]
    split_ifs at a ⊢ with o
    · rw [one_mul, mul_zero, zero_add, on j m o]; rfl
    · simp [fr j _ a.2]
  · rw [if_neg (by omega), Nat.add_sub_cancel_left, X_n, X_view _ _ ((if_neg (by omega)).trans (if_pos (by unfold Prog.b; omega))),
      Nat.add_sub_cancel_left, mul_one, ← mul_add, PFile.fxv, view, PFile.img, if_pos rfl]
theorem start_size (G : Prog) (al nu) : (G.start al nu).size = G.size := (((Mv.fold (fun o j _ => (sat0 al).add o G.P.az[j]! (if G.P.one j then 1 else nu[j]!)) _).trans (Mv.fold (fun o j _ =>
  (Mv.acc (sat0 al).out o (G.n + 1 + j) nu[G.P.az.size + j]!).trans (Mv.acc (sat0 al).out _ G.n (nu[G.P.az.size + j]! * G.P.fx[j]!.2))) _)) Array.size_replicate).1
theorem zip_sum {α : Type} (f : α × ℕ → F) : ∀ (l : List α) k, ((l.zipIdx k).map f).sum = ∑ i ∈ range l.length, l[i]?.elim 0 fun t => f (t, k + i)
  | [], _ => rfl
  | a :: l, k => by simp [zip_sum f l, sum_range_succ', add_comm, add_left_comm, add_assoc]
theorem flat_sum {α β : Type} (f : α → List β) (g : β → F) (l : List α) : ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l <;> simp [*]
theorem le_maxL {a} : ∀ {l}, a ∈ l → a ≤ maxL l
  | _ :: _, .head _ => le_max_left _ _
  | _ :: _, .tail _ m => (le_maxL m).trans (le_max_right _ _)
theorem le_lg (n) : n ≤ 2 ^ lg n := lg_eq n ▸ Nat.le_pow_clog one_lt_two n
variable {ι : Type} {wd : ι → V → Array V} {W : ι → ℕ → ℕ → F} (Y : ℕ → ℕ → ℕ → F) {L : ℕ} (g : Grp ι)
variable (W) in
def Grp.R (its : Array ι) (c j i : ℕ) : F := its[i]?.elim 0 fun t => g.G.P.row g.G.fw (xs Y (c + i * g.s)) (W t j) j
theorem Grp.site {i} (h : i < g.its.size) : g.c + i * g.s + g.G.P.ncall ≤ g.c + g.len := by
  have : g.G.P.ncall ≤ g.s := by unfold Grp.s; split <;> omega
  have := Nat.mul_le_mul_right g.s h
  rw [Nat.succ_mul] at this; unfold Grp.len; omega
variable {g} (wl : WLin wd W) (k : g.G.Wf)
include wl k
theorem mk1_ok {its : Array ι} {c r wo} (f : ℕ → F) (h : ∀ a ∈ wo, ∀ t ∈ its, wd t (tab g.G.P.nr f) = a) (n : its.size ≤ 2 ^ r.length)
    (si : ∀ i < its.size, c + i * g.s + g.G.P.ncall ≤ 2 ^ L) : let x := g.mk1 its c (tab g.G.P.nr f) wo r
    x.Inv wd Y L ∧ x.claim wd Y = ∑ i ∈ range its.size, (eqL r)[i]! * ∑ j ∈ range g.G.P.nr, f j * g.R W Y its c j i := by
  have s := fun x t m => sat x _ k fun a y => congrArg word (h a y t m)
  refine ⟨⟨k, fun i => ?_, si, start_size .., n⟩, (ml_En ..).symm.trans (Un.live _ n (f := En _) (by simp [En]) fun i (l : i < its.size) => ?_)⟩
  · unfold Un.Xt
    cases e : (g.mk1 its c _ wo r).u.its[i]?
    exacts [sat0 _, s _ _ (Array.mem_of_getElem? e)]
  · refine (start_eq k (s _ its[i] (Array.getElem_mem l)) fun c => by simpa only [tab_size] using wl its[i] (tab g.G.P.nr f) c).trans
      (sum_congr rfl fun j m => ?_)
    rw [tab_get _ (mem_range.1 m), Grp.R, Array.getElem?_eq_getElem l]; rfl
theorem units_ok (th et) {r : List F} (n : g.its.size ≤ 2 ^ r.length) (si : g.c + g.len ≤ 2 ^ L) : (∀ x ∈ g.units wd th et r, x.Inv wd Y L) ∧
    ((g.units wd th et r).map (·.claim wd Y)).sum = ∑ j ∈ range g.G.P.nr, th[j]! * et * ml r (g.R W Y g.its g.c j) := by
  have e : ∀ j, ml r (g.R W Y g.its g.c j) = ∑ i ∈ range g.its.size, (eqL r)[i]! * g.R W Y g.its g.c j i := fun j =>
    (congrArg _ (funext fun i => by split; exacts [rfl, by rw [Grp.R, Array.getElem?_eq_none (by omega)]; rfl])).trans (ml_live n _)
  simp only [e, mul_sum]
  rw [sum_comm]
  unfold Grp.units
  dsimp only
  split
  · have := mk1_ok Y wl k (et * th[·]!) (wo := none) nofun n fun i l => (g.site l).trans si
    refine ⟨List.forall_mem_singleton.2 this.1, (add_zero _).trans (this.2.trans (sum_congr rfl fun i _ => ?_))⟩
    rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  · have := fun t i (l : i < g.its.size) => mk1_ok Y wl k (et * (eqL r)[i]! * th[·]!) (its := #[t]) (c := g.c + i * g.s) (r := []) (L := L)
      (wo := some (wd t _)) (by rintro _ ⟨⟩ _ m; rw [Array.mem_singleton.1 m]) le_rfl fun j y => by
        obtain rfl : j = 0 := by simpa using y
        simpa using (g.site l).trans si
    refine ⟨List.forall_mem_map.2 fun z m => (this _ _ (by simpa using List.snd_lt_of_mem_zipIdx m)).1, ?_⟩
    rw [List.map_map, zip_sum]
    refine sum_congr rfl fun i m => ?_
    have l : i < g.its.size := mem_range.1 m
    rw [Array.getElem?_toList, Array.getElem?_eq_getElem l, Option.elim_some, zero_add]
    refine (this _ _ l).2.trans ?_
    simp only [Grp.R, Array.getElem?_eq_getElem l]
    simp [eqL, eqt, mul_assoc, mul_left_comm]
omit k
theorem ok_front {gs : List (Grp ι)} (k : ∀ g ∈ gs, g.G.Wf) (si : sites gs ≤ 2 ^ L)
    (bad : ∃ g ∈ gs, ∃ j < g.G.P.nr, ∃ i < g.its.size, g.R W Y g.its g.c j i ≠ 0) :
    Ok (front wd gs L) fun a => a.r.size = L ∧ a.v ≠ ∑ n ∈ range 1600, (a.UF[n]! * ml a.r.toList (Y · (2 * (n / 64) + 1) (n % 64)) +
      a.UB[n]! * ml a.r.toList (Y · (2 * (n / 64)) (n % 64))) := by
  have h1 : ∀ a : Fin gs.length, lg gs[a].G.P.nr ≤ maxL _ := fun a => le_maxL (List.mem_map_of_mem (f := fun g => lg g.G.P.nr) (List.getElem_mem a.2))
  have h2 : ∀ a : Fin gs.length, lg gs[a].its.size ≤ maxL _ := fun a => le_maxL (List.mem_map_of_mem (f := fun g => lg g.its.size) (List.getElem_mem a.2))
  unfold front
  generalize maxL _ = RB at h1 ⊢
  generalize maxL _ = IB at h2 ⊢
  have h3 : ∀ a : Fin gs.length, a.1 < 2 ^ lg gs.length := fun a => lt_lg a.2
  generalize lg gs.length = GB at h3 ⊢
  refine .test fun t Us => ?_
  replace t := of_decide_eq_true t
  have h4 : ∀ e : Σ a : Fin gs.length, Fin gs[a].G.P.nr, e.2.1 < 2 ^ RB := fun e => (lt_lg e.2.2).trans_le (Nat.pow_le_pow_right two_pos (h1 _))
  obtain ⟨b1, b2⟩ := bitMon_spec (F := F) (σ := Fin (RB + GB))
  let m : Mix (Σ a : Fin gs.length, Fin gs[a].G.P.nr) (Fin (RB + GB)) IB 32 := ⟨fun e => bitMon fun s => (2 ^ RB * e.1 + e.2 : ℕ).testBit s, fun e e' y => by
    have lt : ∀ e : Σ a : Fin gs.length, Fin gs[a].G.P.nr, 2 ^ RB * e.1.1 + e.2.1 < 2 ^ (RB + GB) := fun e => by
      have := Nat.mul_le_mul_left (2 ^ RB) (h3 e.1); have := h4 e; rw [pow_add]; rw [Nat.mul_succ] at *; omega
    have z := congrArg Nat.ofBits (b1 y)
    rw [Nat.ofBits_testBit, Nat.ofBits_testBit, Nat.mod_eq_of_lt (lt _), Nat.mod_eq_of_lt (lt _)] at z
    obtain ⟨a, j⟩ := e
    obtain ⟨a', j'⟩ := e'
    obtain rfl : a = a' := Fin.ext ((div_of (h4 ⟨a, j⟩)).symm.trans ((congrArg (· / _) z).trans (div_of (h4 ⟨a', j'⟩))))
    exact congrArg _ (Fin.ext (Nat.add_left_cancel z)), fun e => lg gs[e.1].its.size, fun e => h2 _, fun e => by
    have := card_le_univ {s : Fin (RB + GB) | (2 ^ RB * e.1 + e.2 : ℕ).testBit s}
    have := h2 e.1
    rw [(b2 _).1]; rw [Fintype.card_fin] at *; omega⟩
  have sm := m.small (fun e c => gs[e.1].R W Y gs[e.1].its gs[e.1].c e.2 (Nat.ofBits c)) (by
    obtain ⟨g, y, j, a, i, b, c⟩ := bad
    obtain ⟨n, l, rfl⟩ := List.getElem_of_mem y
    exact ⟨⟨⟨n, l⟩, j, a⟩, fun s => i.testBit s, by rw [Nat.ofBits_testBit]; erw [Nat.mod_eq_of_lt (lt_lg b)]; exact c⟩)
  refine (PolyMultLevels.Pr_mono fun c y => by_contra fun n => y.2 ?_).trans ((PolyMultLevels.Pr_equiv (Equiv.arrowCongr finSumFinEquiv.symm (.refl F)) _).le.trans
    ((PolyMultLevels.Pr_inst _ _ _).le.trans (sm.trans (by rw [F.card]; norm_num))))
  have u := fun g y a => units_ok Y wl (k g y) (pwt ((Array.ofFn c)[·]!) 1 RB) a (r := (List.range (lg g.its.size)).map ((Array.ofFn c)[RB + GB + ·]!))
    (by simpa using le_lg _) ((le_maxL (List.mem_map_of_mem (f := fun g => g.c + g.len) y)).trans si)
  refine (ok_levels 5 (List.forall_mem_flatMap.2 fun z y => (u _ (List.fst_mem_of_mem_zipIdx y) _).1) (Ne.symm (mt (Eq.trans ?_) n))).bind
    (fun s y => ok_last y.1 y.2) Us
  rw [flat_sum, lcongr fun z y => (u _ (List.fst_mem_of_mem_zipIdx y) _).2, zip_sum, sum_range, Mix.val, Fintype.sum_sigma]
  refine sum_congr rfl fun a _ => ?_
  rw [List.getElem?_eq_getElem a.2, Option.elim_some, zero_add, sum_range]
  refine sum_congr rfl fun j _ => congrArg₂ _ ?_ (ml_mle (by simp; rfl) (fun b => ?_) _)
  · rw [pwt_eq, pwt_eq, tens_N _ _ (h4 ⟨a, j⟩), tens_N _ _ (h3 a), (b2 _).2, prod_filter]
    have := tenN_add (fun _ => 1) ((Array.ofFn c)[·]!) RB GB (2 ^ RB * a + j)
    rw [mod_of (h4 ⟨a, j⟩), div_of (h4 ⟨a, j⟩)] at this
    rw [← this, tenN, prod_range]
    exact prod_congr rfl fun s _ => by rw [ofFn_get _ (s.2.trans_le (Nat.le_add_right _ _))]; rfl
  · have := b.2.trans_le (h2 a)
    rw [getElem!_pos (List.map _ _) _ (by rw [List.length_map, List.length_range]; exact b.2), List.getElem_map, List.getElem_range, ofFn_get _ (by omega)]; rfl
omit wl
theorem flat_rounds : ∀ n i v, Flat (·.1.length = n) (rounds (fun _ => sumr id) n i v)
  | 0, _, _ => rfl
  | n + 1, _, _ => fun _ _ => (flat_rounds n _ _).bind fun _ => congrArg (· + 1)
theorem flat_eqs : ∀ r v, Flat (fun _ => True) (eqs r v)
  | [], _ => trivial
  | _ :: r, _ => fun _ _ => (flat_eqs r _).bind fun _ => id
theorem flat_cross : ∀ k n p v, Flat (fun _ => True) (cross k n p v)
  | 0, _, _, _ => fun _ _ => trivial
  | k + 1, _, _, _ => fun _ _ => (flat_cross k _ _ _).bind fun _ => id
theorem flat_downs (d) : ∀ (l : List (Dy ι)) v, Flat (fun _ => True) (downs d l v)
  | [], _ => trivial
  | x :: l, v => Flat.bind (g := fun _ => True) (by
    unfold down1; dsimp only; split; exacts [trivial, (flat_eqs _ _).bind fun _ => id]) fun _ _ => (flat_downs d l _).bind fun _ => id
theorem flat_levels : ∀ d (l : List (Dy ι)) v, Flat (fun _ => True) (levels d l v)
  | 0, _, _ => trivial
  | d + 1, _, _ => Flat.bind (g := fun _ => True) ((flat_downs d _ _).bind fun _ _ => .test (by
    dsimp only; split; exacts [trivial, (flat_cross _ _ _ _).bind fun _ => id])) fun _ _ => flat_levels d _ _
theorem front_ok : FrontV := fun wd W gs wl k l _ si => by
  let f : Front → Prop × ((Fin l → F) × Dual F (KN ⊕ KN → F)) × F := fun a => (True, (fun i => a.r[i.1]!,
    ∑ n, (a.UF[eno n]! • LinearMap.proj (.inl n) + a.UB[eno n]! • LinearMap.proj (.inr n))), a.v)
  have fl : Flat (·.r.size = l) (front wd gs l) := by
    unfold front; refine .test ?_
    exact fun _ => (flat_levels _ _ _).bind fun _ _ => .test ((flat_rounds _ _ _).bind fun _ => id)
  refine ⟨toP f (False, 0) _, (fl.sim _ _).mono ?_, fun In n => rbr_of (Us := []) False.elim ((ok_front
    (fun c q z => .ofBool (ubit (if q % 2 = 1 then perm (In c) else In c)[q / 2]! z)) wl (fun g m => wf_of (k g m)) si ?_ []).mono ?_)⟩
  · rintro a _ ⟨rfl, rfl⟩
    exact ⟨trivial, rfl, by ext <;> simp [f], fun n => by simp [f, Pi.single_apply]; exact ⟨rfl, rfl⟩⟩
  · refine by_contra fun y => n fun g m t x => ?_
    obtain ⟨i, b, rfl⟩ := Array.getElem_of_mem x
    refine ⟨_, (g.site b).trans (le_maxL (List.mem_map_of_mem (f := fun g => g.c + g.len) m)), fun j a => by_contra fun z => y ⟨g, m, j, a, i, b, fun e => z ?_⟩⟩
    rw [Grp.R, Array.getElem?_eq_getElem b] at e
    refine Eq.trans (congrArg (g.G.P.row _ · _ _) (funext₂ fun l z => ?_)) e
    rw [xs, Nat.mod_mod_of_dvd _ (by decide), show l % 50 / 2 = l / 2 % 25 by omega]; rfl
  · refine fun a _ y _ => y.2.trans_eq ?_
    have e : ∀ t : ℕ → KN ⊕ KN → F, ∀ n, mle (fun c => t (Nat.ofBits c)) (fun i : Fin l => a.r[i.1]!) n = ml a.r.toList (t · n) := fun t n =>
      Eq.trans (by simp [mle]) (ml_mle (ξ := fun i : Fin l => a.r[i.1]!) y.1 (fun i => by simp [getElem!_def]) (t · n))
    simp only [f, sum_vec, LinearMap.sum_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul,
      e fun c => Seal.up F (ioB (In c))]
    refine sum_congr rfl fun n _ => ?_
    have := n.2.2.2
    simp only [show eno n / 64 = lno n by unfold eno; omega, show eno n % 64 = n.2.2 by unfold eno; omega, show (2 * lno n + 1) % 2 = 1 by omega,
      show (2 * lno n + 1) / 2 = lno n by omega, show ¬ 2 * lno n % 2 = 1 by omega, show 2 * lno n / 2 = lno n by omega, if_true, if_false, ofBool_eq]
    rfl
theorem groups_ok : GroupsV := fun {ι} zs => by
  refine ⟨fun g m => ?_, fun z m t u => ?_⟩
  · obtain ⟨y, v, rfl⟩ := List.mem_map.1 m
    obtain ⟨z, u, e⟩ := List.mem_map.1 (List.fst_mem_of_mem_zipIdx v)
    exact ⟨z, (List.mem_filter.1 u).1, (congrArg Grp.G e).symm, of_decide_eq_true (List.mem_filter.1 u).2⟩
  · obtain ⟨i, e⟩ := List.getElem?_of_mem (List.mem_map_of_mem (f := fun z => (⟨z.1, z.2, 0⟩ : Grp ι))
      (List.mem_filter.2 ⟨m, decide_eq_true (Array.size_pos_of_mem u)⟩ : z ∈ zs.filter (0 < ·.2.size)))
    exact ⟨_, List.mem_map_of_mem (a := (_, i)) (List.mem_zipIdx_iff_getElem?.2 e), rfl, u⟩
end ByteValidator.SealFront
#print axioms ByteValidator.SealFront.front_ok
#print axioms ByteValidator.SealFront.groups_ok
