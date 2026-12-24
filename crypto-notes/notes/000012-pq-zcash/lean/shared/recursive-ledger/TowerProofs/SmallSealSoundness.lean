import TowerProofs.SealCommitRefines
/-! The small seal (seeded last level, slots a power of two): one tree VU, sound, and followed by refU. -/
open Finset
set_option linter.unusedSectionVars false
set_option maxRecDepth 20000
namespace TowerProofs.ReferenceVerifier.Vs
open IP IndexMaps Cx Vk VP VO
attribute [local irreducible] instFintypeQ
variable {Msg Cell : Type} [Fintype Cell] (s : Vs) (c : Coin Cell) (dK : Msg → ℕ → Q) (L Z : Lu × LvC) (r : List (Lu × LvC))
def refU (L Z : Lu) (r : List Lu) : List Ins := let f := s.k.f; let a := L.np * (L.R + L.nv); let b := a + 2 * L.np; let h := s.k.headG (vars b f.ns) (b + f.ns); let q := s.schU L r Z
  VO.ins (L.cm f) 0 ++ .stm 1 b f.ns :: .lag 0 :: (h.2.2 ++ .chk (tabT 0 (vars h.2.1 (VO.len q) :: h.1 ++ [vars 0 a, vars a (2 * L.np)])) :: VO.ins q h.2.1)
noncomputable def mid (P : Pv) : IOP Msg Cell Msg (Msg × List (List Q) × (ℕ → Q)) := .commit 1 <| .read 1 0 fun x => .send (2 * 0) fun _ => (s.k.head c dK x).andThen fun g => tree c dK x (s.rest L.1 (r.map (·.1)) Z.1 P g.1 (s.ents g.2.1 g.2.2.1) g.2.2.2)
noncomputable def VU := IOP.commit 0 (cnT c (L.1.gf + s.k.f.X) fun w => .send (2 * (2 * L.1.np)) fun m => s.mid c dK L Z r (pv s.k.f L.1 (trunc (L.1.np * (L.1.R + L.1.nv)) w) (tr dK (2 * L.1.np) m)))
noncomputable def exU (T : List (Tab Msg)) (o : Msg × List (List Q) × (ℕ → Q)) : ℕ → ℕ → TowerField.K :=
  s.ln fun i => Coin.cdQ (extA (sp c dK s.k.f Z.1 Z.2) T (uy Z.1 o.2.2) (r.map fun u => lvU c dK s.k.f u.1 u.2) (lvC c dK s.k.f L.1 L.2) 0 2 o.2.1 i)
def GoodP : Prop := s.Core ∧ (Ct s.k.f L.1 L.2 ∧ L.1.R = 7 ∧ L.1.np = 13 ∧ L.1.nv = s.k.f.LN + 9 ∧ Cs s.k.f Z.1 Z.2) ∧ VO.Up s.k.f Z.1 L.1 r
variable {s c L Z r}
theorem wtF_rep (h : s.Num) (o) : Rep (s.k.f.LN + 16) (s.Aw o) (s.wtF o) := fun z D m l => by
  unfold wtF Aw; dsimp only; split; simp [TowerProofs.ip, folds_eq]
  have tp : ∀ j (t : List Q) i, ten (eqL (t.map (sq j))) i = eqT t (i % 2 ^ t.length) ^ 2 ^ j := fun j t => by
    induction t with
    | nil => simp [eqL, ten, eqT, Nat.mod_one]
    | cons x t ih => intro i; rw [List.length_cons, pow_succ', eqT, mul_pow, Nat.mod_mul_right_div_self, ← ih, Nat.mod_mul_right_mod]; simp only [eqL, List.map_cons, ten]; split <;> simp [Cx.sq_eq, CharTwo.sub_eq_add, add_pow_char_pow]
  have k : ∀ c j, c.length = s.LN → p2 (eqL (((s.pt o.xr c).drop 5).map (sq j))) z * (sm (s.hi o.xr c).size fun i => sq j (gd (s.hi o.xr c) i) * (gd (eqA (z.drop (13 + s.hb))) (i % (eqA (z.drop (13 + s.hb))).size) *
      gd (fT ((eqL (((s.pt o.xr c).drop 5).map (sq j))).drop z.length) D) (i / (eqA (z.drop (13 + s.hb))).size))) = TowerProofs.ip m (folds z fun i => s.Wt o.xr c i ^ 2 ^ j) (gd D) := fun c j e => by
    have := h.2.2.2.2.2.1; have l2 : ((s.pt o.xr c).drop 5).length = 13 + s.hb := by simp [pt_len h]
    have l3 : (eqL (((s.pt o.xr c).drop 5).map (sq j))).length = 13 + s.hb := by simpa [eqL] using l2
    have := ten_ip (fun i => sq j (gd (s.hi o.xr c) i)) (s.k.f.LN + 3 - s.hb) _ z D m (by rw [l3]; omega)
    simp only [tp, l2, l3] at this
    simp only [Wt, mul_pow, ← Cx.sq_eq j (gd _ _), this, VP.sm_eq, (eqA_ok _).1, gd_eq, List.length_drop]
    exact congrArg _ ((hi_ok h o.xr e).2 (fun i y => sq j y * _) fun _ => by simp [Cx.sq_eq]).symm
  have e := not_not.mp ‹_›
  simp only [ls_eq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, k _ _ e.1, k _ _ e.2]
  simp only [VP.sm_eq, TowerProofs.ip, folds_eq, add_pow_char_pow, mul_pow, Cx.sq_eq, mul_add, add_mul, sum_add_distrib, mul_sum, sum_mul]
  exact congrArg₂ _ (sum_comm.trans (sum_congr rfl fun _ _ => sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring))) (sum_comm.trans (sum_congr rfl fun _ _ => sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)))
variable (h : s.GoodP L Z r)
include h
attribute [local irreducible] head back opnV SY exU extA opnA in
theorem safeU (m : 4096 ≤ c.n) : IOP.Safe (1 / 2 ^ (128 + s.k.f.X)) (fun T o => ∀ J < 2 ^ s.LN, let ln := s.exU c dK L Z r T o J
    s.k.P.Sat ln (pubK (dK o.1) (s.k.ni * J)) (s.k.wval ln (pubK (dK o.1) (s.k.ni * J))) ∧ ∀ u < 64 * s.k.f.neu, (KeccakPrograms.gate ln u).2 = KeccakPerm.f (KeccakPrograms.gate ln u).1) (s.VU c dK L Z r) [] := by
  obtain ⟨g, ⟨a1, a2, a3, a4, a5⟩, up⟩ := h; have := g.k.num
  obtain ⟨θ, o⟩ := lvC_ok dK m a1 (by omega) (by omega)
  have nv : L.1.R + L.1.nv = s.k.f.LN + 16 := by omega
  have s0 := Lv.com_safe (tr dK (2 * L.1.np)) o (Φ := fun T (P : Pd Q) => ∃ u f, T = [] ++ [u] ∧ (lvC c dK s.k.f L.1 L.2).Pinned θ ((lvC c dK s.k.f L.1 L.2).orc ([] ++ [u]) 0) P f) (T := []) (k := .ret) fun u P f hp => ⟨u, f, rfl, hp⟩
  have s1 := fun Ψ h => com_sim dK (Ψ := Ψ) (F := s.mid c dK L Z r) (by exact etaC_eq g.k.cb (by omega)) (by omega) h s0
  refine s1 _ ?_
  rintro P _ ln ⟨u, f, rfl, hp⟩ T x - _
  simp only [rest, tree_lift]; rw [← bind_andThen (s.k.head c dK x) (fun g => VP.ip dK (c.src s.k.f.X) (s.back g.1 (s.ents g.2.1 g.2.2.1) g.2.2.2)), ← front]
  refine Safe.andThen (φ := fun b => ((∀ i, f i ^ 2 ^ 32 = f i) ∧ ∃ J < 2 ^ s.LN, let ln := s.ln (fun i => Coin.cdQ (f i)) J; ¬ s.k.P.Sat ln (pubK (dK x) (s.k.ni * J)) (s.k.wval ln (pubK (dK x) (s.k.ni * J)))) → b.v ≠ TowerProofs.ip (s.k.f.LN + 16) (s.Aw b) f) ?_
    fun b z => IOP.Safe.mono le_rfl ?_ (VO.opn_sim dK g.k.cb a5 r up a1.1.1 ln (nv ▸ wtF_rep g.num b) (opnA_safe dK _ (sp_ok dK m a5) _ _ o (up_ok dK m r up) (T := [] ++ [u] ++ [T]) (l := 0) (n := 2) ⟨rfl, two_pos⟩ hp _ _))
  · exact (em _).elim (fun ⟨a, _, l, n⟩ => (front_safe dK g m a l n).mono fun _ a _ => a) fun e => safe_true (by positivity) _ fun _ a => absurd a e
  rintro T' ⟨_, _, w⟩ _ ⟨rfl, a, rfl, y⟩ J l
  refine ⟨?_, fun u v => funext fun i => ?_⟩
  · rw [show s.exU c dK L Z r T' _ = s.ln fun i => Coin.cdQ (f i) by unfold exU; exact congrArg (fun f : ℕ → Q => s.ln fun i => Coin.cdQ (f i)) y.2.1]; by_contra n
    refine z ⟨fun i => by_contra fun n => absurd (Code.ag_inter (u := _) o.dist (hp.sup o) (g := fun i => f i ^ 2 ^ 32) (fun i hi => by simp only [hp.sup o i hi]; exact zero_pow (by positivity))
      fun e => n (congrFun e i).symm) (not_lt.mpr (y.2.2.trans (card_le_card fun x m => mem_inter.mpr ⟨m, ?_⟩))), J, l, n⟩ (nv ▸ y.1.symm)
    obtain ⟨t, e, b⟩ := (Code.mem_ag _).mp m
    refine (Code.mem_ag _).mpr ⟨t, e, fun ρ r => ?_⟩
    obtain ⟨t, -, rfl⟩ := Option.map_eq_some_iff.mp e
    refine Eq.trans ?_ ((congrArg (· ^ 2 ^ 32) (b ρ r)).trans (by dsimp only; rw [a2]; exact dc_fix g.k.cb _ _))
    simp only [Code.col, Code.enc, fr_sum, mul_pow, rs_fix cantorQ]
  · have := i.2
    simp only [exU, KeccakPrograms.gate, Vs.ln, KeccakPerm.f, show ∀ i, (50 * u + 2 * i) % 2 = 0 by omega, show ∀ i, (50 * u + 2 * i) / 2 = 25 * u + i by omega, if_true]
    rw [if_neg (by omega), if_pos (by omega), show (50 * u + 2 * i + 1) / 50 = u by omega, show (50 * u + 2 * i + 1) / 2 % 25 = i by omega]; rfl
attribute [local irreducible] headG head rest schU in
theorem runU {C : Cx Msg Cell} (tv : C.tv = s.tvU L.1 (r.map (·.1)) Z.1) : ∃ o, C.Run (s.VU C.c C.dK L Z r) (s.refU L.1 Z.1 (r.map (·.1))) (C.x, o) := by
  have gv : ∀ v n, gd (C.dl (vars v n)).toArray = fun i => if i < n then C.ρ (v + i) else 0 := fun v n => funext fun i => by rw [dl_vars]; split <;> simp [gd, Cx.vals, *]
  unfold refU; dsimp only
  generalize hh : s.k.headG _ _ = H, hq : s.schU L.1 _ Z.1 = q
  obtain ⟨o, k⟩ : ∃ o, ∀ z : List Q × List Q × List Q × Q, H.1.map C.dl = [z.1.reverse, z.2.1, z.2.2.1, [z.2.2.2]] → C.D (tabT 0 (vars H.2.1 (VO.len q) :: H.1 ++ [vars 0 (L.1.np * (L.1.R + L.1.nv)), vars (L.1.np * (L.1.R + L.1.nv)) (2 * L.1.np)])) = 0 →
      C.Run (tree C.c C.dK C.x (s.rest L.1 (r.map (·.1)) Z.1 (pv s.k.f L.1 (gd (C.dl (vars 0 (L.1.np * (L.1.R + L.1.nv)))).toArray) (gd (C.dl (vars (L.1.np * (L.1.R + L.1.nv)) (2 * L.1.np))).toArray)) z.1 (s.ents z.2.1 z.2.2.1) z.2.2.2)) (VO.ins q H.2.1) (C.x, o) := by
    by_cases e : ∃ z : List Q × List Q × List Q × Q, H.1.map C.dl = [z.1.reverse, z.2.1, z.2.2.1, [z.2.2.2]]; swap; exact ⟨default, fun z a => (e ⟨z, a⟩).elim⟩
    obtain ⟨z, e⟩ := e
    simp only [D_tab, tv, tvU, List.map_cons, List.map_append, e, List.getD_cons_zero, List.getD_cons_succ, List.reverse_reverse, List.headD_cons, List.cons_append, List.nil_append, hq, show ¬ 4 ≤ 0 by omega, if_false]
    split; swap; exact ⟨default, fun _ _ y => absurd y one_ne_zero⟩
    exact (run_tree (Z := gd (C.dl (vars H.2.1 (VO.len q))).toArray) (v := H.2.1) (fun t => by rw [tv]; exact funext fun _ => (if_pos (by omega)).trans (by rw [Nat.add_sub_cancel_left])) _ q 0 (fun i m => by rw [gv]; exact if_pos (by omega)) ‹_›).imp fun o k y u _ => by
      obtain rfl : z = y := by simp only [List.cons.injEq, List.reverse_inj, and_true] at u; exact Prod.ext u.1 (Prod.ext u.2.1 (Prod.ext u.2.2.1 u.2.2.2))
      exact k
  refine ⟨o, .com (.nonce (.coin fun y t w => ?_))⟩
  rw [if_pos t]; refine .snd (.stm fun u => .lag fun _ => ?_)
  rw [show trunc _ (C.c.wd (C.c.cw y)) = _ from (funext fun i => by unfold trunc; split; exacts [w i ‹_›, rfl]).trans (gv 0 (L.1.np * (L.1.R + L.1.nv))).symm, show tr C.dK _ (C.enc _) = _ from (funext fun i => by unfold tr trunc; split <;> simp [C.dec, Cx.vals, *]).trans (gv (L.1.np * (L.1.R + L.1.nv)) (2 * L.1.np)).symm]
  subst hh; exact head_tr h.1.k (by simp [vars]) (fun i l => by rw [u i l, D_g, dl_vars]; simp [Cx.vals, l]) _ _ _ _ fun z e => .chk (k z e)
#print axioms safeU
#print axioms runU
end TowerProofs.ReferenceVerifier.Vs
