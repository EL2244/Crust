import RecursiveGate.Interface
import RecursiveVerifier.LateWindowFormats
import RecursiveVerifier.FoldWeightsLemmas
import Region.TwoTableFold
import Region.NamedExtractor
/-! The step: the two good events fail rarely for one random function of whole messages, each alone at all Q calls. -/
open Finset Classical
set_option linter.deprecated false
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum
namespace RecursiveGate
open TowerProofs TowerField RecursiveVerifier RecursiveVerifier.WholeMessageStep RecursiveVerifier.ProductDecider
open Rows (D Out)
open ChildLayoutSteps (Cell)
attribute [-instance] Rows.instDecidableEqD Rows.instDecidableEqOut
namespace RareEvents
@[simp] theorem Rn_len {α} (n) (f : ℕ → α) : (Rn n f).length = n := by simp [Rn]
@[simp] theorem cns_len (G a n) : (cns G a n).length = n := Rn_len ..
theorem rp_len (G) {s} : ∀ l n a, chain s l n → (rp G s l a).length = n.m
  | [], _, _, h => by simp [rp, h.2.2, add_comm]
  | _ :: l, _, _, h => by simp [rp, rp_len G l _ _ h.2.2.2.2, h.2.2.1]
theorem ru_len (G o) : ∀ l n a, chainU l n → (ru G o l n a).length = n.m
  | [], _, _, _ => by simp [ru]
  | _ :: l, _, _, h => by simp [ru, cnf, ru_len G o l _ _ h.2.2.2.2, h.2.2.1]
theorem pt_len (G) {σ : Sx} (h : σ.Ok) : let p := pt G σ; let n := σ.s.nb; p.rl.length = 8 ∧ p.xz.length = n + 8 ∧ p.rw.length = n + 8 ∧ (σ.isRight → p.gp.length = n + 4) ∧ (σ.s.rg → p.gp.length = RegionReader.s σ.s.rx + 1) := by
  obtain ⟨e, ⟨s, rfl, k⟩ | ⟨w, rfl, k⟩⟩ | ⟨w, e, k, r, g⟩ | ⟨w, e, k, r, g⟩ := h.cases <;> rw [pt, e] <;> first | rw [Sx.no_rg e] | rw [← (Sx.un_s e).1, r]
  all_goals simp only [ptP, ptU, ptR, cnf, Sx.s, Option.elim_none, Option.elim_some, Sum.elim_inl, Sum.elim_inr, id, List.length_append, List.length_take, List.length_drop, List.length_cons, cns_len, Rn_len, true_and, Sum.isRight, Bool.false_eq_true, false_imp_iff, implies_true, and_true, decide_eq_true_eq, *, reduceIte, forall_const]
  · have := k.2.2.2.1; simp only [rp, List.length_append, cns_len]; omega
  · have := k.2.2.1; rw [rp_len G _ _ _ k.2.1]; omega
  · have := k.2.1; rw [ru_len G _ _ _ _ k.1]; exact ⟨by split <;> simp only [List.length_append, cns_len]; omega, by omega, fun y => by rw [if_pos y, cns_len]⟩
  · have := k.2.1; have := k.2.2.2.2.1; rw [rp_len G _ _ _ k.chain]; omega
theorem flat_at {α β} {f : α → List K} {c : β → ℕ} (p) {ps ks} (h : List.Forall₂ (fun b y => (f y).length = c b) ps ks) : (ks.flatMap f).length = (ps.map c).sum ∧ ∀ j a, ks[j]? = some a → ∃ q, (ks.flatMap f ++ p).drop ((ps.take j).map c).sum = f a ++ q := by
  induction h with
  | nil => exact ⟨rfl, nofun⟩
  | cons a _ i => exact ⟨List.length_append.trans (congrArg₂ _ a i.1), fun j _ e => by
      cases j; cases e; exact ⟨_, List.append_assoc ..⟩
      rw [List.flatMap_cons, List.append_assoc, List.take_succ_cons, List.map_cons, List.sum_cons, ← List.drop_drop, List.drop_left' a]; exact i.2 _ _ e⟩
theorem w4_drop (m : List K) (a b) : w4 (m.drop a) b = w4 m (a + b) := by simp only [w4, Rows.D.of, List.getD_eq_getElem?_getD, List.getElem?_drop, add_assoc]
def lt (t y : List K) : D := .of (fun q => (List.range 8).foldl (fun u j => u ^^^ kmul (t.getD (q + j) 0) (y.getD (4 + j) 0)) (y.getD q 0 ^^^ t.getD (11 + q) 0)) 0
end RareEvents
open RareEvents
namespace Rg
variable {R : Rg} {B C : Log Wi Cell} {i : ℕ} {ks : List Nm} {ps : List (List ℕ)} {t : List K} {y : Nm} {p : List ℕ}
theorem all_kid (h : List.Forall₂ (R.Kid B) ps ks) : ∀ y ∈ ks, ∃ p ∈ ps, R.Kid B p y := by
  induction h with | nil => nofun | cons a _ i => exact List.forall_mem_cons.2 ⟨⟨_, .head _, a⟩, fun y m => (i y m).imp fun _ z => ⟨.tail _ z.1, z.2⟩⟩
variable (R) in
/-- a slot with the region; words of slots at a, or a + b, each -/
def rh (p : List ℕ) : ℕ := (R.rg (p.headD 0)).toNat
variable (R) in
def off (a b : ℕ) (ps : List (List ℕ)) : ℕ := (ps.map fun p => a + b * R.rh p).sum
theorem bind_at (g : ∀ p ∈ ps, ∀ j ∈ p, R.rg j = R.rg (p.headD 0)) (h : List.Forall₂ (R.Kid B) ps ks) : (R.bind ks).length = R.off 11 7 ps ∧ ∀ j y, ks[j]? = some y → let m := R.bind ks ++ t; let r := R.rh (ps.getD j []); let a := m.drop (R.off 8 4 (ps.take j))
    w4 a (4 * r) = R.st y ∧ (a.drop (4 * r + 5)).take 3 ++ a.take (4 * r) = y.v1 ∧ (m.drop (R.off 8 4 ps + R.off 3 3 (ps.take j))).take (3 + 3 * r) = y.v2 := by
  replace h : List.Forall₂ (fun p y => y.v1.length = 3 + 4 * R.rh p ∧ y.v2.length = 3 + 3 * R.rh p) ps ks := by
    induction h with | nil => exact .nil | cons a _ i => exact .cons (by rw [rh, ← g _ (.head _) _ a.1]; exact a.2.2.2.2) (i fun p m => g p (.tail _ m))
  have a := flat_at (f := fun y => y.v1.drop 3 ++ (R.st y).l ++ (y.m.getD 0 0 ^^^ kmul (y.m.getD 1 0) 256) :: y.v1.take 3) (c := fun p => 8 + 4 * R.rh p) (ks.flatMap (·.v2) ++ t) (h.imp fun _ _ k => by simp [k.1, Rows.D.l]; omega)
  have b := flat_at t (h.imp fun _ _ k => k.2)
  refine ⟨by rw [bind, List.length_append, a.1, b.1, ← List.sum_map_add]; exact congrArg _ (List.map_congr_left fun _ _ => by omega), fun j y e => ?_⟩
  obtain ⟨q, u⟩ := a.2 j y e; obtain ⟨r, v⟩ := b.2 j y e; obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 e; have k := h.get (h.length_eq ▸ l) l
  dsimp only; rw [bind, List.append_assoc, List.getD_eq_getElem _ _ (h.length_eq ▸ l), off, off, off, u, ← List.drop_drop, ← List.drop_drop, List.drop_left' a.1, v, ← Nat.add_zero (4 * _), ← w4_drop, Nat.add_zero]
  have z : (ks[j].v1.drop 3).length = 4 * R.rh (ps[j]'(h.length_eq ▸ l)) := by rw [List.length_drop]; exact Nat.sub_eq_of_eq_add' k.1
  simp only [List.append_assoc, List.drop_left' z, List.take_left' z]
  exact ⟨rfl, (congrArg (· ++ _) (List.take_left' (List.length_take_of_le (k.1.ge.trans' (Nat.le_add_right ..))))).trans (List.take_append_drop ..), List.take_left' k.2⟩
/-- the steps of a child; the first one names its header -/
theorem Kid.walk (k : R.Kid B p y) : ∃ u a, R.lay.Walk B (u ++ [a]) (R.st y) ∧ (u ++ [a]).length = (steps (R.ly y.id).sg).length ∧ view (R.lay.en y.id) (u ++ [a]) = (y.G, []) ∧ w4 (ms a.1) 5 = y.d := by
  obtain ⟨-, -, ⟨u, w, l, v⟩, x, -⟩ := k
  obtain rfl | ⟨u, a, rfl⟩ := u.eq_nil_or_concat' ; rw [← (Prod.mk.inj v).1] at x; cases x
  have := (view0 (en := R.lay.en y.id) (by unfold lay ly Sx.ly; dsimp only; cases Sx.un (R.sh y.id); cases R.sh y.id <;> rfl; rw [Option.elim_some]; split <;> rfl) a u).1
  exact ⟨u, a, w, l, v, by rw [v, x] at this; rw [← w4_drop _ 4 1, ← this]; rfl⟩
theorem hrg (h : R.Ok) (m : i ∈ R.ids) : ∀ p ∈ R.kids i, ∀ j ∈ p, R.rg j = R.rg (p.headD 0) := (h.2.2 i m).1.2.2.2.2.2.2.2.2
theorem k64 (h : R.Ok) : ∀ i ∈ R.ids, (R.kids i).length ≤ 64 := fun i m => (h.2.2 i m).1.2.2.2.2.1
variable (R) in
/-- the data of a fold: children and pads; late pointers: each child's state, d, the pads' digest -/
@[reducible] noncomputable def lr (h : R.Ok) : Lr (List Nm × List K) where
  key := R.key
  I := R.ids.toFinset
  en i j := (R.fn i - 1) / 124 ≤ j
  n := 66
  Dat i B m d := List.Forall₂ (R.Kid B) (R.kids i) d.1 ∧ ∃ t, R.Pads B i d.2 t ∧ m = R.bind d.1 ++ t ∧ i ∈ R.ids
  Top i B m j a := let t := m.drop (R.off 11 7 (R.kids i)); if j < 64 then a = w4 (m.drop (R.off 8 4 ((R.kids i).take j))) (4 * R.rh ((R.kids i).getD j [])) else if j = 64 then a = w4 t 15 else ∃ y, Pa B [] y (w4 t 15) ∧ a = lt t y
  uniq := by
    rintro i B _ ⟨ks, p⟩ ⟨ks', p'⟩ hc np ⟨a, t, c, rfl, z⟩ ⟨a', t', c', e, -⟩
    have u := bind_at (t := t) (hrg h z) a; have u' := bind_at (t := t') (hrg h z) a'; rw [← e] at u'
    cases (List.append_inj e (u.1.trans u'.1.symm)).2
    refine Prod.ext (List.ext_getElem (a.length_eq.symm.trans a'.length_eq) fun j l l' => ?_) ?_
    · have v := u.2 j _ (List.getElem?_eq_getElem l); have v' := u'.2 j _ (List.getElem?_eq_getElem l')
      obtain ⟨_, -, k⟩ := all_kid a _ (List.getElem_mem l); obtain ⟨_, -, k'⟩ := all_kid a' _ (List.getElem_mem l')
      generalize ks[j] = y, ks'[j] = y' at v v' k k'
      obtain ⟨_, _, w, -, g, d⟩ := k.walk; obtain ⟨_, _, w', -, g', d'⟩ := k'.walk
      obtain ⟨rfl, ⟨⟩⟩ := List.append_inj' (w.uniq hc np w' (v.1.symm.trans v'.1)) rfl
      have m := k.2.1.uniq hc k'.2.1 (d.symm.trans d')
      rw [Nm.id, m] at g
      cases y; cases y'; cases m; cases d.symm.trans d'; cases g.symm.trans g'; cases v.2.1.symm.trans v'.2.1; cases v.2.2.symm.trans v'.2.2; rfl
    · unfold Pads at c c'; split_ifs at c c'; swap; exact c.1.trans c'.1.symm
      obtain ⟨-, y, b, c⟩ := c; obtain ⟨-, y', b', c'⟩ := c'; cases b.uniq hc b' rfl; exact c.uniq hc c' rfl
  one hc a b := by
    dsimp only at a b; split_ifs at a b; exacts [a.trans b.symm, a.trans b.symm, let ⟨_, c, a⟩ := a; let ⟨_, d, b⟩ := b; by cases c.uniq hc d rfl; exact a.trans b.symm]
  stab := by
    rintro i B C _ ⟨ks, p⟩ e v s w n ⟨a, t, c, rfl, o⟩
    have u := bind_at (t := t) (hrg h o) a; have l := k64 h i o
    simp only [List.drop_left' u.1] at n
    refine ⟨List.forall₂_iff_get.2 ⟨a.length_eq, fun j l1 l2 => ?_⟩, t, ?_, rfl, o⟩
    · have k := a.get l1 l2; obtain ⟨_, z, q, r, g, d⟩ := k.walk
      exact ⟨k.1, k.2.1.off s fun x => w z (q.mem z (by simp)) (x ▸ d ▸ win _ (by omega)), ⟨_, q.off s w fun x => n j (by omega) (by rw [if_pos (by omega), x]; exact (u.2 j _ (List.getElem?_eq_getElem l2)).1.symm), r, g⟩, k.2.2.2⟩
    · unfold Pads at c ⊢; split_ifs at c ⊢; swap; exact c
      obtain ⟨l, y, b, c⟩ := c; have b := b.off s (n 64 (by omega)); exact ⟨l, y, b, c.off s fun x => n 65 (by omega) ⟨y, b, x⟩⟩
variable (R) in
noncomputable def fV (i : ℕ) (d : List Nm × List K) : IOP (List K) Cell (List K) (FF × List FF × FF) := (fld dE ch (dE d.2) (R.cl i d.1).length (R.np i) fun j => ((R.cl i d.1).getD j 0).1).andThen .ret
variable (R) in
def fT (i : ℕ) (d : List Nm × List K) (a : FF × List FF × FF) : Prop := let M := Mx (R.nb i + 2) (R.nb i) (Mt R.k R.C); let Z := Mz (RegionReader.nw R.rd) (RegionReader.s R.rd) (RegionReader.M2 R.rd); let k := RegionReader.n2 R.rd; let l := d.1.flatMap (R.c1 i); let z := d.1.flatMap R.c2
  a.2.2 = sw a.1 (a.2.1.take (R.n1 i)) 0 l * eqT (a.2.1.drop (R.n1 i)) 0 * mle (a.2.1.take (R.n1 i)) M + sw a.1 (a.2.1.take k) l.length z * eqT (a.2.1.drop k) 0 * mle (a.2.1.take k) Z → (∀ x ∈ l, x.1 = ip (R.n1 i) x.2 M) ∧ ∀ x ∈ z, x.1 = ip k x.2 Z
theorem fV_safe [Fintype HiddenFolds.Cl] {d : List Nm × List K} (l : (R.cl i d.1).length ≤ 256) (k : d.1.flatMap R.c2 = [] ∨ RegionReader.n2 R.rd ≤ R.np i) : (R.fV i d).Safe (1 / 2 ^ 184) (fun _ => R.fT i d) [] := by
  have dr : IP.Draw (1 / 2 ^ 184) ((256 : ℕ) / Fintype.card FF) ch := ch_le (by rw [HiddenFolds.card_FF]; norm_num)
  unfold fV fT cl at *; generalize d.1.flatMap (R.c1 i) = a, d.1.flatMap R.c2 = b, RegionReader.n2 R.rd = n at *; rw [List.length_append] at l ⊢
  wlog q : n ≤ R.np i generalizing n
  · cases k.resolve_right q; simpa [sw] using this 0 (.inl rfl) (Nat.zero_le _)
  refine IP.Safe.andThen (fld_safe2 dE (by positivity) dr ⟨by omega, by omega⟩ (dE d.2) (R.n1_le i) q _ (Mx (R.nb i + 2) (R.nb i) (Mt R.k R.C)) (Mz (RegionReader.nw R.rd) (RegionReader.s R.rd) (RegionReader.M2 R.rd)) (fun j => (a.getD j 0).2) fun j => (b.getD j 0).2) fun _ y e => ?_
  obtain ⟨u, v⟩ := y (by simpa only [sw, zero_add] using e)
  refine ⟨fun x m => ?_, fun x m => ?_⟩ <;> obtain ⟨j, w, rfl⟩ := List.getElem_of_mem m
  · have := u j w; rwa [List.getD_append _ _ _ _ w, List.getD_eq_getElem _ _ w] at this
  · have := v j w; rwa [List.getD_append_right _ _ _ _ (Nat.le_add_right ..), Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ w] at this
variable (h : R.Ok)
include h
/-- four claims a child at most; claims on the region's table only under an id that carries it -/
theorem cl_kid (m : i ∈ R.ids) (k : List.Forall₂ (R.Kid B) (R.kids i) ks) : (R.cl i ks).length ≤ 256 ∧ (R.nq i = false → ks.flatMap R.c2 = []) ∧ (ks ≠ [] → R.ib i ≠ 0) := by
  have a : ∀ y ∈ ks, (R.c1 i y).length + (R.c2 y).length ≤ 4 ∧ (R.nq i = false → R.c2 y = []) ∧ R.ib i ≠ 0 := fun y u => by
    obtain ⟨p, v, w, -⟩ := all_kid k y u; obtain ⟨k1, k2, -, -, k5⟩ := (h.2.2 i m).2.2.2.2 p v _ w; obtain ⟨z, -, -, -, -, -, -, r, -⟩ := (h.2.2 _ k1).1
    have q : ∀ j, R.nq j = true ↔ ∃ x ∈ R.ids, R.rg x = true ∧ x < 2 ^ R.ib j := fun j => by simp [nq]
    refine ⟨?_, fun n => ?_, fun e => by rw [e] at k2; omega⟩ <;> unfold c2 <;> dsimp only
    · unfold c1; by_cases g : R.rg y.id = true; swap; rw [if_neg g]; split <;> split <;> simp
      rw [if_pos (r g).2, if_pos g, if_neg fun n => by obtain ⟨x, a, -, b⟩ := (q _).1 n; have := (h.2.2 x a).1.1; rw [(r g).2] at b; omega]; simp
    · rw [Bool.eq_false_iff, Ne, q] at n
      rw [if_neg fun g => n (((q _).1 g).imp fun _ x => ⟨x.1, x.2.1, x.2.2.trans_le (Nat.pow_le_pow_right two_pos k5)⟩), if_neg fun g => n ⟨_, k1, g, k2⟩]; rfl
  refine ⟨?_, fun n => List.flatMap_eq_nil_iff.2 fun y u => (a y u).2.1 n, fun n => (a _ (List.head_mem n)).2.2⟩
  rw [cl, List.length_append, List.length_flatMap, List.length_flatMap, ← List.sum_map_add]
  exact (List.sum_le_card_nsmul _ 4 (List.forall_mem_map.2 fun y u => (a y u).1)).trans (by have := k64 h i m; rw [List.length_map, ← k.length_eq, smul_eq_mul]; omega)
theorem VN_safe (i) : (R.VN i).Safe (1 / 2 ^ 132) (fun U o => ∃ v, R.Tb i U o v) [] := by
  unfold VN; split; swap; trivial
  obtain ⟨-, a, c, -⟩ := h.2.2 i ‹_›
  refine IOP.Safe.mono le_rfl (fun _ _ _ ⟨v, a, b⟩ => ⟨v, b, a⟩) (Sx.know ?_ ?_ fun _ => (hG c).2.2) <;> unfold kl <;> revert a <;> cases R.sh i
  exacts [fun a => ⟨a, nofun⟩, fun a => ⟨a, fun _ _ _ _ => if_neg (by omega)⟩, fun _ => hk h.1, fun _ q r c m => by simp only [Sum.elim_inr, kw] at m; split at m; exacts [hk h.1 _ _ c m, nomatch m]]
/-- what the claims of a child say -/
theorem clm (m : i ∈ R.ids) (u : p ∈ R.kids i) (v : y.id ∈ p) (e : ∀ x ∈ R.c1 i y, x.1 = ip (R.n1 i) x.2 (Mx (R.nb i + 2) (R.nb i) (Mt R.k R.C))) (f : ∀ x ∈ R.c2 y, x.1 = ip (RegionReader.n2 R.rd) x.2 (Mz (RegionReader.nw R.rd) (RegionReader.s R.rd) (RegionReader.M2 R.rd))) : R.Dec y.id y.m ∧ R.Tru y := by
  obtain ⟨⟨-, -, n, -⟩, -, -, -, k⟩ := h.2.2 i m; obtain ⟨k1, k2, k3, k4, k5⟩ := k p u _ v; obtain ⟨⟨z, -, -, -, -, -, -, r, -⟩, o, c, -⟩ := h.2.2 _ k1
  obtain ⟨l1, l2, l3, l4, l5⟩ := pt_len y.G o; unfold Sx.s at l2 l3 l4
  simp only [c1, c2, List.forall_mem_append, List.forall_mem_cons] at e f
  obtain ⟨a, b, d, -⟩ := e
  simp only [wt, n1, Nat.reduceEqDiff, reduceIte] at a b d
  refine ⟨fun g => ⟨?_, fun q => ?_⟩, ⟨b.trans ?_, d.trans ((w2_ip _ _ (by unfold s at k3; simp; omega) k2).trans (congrArg _ (funext fun _ => sum_congr rfl fun q w => by rw [Mt_id z (mem_range.1 w), (hG c).1])))⟩, fun g => ?_⟩
  · rw [if_neg g] at a; replace a := a _ (.head _); dsimp only at a; rw [n1, a, w0_ip _ (by simp; omega) (Rn_len ..), Rn_len, Rn_len]; congr 1; simp only [Rn, List.range_add, List.map_append, List.map_map, Function.comp_def, zero_add]
  · rw [if_pos q] at f; rw [← w0z_ip, Rn_len]; exact f.1 _ (.head _)
  swap
  · replace f := f.2
    rw [if_pos g, show RegionReader.n2 R.rd = 12 + (RegionReader.nw R.rd + RegionReader.s R.rd + 8 + 2) by unfold RegionReader.n2; omega, ← (r g).1] at f
    exact (f _ (.head _)).trans (Fx.w3_ip (P := R.fx y.id) _ l1 le_rfl)
  clear f l5 r
  unfold fr kl s at *; generalize R.sh y.id = σ at *; cases σ <;> simp only [Sum.isRight, Bool.false_eq_true, reduceIte, Sum.elim_inl, Sum.elim_inr, id]
  · next w => exact Fr.w1_ip (N := w.fr fun q r => mbL (kr R.k q r)) (by omega) (Mt_blk w) _ _ l1 _
  · next w => have : 11 ≤ w.s.nb := o.sz.2.2; have : _ = w.s.nb + 4 := l4 rfl; rw [show w.s.nb - 10 = w.s.nb - 11 + 1 by omega]; exact w1w_ip _ (by omega) _ (fun q a r b => Mt_wide h.2.1 a b _ w (fun _ => Gm (R.C y.id)) []) _ _ (by simp; omega) l1 _
/-- the bad events on logs (step bounds: WholeMessageStep.Lay.fwd, WholeMessageStep.Lr.fwd) -/
theorem step_of {D} (n : ¬ R.lay.R R.VN (fun i U o => ∃ v, R.Tb i U o v) (1 / 2 ^ 132) D) : R.Step D := Lay.good (VN_safe h) n
theorem last_of {D} (n : ¬ (R.lr h).R R.fV R.fT (1 / 2 ^ 184) D) : R.Last (· ∈ D) := by
  have q := fun i m => (h.2.2 i m).1.2.2.2.2.2.2.1
  obtain ⟨c, g⟩ := Lr.good (N := R.lr h) (fun i m _ _ _ k => have m := List.mem_toFinset.1 m; have z := cl_kid h m k.1; fV_safe z.1 ((R.nq i).eq_false_or_eq_true.symm.imp z.2.1 (q i m))) n
  refine ⟨c, fun i m ks w k ⟨p, t, o, G, a, f1, f2, f3, f4, f5⟩ d y u => ?_⟩
  have z := (cl_kid h m k).2; replace d := d (z.2 (List.ne_nil_of_mem u))
  have := g i (List.mem_toFinset.2 m) o (ks, p) G a ⟨k, t, f1, f2, m⟩ f3 (f5.trans (congrArg₂ _ (by rw [d.1, f4, Rn, Rn, ← List.map_take, List.take_range, min_eq_left (R.n1_le i)]) (by
    cases e : R.nq i; simp [z.1 e, sw]
    rw [d.2 e, f4, Rn, Rn, ← List.map_take, List.take_range, min_eq_left (q i m e)])))
  obtain ⟨q, v, x⟩ := all_kid k y u
  exact clm h m v x.1 (fun _ b => this.1 _ (List.mem_flatMap_of_mem u b)) fun _ b => this.2 _ (List.mem_flatMap_of_mem u b)
/-- the step event, the proofs -/
theorem step_rare (Q : ℕ) : (rf Wi Cell).Rare (¬ R.Step ·) ∅ Q (Q * (1 / 2 ^ 132) + 2049 * (Q + Q ^ 2 / 2) / 2 ^ 256) := Lay.rare (VN_safe h) (by positivity) Q
/-- the last event, the folds of all ids -/
theorem last_rare (Q : ℕ) : let n : ℝ := #R.ids.toFinset; (rf Wi Cell).Rare (fun D => ¬ R.Last (· ∈ D)) ∅ Q (Q * (n * (1 / 2 ^ 184)) + (2049 + n * 66) * (Q + Q ^ 2 / 2) / 2 ^ 256) := fun β A a =>
  (Ideal.PrC_mono _ fun ω _ => by
    generalize (∅ : Finset _) = D; clear a; induction A generalizing D with
    | ret => exact fun e => by_contra fun n => e (last_of h n)
    | ask q k i => exact Or.imp (fun e => by_contra fun n => e (last_of h n)) (i _ _)).trans (Lr.rare (N := R.lr h) (p := R.fV) (Φ := R.fT) (by positivity) Q β A a)
#print axioms step_rare
#print axioms last_rare
end Rg
end RecursiveGate
