import RecursiveGate.Interface
import RecursiveVerifier.LateWindowFormats
import RecursiveVerifier.FoldWeightsLemmas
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
theorem pt_len (G) {σ : Sx} (h : σ.Ok) : let p := pt G σ; let n := σ.s.nb; p.rl.length = 8 ∧ p.xz.length = n + 8 ∧ p.rw.length = n + 8 ∧ (σ.isRight → p.gp.length = n + 4) := by
  obtain ⟨e, ⟨s, rfl, k⟩ | ⟨w, rfl, k⟩⟩ | ⟨w, e, k, r⟩ := h.cases <;> rw [pt, e]; rotate_right; rw [← (Sx.un_s e).1, r]
  all_goals simp only [ptP, ptU, cnf, Sx.s, Option.elim_none, Option.elim_some, Sum.elim_inl, Sum.elim_inr, id, List.length_append, List.length_take, List.length_drop, cns_len, Rn_len, true_and, Sum.isRight, Bool.false_eq_true, false_imp_iff, implies_true, and_true, decide_eq_true_eq]
  · have := k.2.1; rw [ru_len G _ _ _ _ k.1]; exact ⟨by split <;> simp only [List.length_append, cns_len]; omega, by omega, fun y => by rw [if_pos y, cns_len]⟩
  · have := k.2.2.2.1; simp only [rp, List.length_append, cns_len]; omega
  · have := k.2.2.1; rw [rp_len G _ _ _ k.2.1]; omega
theorem flat_at {α} {f : α → List K} {c} (p) : ∀ (ks : List α) j a, (∀ y ∈ ks, (f y).length = c) → ks[j]? = some a → ∃ q, (ks.flatMap f ++ p).drop (c * j) = f a ++ q
  | y :: ks, 0, _, _, e => by cases e; exact ⟨_, List.append_assoc ..⟩
  | y :: ks, j + 1, a, h, e => by rw [List.flatMap_cons, List.append_assoc, Nat.mul_succ, Nat.add_comm, ← List.drop_drop, List.drop_left' (h y (.head _))]; exact flat_at p ks j a (fun z m => h z (.tail _ m)) e
theorem flat_len {α} {f : α → List K} {c} : ∀ ks : List α, (∀ y ∈ ks, (f y).length = c) → (ks.flatMap f).length = c * ks.length
  | [], _ => rfl
  | y :: ks, h => by rw [List.flatMap_cons, List.length_append, h y (.head _), flat_len ks fun z m => h z (.tail _ m), List.length_cons]; ring
theorem w4_drop (m : List K) (a b) : w4 (m.drop a) b = w4 m (a + b) := by simp only [w4, Rows.D.of, List.getD_eq_getElem?_getD, List.getElem?_drop, add_assoc]
def lt (t y : List K) : D := .of (fun q => (List.range 8).foldl (fun u j => u ^^^ kmul (t.getD (q + j) 0) (y.getD (4 + j) 0)) (y.getD q 0 ^^^ t.getD (11 + q) 0)) 0
end RareEvents
open RareEvents
namespace Rg
variable {R : Rg} {B C : Log Wi Cell} {i : ℕ} {ks : List Nm} {ps : List (List ℕ)} {t : List K} {y : Nm} {p : List ℕ}
theorem all_kid (h : List.Forall₂ (R.Kid B) ps ks) : ∀ y ∈ ks, ∃ p ∈ ps, R.Kid B p y := by
  induction h with | nil => nofun | cons a _ i => exact List.forall_mem_cons.2 ⟨⟨_, .head _, a⟩, fun y m => (i y m).imp fun _ z => ⟨.tail _ z.1, z.2⟩⟩
theorem bind_at (h : List.Forall₂ (R.Kid B) ps ks) : (R.bind ks ++ t).drop (11 * ps.length) = t ∧ ∀ j y, ks[j]? = some y → let m := R.bind ks ++ t
    w4 m (8 * j) = R.st y ∧ (m.drop (8 * j + 5)).take 3 = y.v1 ∧ (m.drop (8 * ps.length + 3 * j)).take 3 = y.v2 := by
  have a : ∀ y ∈ ks, ((R.st y).l ++ (y.m.getD 0 0 ^^^ kmul (y.m.getD 1 0) 256) :: y.v1).length = 8 := fun y m => by obtain ⟨_, -, k⟩ := all_kid h y m; simp [k.2.2.2.2.1, Rows.D.l]
  have b : ∀ y ∈ ks, y.v2.length = 3 := fun y m => let ⟨_, _, k⟩ := all_kid h y m; k.2.2.2.2.2
  rw [h.length_eq, bind]
  refine ⟨List.drop_left' (by rw [List.length_append, flat_len ks a, flat_len ks b]; ring), fun j y e => ?_⟩
  obtain ⟨q, u⟩ := flat_at (ks.flatMap (·.v2) ++ t) ks j y a e; obtain ⟨r, v⟩ := flat_at t ks j y b e; obtain ⟨_, -, k⟩ := all_kid h y (List.mem_of_getElem? e)
  dsimp only; rw [List.append_assoc, ← Nat.add_zero (8 * j), ← w4_drop, Nat.add_zero, ← List.drop_drop, ← List.drop_drop, u, List.drop_left' (flat_len ks a), v]
  exact ⟨rfl, List.take_left' k.2.2.2.2.1, List.take_left' k.2.2.2.2.2⟩
/-- the steps of a child; the first one names its header -/
theorem Kid.walk (k : R.Kid B p y) : ∃ u a, R.lay.Walk B (u ++ [a]) (R.st y) ∧ (u ++ [a]).length = (steps (R.ly y.id).sg).length ∧ view (R.lay.en y.id) (u ++ [a]) = (y.G, []) ∧ w4 (ms a.1) 5 = y.d := by
  obtain ⟨-, -, ⟨u, w, l, v⟩, x, -⟩ := k
  obtain rfl | ⟨u, a, rfl⟩ := u.eq_nil_or_concat' ; rw [← (Prod.mk.inj v).1] at x; cases x
  have := (view0 (en := R.lay.en y.id) (by unfold lay ly Sx.ly; dsimp only; cases Sx.un (R.sh y.id); cases R.sh y.id; all_goals rfl) a u).1
  exact ⟨u, a, w, l, v, by rw [v, x] at this; rw [← w4_drop _ 4 1, ← this]; rfl⟩
variable (R) in
/-- the data of a fold: children and pads; late pointers: each child's state, d, the pads' digest -/
@[reducible] noncomputable def lr (h : ∀ i ∈ R.ids, (R.kids i).length ≤ 64) : Lr (List Nm × List K) where
  key := R.key
  I := R.ids.toFinset
  en i j := (R.fn i - 1) / 124 ≤ j
  n := 66
  Dat i B m d := List.Forall₂ (R.Kid B) (R.kids i) d.1 ∧ ∃ t, R.Pads B i d.2 t ∧ m = R.bind d.1 ++ t
  Top i B m j a := let t := m.drop (11 * (R.kids i).length); if j < 64 then a = w4 m (8 * j) else if j = 64 then a = w4 t 15 else ∃ y, Pa B [] y (w4 t 15) ∧ a = lt t y
  uniq := by
    rintro i B _ ⟨ks, p⟩ ⟨ks', p'⟩ hc np ⟨a, t, c, rfl⟩ ⟨a', t', c', e⟩
    have u := bind_at (t := t) a; have u' := bind_at (t := t') a'; rw [← e] at u'
    cases u.1.symm.trans u'.1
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
    rintro i B C _ ⟨ks, p⟩ e v s w n ⟨a, t, c, rfl⟩
    have u := bind_at (t := t) a; have l := h i (List.mem_toFinset.1 v)
    simp only [u.1] at n
    refine ⟨List.forall₂_iff_get.2 ⟨a.length_eq, fun j l1 l2 => ?_⟩, t, ?_, rfl⟩
    · have k := a.get l1 l2; obtain ⟨_, z, q, r, g, d⟩ := k.walk
      exact ⟨k.1, k.2.1.off s fun x => w z (q.mem z (by simp)) (x ▸ d ▸ win _ (by omega)), ⟨_, q.off s w fun x => n j (by omega) (by rw [if_pos (by omega), x]; exact (u.2 j _ (List.getElem?_eq_getElem l2)).1.symm), r, g⟩, k.2.2.2⟩
    · unfold Pads at c ⊢; split_ifs at c ⊢; swap; exact c
      obtain ⟨l, y, b, c⟩ := c; have b := b.off s (n 64 (by omega)); exact ⟨l, y, b, c.off s fun x => n 65 (by omega) ⟨y, b, x⟩⟩
variable (R) in
noncomputable def fV (i : ℕ) (d : List Nm × List K) : IOP (List K) Cell (List K) (FF × List FF × FF) := (fld dE ch (dE d.2) (3 * d.1.length) (R.np i) (R.vv d.1)).andThen .ret
variable (R) in
def fT (i : ℕ) (d : List Nm × List K) (a : FF × List FF × FF) : Prop := let M := Mx (R.nb i + 2) (R.nb i) (Mt R.k R.C)
  a.2.2 = (∑ j ∈ range (3 * d.1.length), a.1 ^ j * mle a.2.1 (R.ww i d.1 j)) * mle a.2.1 M → ∀ j < 3 * d.1.length, R.vv d.1 j = ip (R.np i) (R.ww i d.1 j) M
theorem fV_safe [Fintype HiddenFolds.Cl] {d : List Nm × List K} (l : d.1.length ≤ 64) : (R.fV i d).Safe (1 / 2 ^ 184) (fun _ => R.fT i d) [] := by
  have : ((3 * d.1.length + 2 : ℕ) : ℝ) ≤ 2 ^ 8 := by exact_mod_cast (by omega : 3 * d.1.length + 2 ≤ 2 ^ 8)
  have dr : IP.Draw (1 / 2 ^ 184) ((3 * d.1.length + 2 : ℕ) / Fintype.card FF) ch := ch_le (by rw [HiddenFolds.card_FF]; exact (div_le_div_of_nonneg_right this (by positivity)).trans (by norm_num))
  exact IP.Safe.andThen (fld_safe dE (by positivity) dr (dE d.2) (R.np i) (R.vv d.1) _ (R.ww i d.1)) fun _ y => y
variable (h : R.Ok)
include h
theorem k64 : ∀ i ∈ R.ids, (R.kids i).length ≤ 64 := fun i m => (h.2.2 i m).1.2.2.2.2.1
theorem VN_safe (i) : (R.VN i).Safe (1 / 2 ^ 132) (fun U o => ∃ v, R.Tb i U o v) [] := by
  unfold VN; split; swap; trivial
  obtain ⟨-, a, c, -⟩ := h.2.2 i ‹_›
  refine IOP.Safe.mono le_rfl (fun _ _ _ ⟨v, a, b⟩ => ⟨v, b, a⟩) (Sx.know ?_ ?_ fun _ => (hG c).2.2) <;> unfold kl <;> revert a <;> cases R.sh i
  exacts [fun a => ⟨a, nofun⟩, fun a => ⟨a, fun _ _ _ _ => if_neg (by omega)⟩, fun _ => hk h.1, fun _ q r c m => by simp only [Sum.elim_inr, kw] at m; split at m; exacts [hk h.1 _ _ c m, nomatch m]]
/-- what the three claims of a child say -/
theorem clm (m : i ∈ R.ids) (u : p ∈ R.kids i) (v : y.id ∈ p) (e : ∀ j < 3, [dE (y.m.drop 10) (R.np y.id), dE y.v1 0, dE y.v2 0].getD j 0 = ip (R.np i) (R.wt i y j) (Mx (R.nb i + 2) (R.nb i) (Mt R.k R.C))) : R.Dec y.id y.m ∧ R.Tru y := by
  obtain ⟨⟨-, -, n, -⟩, -, -, -, k⟩ := h.2.2 i m; obtain ⟨k1, k2, k3, k4, k5⟩ := k p u _ v; obtain ⟨⟨z, -⟩, o, c, -⟩ := h.2.2 _ k1
  obtain ⟨l1, l2, l3, l4⟩ := pt_len y.G o; unfold Sx.s at l2 l3 l4
  have a := e 0 (by omega); have b := e 1 (by omega); have d := e 2 (by omega)
  simp only [wt, np, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceEqDiff, reduceIte] at a b d
  refine ⟨?_, b.trans ?_, d.trans ((w2_ip _ _ (by unfold s at k3; simp; omega) k2).trans (congrArg _ (funext fun _ => sum_congr rfl fun q w => by rw [Mt_id z (mem_range.1 w), (hG c).1])))⟩
  · rw [Dec, np, a, w0_ip _ (by simp; omega) (Rn_len ..), Rn_len, Rn_len]; congr 1; simp only [Rn, List.range_add, List.map_append, List.map_map, Function.comp_def, zero_add]
  unfold fr kl s at *; generalize R.sh y.id = σ at *; cases σ <;> simp only [Sum.isRight, Bool.false_eq_true, reduceIte, Sum.elim_inl, Sum.elim_inr, id]
  · next w => exact Fr.w1_ip (N := w.fr fun q r => mbL (kr R.k q r)) (by omega) (Mt_blk w) _ _ l1 _
  · next w => have : 11 ≤ w.s.nb := o.sz.2.2; have : _ = w.s.nb + 4 := l4 rfl; rw [show w.s.nb - 10 = w.s.nb - 11 + 1 by omega]; exact w1w_ip _ (by omega) _ (fun q a r b => Mt_wide h.2.1 a b _ w (fun _ => Gm (R.C y.id)) []) _ _ (by simp; omega) l1 _
/-- the bad events on logs (step bounds: WholeMessageStep.Lay.fwd, WholeMessageStep.Lr.fwd) -/
theorem step_of {D} (n : ¬ R.lay.R R.VN (fun i U o => ∃ v, R.Tb i U o v) (1 / 2 ^ 132) D) : R.Step D := Lay.good (VN_safe h) n
theorem last_of {D} (n : ¬ (R.lr (k64 h)).R R.fV R.fT (1 / 2 ^ 184) D) : R.Last (· ∈ D) := by
  obtain ⟨c, g⟩ := Lr.good (fun i m _ _ _ k => fV_safe (k.1.length_eq ▸ k64 h i (List.mem_toFinset.1 m))) n
  refine ⟨c, fun i m ks w k ⟨p, t, o, G, a, f1, f2, f3, f4, f5⟩ d y u => ?_⟩
  have := g i (List.mem_toFinset.2 m) o (ks, p) G a ⟨k, t, f1, f2⟩ f3 (by rw [f5, d, f4])
  obtain ⟨q, v, x⟩ := all_kid k y u; obtain ⟨j, l, rfl⟩ := List.getElem_of_mem u
  refine clm h m v x.1 fun r z => ?_
  have := this (3 * j + r) (by dsimp only; omega)
  rwa [vv, ww, Nat.mul_add_mod, Nat.mul_add_div three_pos, Nat.mod_eq_of_lt z, Nat.div_eq_of_lt z, add_zero, List.getElem?_eq_getElem l] at this
/-- the step event, the proofs -/
theorem step_rare (Q : ℕ) : (rf Wi Cell).Rare (¬ R.Step ·) ∅ Q (Q * (1 / 2 ^ 132) + 2049 * (Q + Q ^ 2 / 2) / 2 ^ 256) := Lay.rare (VN_safe h) (by positivity) Q
/-- the last event, the folds of all ids -/
theorem last_rare (Q : ℕ) : let n : ℝ := #R.ids.toFinset; (rf Wi Cell).Rare (fun D => ¬ R.Last (· ∈ D)) ∅ Q (Q * (n * (1 / 2 ^ 184)) + (2049 + n * 66) * (Q + Q ^ 2 / 2) / 2 ^ 256) := fun β A a =>
  (Ideal.PrC_mono _ fun ω _ => by
    generalize (∅ : Finset _) = D; clear a; induction A generalizing D with
    | ret => exact fun e => by_contra fun n => e (last_of h n)
    | ask q k i => exact Or.imp (fun e => by_contra fun n => e (last_of h n)) (i _ _)).trans (Lr.rare (N := R.lr (k64 h)) (p := R.fV) (Φ := R.fT) (by positivity) Q β A a)
#print axioms step_rare
#print axioms last_rare
end Rg
end RecursiveGate
