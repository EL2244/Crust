import TowerProofs.ComputableVerifier
/-! The computable verifier is sound when its evaluators are exact. -/
open Finset
set_option linter.unusedSectionVars false
namespace TowerProofs
open IP
variable {K Msg Cell S α : Type} [Field K] [DecidableEq K] [Fintype K] [CharP K 2] [Fintype Cell] {dK : Msg → ℕ → K} {s : Src K Cell} {X : ℕ}
theorem mle_congr {r : List K} {f g : ℕ → K} (h : ∀ i < 2 ^ r.length, f i = g i) : mle r f = mle r g := by
  simp only [mle_eq, ip]; exact sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]
theorem mle_cmul (r : List K) (a : K) (f) : mle r (fun i => a * f i) = a * mle r f := by simpa using mle_lin r f 0 a 0
theorem tenE_eq (j) : ∀ (l : List (K × K)) (r : List K), r.length = l.length → tenE j l r = mle r fun i => ten l i ^ 2 ^ j
  | [], [], _ => by simp [tenE, ten, mle]
  | p :: l, r :: rs, h => by
    rw [tenE, tenE_eq j l rs (by simpa using h), ← mle_cmul, mle, mle, folds_cons]; congr; funext i
    have a : (2 * i + 1) / 2 = i := by omega
    simp [fold, ten, a, mul_pow, CharTwo.sub_eq_add]; ring
theorem ten_eq : ∀ (r : List K) (l) (i), ten (eqP r ++ l) i = eqT r (i % 2 ^ r.length) * ten l (i / 2 ^ r.length)
  | [], l, i => by simp [eqP, eqT, Nat.mod_one]
  | x :: r, l, i => by
    have := ten_eq r l (i / 2)
    simp only [eqP, List.map_cons, List.cons_append, ten, eqT, List.length_cons, pow_succ'] at this ⊢
    rw [this, Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, CharTwo.sub_eq_add, mul_assoc]
theorem eqP_ext (j) {a r : List K} (h : r.length = a.length) : tenE j (eqP a) r = mle r fun i => eqT a i ^ 2 ^ j := by
  rw [tenE_eq j _ _ (by simpa [eqP] using h)]
  refine mle_congr fun i hi => ?_
  have := ten_eq a [] i
  rw [List.append_nil, Nat.mod_eq_of_lt (h ▸ hi), ten, mul_one] at this; rw [this]
theorem ten_th (th : K) : ∀ i < 64, ten ([32, 16, 8, 4, 2, 1].map fun i => (1, th ^ i)) i = th ^ rev6 i := by
  intro i hi; interval_cases i <;> simp [ten, rev6, rev3, ← pow_succ, ← pow_add]
theorem ten_wt (Y : Sys K) {r q : List K} {sx th kp} (hr : r.length = Y.ne) (hq : q.length = 6) (h : ∀ p < 128, kp p = eqT q (p % 64) * if p / 64 = 0 then 1 else sx) :
    (wtP r q sx th).length = Y.ne + 13 ∧ ∀ y < 2 ^ (Y.ne + 13), ten (wtP r q sx th) y = Y.Wt r kp th y := by
  refine ⟨by simp [wtP, eqP, hr, hq], fun y hy => ?_⟩
  have : y / 2 ^ Y.ne < 2 ^ 13 := Nat.div_lt_of_lt_mul (by rwa [← pow_add])
  rw [wtP, ten_eq, ten_eq, ten, ten_th _ _ (by rw [hq, hr]; omega), Sys.Wt, h _ (by omega), hr, hq]
  generalize y / 2 ^ Y.ne = x at *
  rw [show x % 128 % 64 = x % 2 ^ 6 by omega, show x % 128 / 64 = x / 2 ^ 6 % 2 by omega, show x / 2 ^ 6 / 2 = x / 128 by omega, mul_assoc]
theorem core_sim (C : LC K) {n τ o l Wt v} (h : l.length = n ∧ ∀ y < 2 ^ n, ten l y = Wt y) :
    Sim (fun a b => a = b ∧ a.2.1.length = n) (coreX dK s X C n τ o l v) (C.core dK s n τ o Wt v) :=
  sim_send fun _ => sim_chal fun _ => sim_rounds fun c _ => sim_send fun _ => sim_check id fun _ => sim_chal fun _ => sim_rounds fun r hr => sim_send fun _ =>
    sim_check (fun e => by
      rw [e, mle, folds_sum]; congr 2; funext j
      rw [tenE_eq _ _ _ (hr.trans h.1.symm)]; exact congrArg _ (mle_congr fun i hi => by rw [h.2 i (hr ▸ hi)])) fun _ => sim_ret ⟨rfl, hr⟩
structure SysE.Exact (e : SysE K) (Y : Sys K) (C : LC K) (nJ : ℕ) : Prop where
  c : ∀ l al p z r, p.length = 13 → r.length = Y.ne → e.C l al p z r = ip 7 (Sys.tp (Y.c l) al p) (Y.fl C z r (Y.ct l))
  W : ∀ l al p q b, p.length = 13 → q.length = 7 →
    e.W l al p q b = ∑ z ∈ range 64, folds q (fun x => Sys.tp (Y.t l) al p x + al ^ 3 * if Y.out x then eqT p x else 0) (rev6 z) * b z
  U : ∀ l al p, p.length = 13 → Ext (Y.ns l + 11) (e.U l al p) (Sys.tp (Y.w l) al p)
  w : ∀ l z r b j, r.length = Y.ne → b.length = Y.ns l → Ext nJ (e.w l z r b j) fun J => push (range (2 ^ Y.ns l) ×ˢ range 128 ×ˢ range 4 ×ˢ range (2 ^ Y.ne))
    (fun x => eqT b x.1 * (C.lag 7 z x.2.1 * (C.RV x.2.2.1 * eqT r x.2.2.2))) (fun x => Y.pl l x.2.2.1 x.2.1 x.2.2.2 x.1) J ^ 2 ^ j
section
variable {e : SysE K} {Y : Sys K} {C : LC K} {nJ : ℕ} (he : e.Exact Y C nJ)
include he
theorem front_sim {l τ o w Wt v} (h : w.length = Y.ne + 13 ∧ ∀ y < 2 ^ (Y.ne + 13), ten w y = Wt y) :
    Sim (fun a b => a.2.2.1.length = 13 ∧ a.2.1.length = Y.ne ∧ b = ⟨a.1, a.2.1, Sys.tp (Y.w l) a.2.2.2.1 a.2.2.1,
      fun x => Sys.tp (Y.t l) a.2.2.2.1 a.2.2.1 x + a.2.2.2.1 ^ 3 * if Y.out x then eqT a.2.2.1 x else 0, a.2.2.2.2⟩)
      (frontX dK s X C Y.ne e l τ o w v) (Y.front dK s C l τ o Wt v) :=
  (core_sim C h).bind fun a _ x => x.1 ▸ sim_chal fun al => sim_ret ⟨by simp [x.2], by simp [x.2], by
    simp only; rw [he.c _ _ _ _ _ (by simp [x.2]) (by simp [x.2])]⟩
theorem slot_sim {l a v UW v'} (h : a.2.2.1.length = 13) (h' : a.2.1.length = Y.ne) : Sim (fun a b => a.Rep nJ b.v b.U b.w 0) (slotX dK s X Y.ns e l a v)
    (Y.slot dK s C l ⟨a.1, a.2.1, Sys.tp (Y.w l) a.2.2.2.1 a.2.2.1, UW, v'⟩ v) :=
  sim_rounds fun b hb => sim_ret ⟨rfl, fun r hr => by simp only; rw [he.U _ _ _ h _ (by simp [hb, hr]), mle, mle, folds_append],
    fun j => he.w _ _ _ _ j h' hb, fun r _ => by simp [mle_eq, ip]⟩
theorem layers_sim : ∀ l {τ o w Wt v}, (w.length = Y.ne + 13 ∧ ∀ y < 2 ^ (Y.ne + 13), ten w y = Wt y) →
    Sim (fun a b => ∀ j, (a j).Rep nJ (b j).v (b j).U (b j).w 0) (layersX dK s X C Y.ne Y.ns e l τ o w v) (Y.layers dK s C l τ o Wt v)
  | 0, _, _, _, _, _, h => (front_sim he h).bind fun a b x => by
      rw [x.2.2]; exact (slot_sim he x.1 x.2.1).bind fun _ _ y => sim_ret fun _ => y
  | l + 1, _, _, _, _, _, h => (front_sim he h).bind fun a b x => by
      rw [x.2.2]
      refine sim_send fun m => sim_rounds fun q hq => sim_send fun b => sim_check (fun y => by rwa [he.W _ _ _ _ _ x.1 hq] at y) fun _ =>
        (slot_sim he x.1 x.2.1).bind fun _ _ y => sim_check id fun n => sim_chal fun th =>
        (layers_sim l (ten_wt Y x.2.1 (by simp [hq]) fun p hp => ?_)).bind fun _ _ z => sim_ret fun j => by split_ifs; exacts [y, z j]
      have a1 := ten_eq q.1 [] p
      have a2 := ten_eq (q.1.take 6) (eqP (q.1.drop 6)) p
      rw [show eqP (q.1.take 6) ++ eqP (q.1.drop 6) = eqP q.1 ++ [] by simp [eqP, ← List.map_append], a1, hq, Nat.mod_eq_of_lt (show p < 2 ^ 7 from hp), ten, mul_one,
        Lv.drop_cons (by omega), List.drop_of_length_le hq.le, List.length_take_of_le (by omega)] at a2
      rw [a2, div_eq_iff n]
      simp only [eqP, List.map, ten, show p / 2 ^ 6 % 2 = p / 64 by omega]
      split_ifs <;> field_simp <;> norm_num [mul_comm]
theorem run_sim {top n} : Sim (fun a b => ∀ j, (a j).Rep nJ (b j).v (b j).U (b j).w 0) (runX dK s X C Y.ne Y.ns e top n) (Y.run dK s C top n) :=
  sim_chal fun c => layers_sim he n (ten_wt Y (by simp) (by simp) fun p hp => by
    have : p / 64 < 2 := by omega
    interval_cases p / 64 <;> simp)
end
structure SlotE.Exact (e : SlotE K) (P : Slot K) (x : T3 K) (nJ : ℕ) : Prop where
  om : ∀ ν, ν.length = P.n → Ext P.n (e.om ν) (P.om ν)
  F : ∀ t r c, t.length = 2 → r.length = P.n → c.length = P.no →
    Ext 11 (e.F t r c) fun u => mle c fun b => ∑ k ∈ range (2 ^ 2), eqT t k * mle r fun p => P.F k p b u
  w : ∀ c rp j, c.length = P.no → rp.length = P.ln → Ext nJ (e.w c rp j) fun J =>
    push (range (2 ^ P.no) ×ˢ range (2 ^ P.ln)) (fun y => eqT c y.1 * eqT rp y.2) (fun y => P.pl y.2 y.1) J ^ 2 ^ j
  pb : ∀ c rp, c.length = P.no → rp.length = P.ln → Ext 11 (e.pb c rp) fun u => mle c fun b => mle rp fun j => x j b u
structure SlotE.ExactA (e : SlotE K) (A : Clms K) (n : ℕ) : Prop where
  Tb : ∀ i, Ext (A.off 8) (e.Tb i) (A.Tb i)
  kt : ∀ η pt m, η.length = A.kv → pt.length = A.off 8 → Ext n (e.kt η pt m) (A.kt η pt m)
section
variable {e : SlotE K} {P : Slot K} {x : T3 K} {nJ : ℕ} (he : e.Exact P x nJ)
include he
theorem tail_sim {ν rp κ κ' v} (h : ν.length = P.n) (h' : rp.length = P.ln) (k : Ext P.n κ κ') :
    Sim (fun a b => a.Rep nJ b.v b.U b.w b.pb) (tailX dK s X P.n P.no e ν rp κ v) (P.tail dK s x ν rp κ' v) :=
  sim_rounds fun r hr => sim_send fun _ => sim_check (fun y => by rwa [he.om _ h _ hr, k _ hr] at y) fun _ => sim_chal fun _ => sim_rounds fun _ hc =>
    sim_ret ⟨rfl, he.F _ _ _ (by simp) hr hc, fun j => he.w _ _ j hc h', he.pb _ _ hc h'⟩
theorem plain_sim {cg} : Sim (fun a b => a.Rep nJ b.v b.U b.w b.pb) (plainX dK s X P.ln P.n P.no e cg) (P.plain dK s x cg) :=
  sim_chal fun _ => sim_rounds fun _ hr => tail_sim he (by simp) hr fun r _ => by simp [mle_eq, ip]
theorem klane_sim {A : Clms K} (hA : e.ExactA A P.n) {c0 c1} :
    Sim (fun a b => a.Rep nJ b.v b.U b.w b.pb) (klaneX dK s X P.ln P.n P.no e A c0 c1) (P.klane dK s x A c0 c1) :=
  sim_chal fun _ => sim_send fun _ => sim_rounds fun a ha => sim_chal fun _ => sim_rounds fun _ hr => sim_send fun _ =>
    sim_check (fun y => by
      have : ∀ r : List K, mle r (eqT []) = eqT r 0 := fun r => by simp [mle_eq, ip, eqT]
      simpa only [Clms.Q, this, hA.Tb _ _ ha] using y) fun _ => sim_chal fun _ => tail_sim he (by simp) hr fun r h => by
      rw [mle, folds_sum]; exact sum_congr rfl fun m _ => by rw [hA.kt _ _ m (by simp) ha r h, mle]
end
theorem batch_sim {sp : Split K} (hx : ∀ r, r.length = 11 → (sp.xg r).length = 6) {TF n nJ CL} {P : ℕ → ClX K} {P' : ℕ → Pair K}
    (h : ∀ k, (P k).Rep nJ (CL k) (P' k).U (P' k).w (P' k).pb ∧ (P' k).c = k) :
    Sim (fun a b => Ext (6 + nJ) a.1 b.1 ∧ a.2 = b.2) (batchX dK s X sp.xg sp.xc TF n P) (batch dK s sp TF n n CL P') :=
  sim_chal fun mu => by
    simp only [fun k => (h k).1.1]
    refine sim_rounds fun r hr => sim_send fun _ => sim_check (fun y => by simpa only [(h _).2, (h _).1.2.1 _ hr, (h _).1.2.2.2 _ hr] using y) fun _ =>
      sim_chal fun nu => sim_send fun _ => sim_check id fun _ => sim_chal fun sg => sim_ret ⟨fun p hp => ?_, rfl⟩
    rw [mle, folds_sum]; dsimp only
    refine sum_congr rfl fun j _ => congrArg _ ?_
    have l : (p.take 6).length = 6 := by simp; omega
    have := folds_flat (p.take 6) (p.drop 6) (fun g J => ((∑ k ∈ range n, nu ^ k * (P' k).w J) * eqT (sp.xg r.1) g) ^ 2 ^ (j : ℕ)) 0
    rw [List.take_append_drop, l] at this
    refine Eq.trans ?_ this.symm
    rw [eqP_ext _ (l.trans (hx _ hr).symm), mle_eq, l, sum_congr rfl fun k _ => by rw [(h k).1.2.2.1 j _ (by simp; omega), mle], ← folds_sum, mul_comm, ← mle, ← mle_cmul, mle]
    congr; funext J
    simp only [ip, sum_mul, mul_pow, fr_sum (range n)]
    exact sum_congr rfl fun _ _ => by rw [mul_sum, mul_sum]; exact sum_congr rfl fun _ _ => by ring
namespace LvX
def Exact (L : LvX K Cell S) : Prop := (∀ x < L.c.n, Ext L.nv (L.ge x) (L.c.gen x)) ∧ ∀ η, ∀ p < L.np, (L.eta η p).length = L.R + L.nv
variable {L : LvX K Cell S} (h : L.Exact)
theorem reads_sim {l} : ∀ xs {k k' : List (ℕ → K) → IOP Msg Cell S α}, (∀ c, OSim (k c) (k' c)) → OSim (L.reads l xs k) (L.reads l xs k')
  | [], _, _, h => h _
  | _ :: xs, _, _, h => fun _ _ _ x t e => reads_sim xs (fun _ => h _) _ _ _ (x t e)
theorem fold_sim (P v) : Sim (fun a b => a = b ∧ a.1.length = L.R) (L.foldX dK P v) (L.foldP dK P v) := by
  unfold LvX.foldX Lv.foldP; convert sim_rounds' (C := K) (Cell := Cell) L.R [] (v, P.al) using 4; simp
include h
theorem com_sim {k k' : Pd K → IOP Msg Cell S α} (hk : ∀ P, (∀ p < L.np, (P.eta p).length = L.R + L.nv) → OSim (k P) (k' P)) : OSim (L.comX dK k) (L.com dK k') :=
  fun ε Φ T x u => by
    have := x u
    split_ifs at this ⊢ with z
    · exact hk _ (by omega) _ _ _ this
    · exact Sim.andThen (R := fun a b : Pd K => a = b ∧ ∀ p < L.np, (a.eta p).length = L.R + L.nv) (sim_chal fun η => sim_send fun m => sim_ret ⟨rfl, h.2 η⟩)
        (fun a _ y => y.1 ▸ hk a y.2) _ _ _ this
theorem qry_sim {l zs A A' v al k k'} {P : Pd K} (hP : ∀ p < L.np, (P.eta p).length = L.R + L.nv) (hz : zs.length = L.R) (hA : Ext (L.R + L.nv) A A')
    (hk : ∀ A A' v, Ext L.nv A A' → OSim (Msg := Msg) (α := α) (k A v) (k' A' v)) : OSim (L.qryX l P zs A v al k) (L.qry l P zs (folds zs A') v al k') :=
  (sim_chal fun _ => sim_ret (R := Eq) rfl).andThen fun w _ e => e ▸ reads_sim _ fun _ => hk _ _ _ fun r hr => by
    rw [mle, mle_add, folds_sum, ← folds_append]
    refine congrArg₂ _ (hA _ (by simp [hz, hr])) (sum_congr rfl fun j _ => congrArg _ ?_)
    unfold Lv.wt; split_ifs with y
    · simpa [mle] using eqP_ext 0 (by simp [hP _ y, hr])
    · cases (L.ps w.1)[j - L.np]? with
      | none => simp [folds_eq]
      | some x => exact h.1 x x.2 r hr
end LvX
theorem osim_send {n n'} {k k' : Msg → IOP Msg Cell S α} (h : ∀ m, OSim (k m) (k' m)) : OSim (.send n k) (.send n' k') := fun _ _ _ y m => h m _ _ _ (y m)
theorem osim_skip {n} {p q : IOP Msg Cell S α} (h : OSim p q) : OSim (.send n fun _ => p) q := fun _ _ _ y _ => h _ _ _ y
theorem osim_stmt {k k' : S → IOP Msg Cell S α} (h : ∀ x, OSim (k x) (k' x)) : OSim (.commit 1 (.read 1 0 k)) (.commit 1 (.read 1 0 k')) := fun _ _ _ y t x e => h x _ _ _ (y t x e)
theorem opn_sim {ε} : ∀ (r : List (LvX K Cell S)) (L : LvX K Cell S) (_ : ∀ L' ∈ L :: r, L'.Exact) (_ : Chain ε L.toLv (r.map (·.toLv))) {l n A A' v} {P : Pd K}
    (_ : ∀ p < L.np, (P.eta p).length = L.R + L.nv) (_ : Ext (L.R + L.nv) A A'), OSim (opnX dK s X r L l n P A v) (opn dK (s.ch 1) (r.map (·.toLv)) L.toLv l n P A' v)
  | [], L, h, _, _, _, _, _, _, _, hP, hA => by
    rw [opnX, List.map_nil, opn]
    refine (LvX.fold_sim _ _).andThen ?_
    rintro a _ ⟨rfl, x⟩
    exact osim_send fun m => LvX.qry_sim (h L (by simp)) hP x hA fun A A' v e => Sim.andThen (R := Eq) (sim_rounds fun b hb =>
      sim_check (fun z => by rwa [e _ hb, mleX, ← mle_eq] at z) fun _ => sim_ret rfl) fun _ _ _ _ _ _ z => z
  | L' :: r, L, h, c, _, _, _, _, _, _, hP, hA => by
    rw [opnX, List.map_cons, opn]
    refine (LvX.fold_sim _ _).andThen ?_
    rintro a _ ⟨rfl, x⟩
    exact LvX.com_sim (h L' (by simp)) fun P' hP' => LvX.qry_sim (h L (by simp)) hP x hA fun A A' v e =>
      (opn_sim r L' (fun a m => h a (List.mem_cons_of_mem _ m)) c.2.2.2 hP' (c.2.1 ▸ e)).bind _
/-- VX refines the abstract node verifier V -/
theorem vx_sim {ε} {N : Core K Msg Cell S} (h : N.OK ε) {e : SysE K} (he : e.Exact N.Y N.C N.nJ) (hx : ∀ r, r.length = 11 → (N.sp.xg r).length = 6)
    {L0 : LvX K Cell S} {Ls} (e0 : N.L0 = L0.toLv) (e1 : N.Ls = Ls.map (·.toLv)) (hL : ∀ L ∈ L0 :: Ls, L.Exact) {mid mid' lag}
    (hm : ∀ x, Sim (fun a b => ∀ l, (a l).Rep N.nJ (b l).v (b l).U (b l).w (b l).pb) (mid x) (mid' x)) :
    OSim (VX N.dK N.s X N.C N.Y.ne N.Y.ns e N.top N.dp N.nl lag N.sp.xg N.sp.xc N.TF L0 Ls mid) (N.V mid') := by
  have c := h.Ls; have nv := h.nv
  unfold Core.V VX; rw [e0, e1] at *
  refine LvX.com_sim (hL L0 (by simp)) fun P hP => osim_skip ((run_sim he).andThen fun c c' rc => osim_stmt fun x => Sim.andThen ((hm x).bind fun g g' rg =>
    batch_sim (nJ := N.nJ) hx fun k => ?_) fun b b' rb => ?_)
  · unfold Core.pair; split_ifs; exacts [⟨rg k, rfl⟩, ⟨rc _, rfl⟩]
  · rw [rb.2]; exact (opn_sim Ls L0 hL ‹_› hP (nv ▸ rb.1)).bind _
/-- the node statement for the computable merge node -/
theorem mergeX {ε} {N : Core K Msg Cell S} (h : N.OK ε) (hl : 0 < N.nl) {e : SysE K} (he : e.Exact N.Y N.C N.nJ) (hx : ∀ r, r.length = 11 → (N.sp.xg r).length = 6)
    {L0 : LvX K Cell S} {Ls} (e0 : N.L0 = L0.toLv) (e1 : N.Ls = Ls.map (·.toLv)) (hL : ∀ L ∈ L0 :: Ls, L.Exact) (lag) (P : Slot K) (A : Clms K) (hA : A.OK) (dX : S → T3 K)
    {g : S → SlotE K} (hg : ∀ x, (g x).Exact P (dX x) N.nJ ∧ (g x).ExactA A P.n) {c0 c1} (h0 : Draw ε ((A.kv + P.ln) / Fintype.card K) c0)
    (h1 : Draw ε ((P.n + 2) / Fintype.card K) c1) :
    IOP.Safe ε (fun T o => (T[1]?.bind fun t => t 0) = some o.1 ∧ N.Y.Rows N.nJ (N.X T o) N.dp ∧ P.Rows (dX o.1) N.nJ (N.X T o) ∧
      ∀ j < 2 ^ P.ln, A.Holds P.n (P.val (P.env (dX o.1) N.nJ (N.X T o) j) 3))
      (VX N.dK N.s X N.C N.Y.ne N.Y.ns e N.top N.dp N.nl lag N.sp.xg N.sp.xc N.TF L0 Ls fun x =>
        (klaneX N.dK N.s X P.ln P.n P.no (g x) A c0 c1).bind fun c => .ret fun _ => c) [] :=
  vx_sim h he hx e0 e1 hL (fun x => (klane_sim (hg x).1 (hg x).2).bind fun _ _ y => sim_ret fun _ => y) _ _ _ (Core.merge h hl P A hA dX h0 h1)
section Leaf
variable {E : Type} [Field E] [DecidableEq E] [Fintype E] [CharP E 2]
theorem mle_one {E : Type} [Field E] : ∀ r : List E, mle r (fun _ => 1) = 1
  | [] => rfl
  | x :: r => by rw [mle, folds_cons, show fold x (fun _ => 1) = fun _ => 1 by funext; simp [fold]]; exact mle_one r
theorem ip_comm (n) (a b : ℕ → K) : ip n a b = ip n b a := by simp only [ip, mul_comm]
/-- the node statement for the computable rank-1 node -/
theorem leafsX {ε} {N : Core K Msg Cell S} (h : N.OK ε) {e : SysE K} (he : e.Exact N.Y N.C N.nJ) (hx : ∀ r, r.length = 11 → (N.sp.xg r).length = 6)
    {L0 : LvX K Cell S} {Ls} (e0 : N.L0 = L0.toLv) (e1 : N.Ls = Ls.map (·.toLv)) (hL : ∀ L ∈ L0 :: Ls, L.Exact) (lag) {F : Leafs K E Msg Cell S}
    (hn : N.nl ≤ 3) (h1 : Draw ε (64 / Fintype.card E) F.se.c1) (hb : Draw ε (4 / Fintype.card K) F.cb) (hl : ∀ l < N.nl, F.OK N ε l)
    {g : S → ℕ → SlotE K} (hg : ∀ x l, (g x l).Exact (F.P l) (F.dX x l) N.nJ) {Γ : K → List E → ℕ → Ev K}
    (hΓ : ∀ lam a k, Ext a.length (Γ lam a k) fun j => F.B.psi lam (eqT a j * F.B.Y ^ k)) {TE wB} (hT : ∀ l, Ext F.nb (TE l) (F.TE l))
    (hw : ∀ l lam a, a.length = (F.A l).nr → Ext F.nb (wB l lam a) (push (range (2 ^ a.length) ×ˢ range 3) (fun z => F.B.psi lam (eqT a z.1 * F.B.Y ^ z.2))
      fun z => some (F.pe l z.1 z.2))) :
    IOP.Safe ε (fun T o => (T[1]?.bind fun t => t 0) = some o.1 ∧ N.Y.Rows N.nJ (N.X T o) N.dp ∧ ∀ l < N.nl, F.Rel N l o.1 (N.X T o))
      (VX N.dK N.s X N.C N.Y.ne N.Y.ns e N.top N.dp N.nl lag N.sp.xg N.sp.xc N.TF L0 Ls fun x =>
        (lanesX (fun l => leafX N.dK N.s X F.dE F.se F.B (F.P l).ln (F.P l).n (F.P l).no (g x l) Γ (F.A l) (F.xs l) (F.cg l)) N.nl).bind fun c =>
        (bridgeX N.dK N.s X F.B F.cb N.nl F.nb TE wB fun l => (c l).2).bind fun _ => .ret fun l => (c l).1) [] := by
  refine vx_sim h he hx e0 e1 hL (fun x => ?_) _ _ _ (Leafs.sound h hn h1 hb hl)
  have : ∀ n ≤ N.nl, Sim (fun a b => ∀ l, ((a l).1.Rep N.nJ (b l).1.v (b l).1.U (b l).1.w (b l).1.pb ∧ (a l).2 = (b l).2) ∧ (l < n → (a l).2.1.length = (F.A l).nr))
      (lanesX (fun l => leafX N.dK N.s X F.dE F.se F.B (F.P l).ln (F.P l).n (F.P l).no (g x l) Γ (F.A l) (F.xs l) (F.cg l)) n) (F.lanes N x n) := by
    intro n; induction n with
    | zero => exact fun _ => sim_ret fun l => ⟨⟨⟨rfl, fun _ _ => by simp [mle_eq, ip], fun _ _ _ => by simp [mle_eq, ip], fun _ _ => by simp [mle_eq, ip]⟩, rfl⟩, by simp⟩
    | succ n ih =>
      refine fun hn => (ih (by omega)).bind fun a b r => Sim.bind (R := fun a b => (a.1.Rep N.nJ b.1.v b.1.U b.1.w b.1.pb ∧ a.2 = b.2) ∧ a.2.1.length = (F.A n).nr)
        (Sim.bind (R := fun a b => a = b ∧ a.a.length = (F.A n).nr ∧ a.rp.length = (F.P n).ln) (sim_chal fun _ => sim_send fun _ => sim_rounds fun _ ha => sim_send fun _ =>
          sim_chal fun _ => sim_rounds fun _ hr => sim_send fun _ => sim_chal fun _ => sim_check id fun _ => sim_ret ⟨by simp only [mle_one, mul_one], ha, hr⟩)
        fun o _ y => y.1 ▸ sim_chal fun _ => sim_chal fun _ => sim_rounds fun r hr => sim_send fun _ =>
          sim_check (fun z => by simpa only [hΓ _ _ _ _ (hr.trans y.2.2.symm)] using z) fun _ => sim_chal fun t =>
          (tail_sim (hg x n) (by simp) hr fun p hp => ?a).bind fun _ _ z => sim_ret ⟨⟨z, rfl⟩, y.2.1⟩) fun o o' y => sim_ret fun l => ?_
      case a => rw [mle_eq, ip_comm, hp, ip_push _ _ _ fun z m => (hl n hn).xs _ (mem_range.mp (mem_product.mp m).1) _ (mem_range.mp (mem_product.mp m).2), sum_product]
      · by_cases e : l = n
        · subst e; simpa using y
        · simp only [if_neg e]; exact ⟨(r l).1, fun _ => (r l).2 (by omega)⟩
  refine (this _ le_rfl).bind fun a b r => Sim.bind (R := Eq) ?_ fun _ _ _ => sim_ret fun l => (r l).1.1
  simp only [← fun l => (r l).1.2]
  exact sim_chal fun c => sim_rounds fun p hp => sim_check (fun z => z.trans (sum_congr rfl fun l m => by
    rw [hw l _ _ ((r l).2 (mem_range.mp m)) _ hp, hT _ _ hp])) fun _ => sim_ret rfl
end Leaf
#print axioms leafsX
#print axioms mergeX
end TowerProofs
