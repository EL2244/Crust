import TowerProofs.MaskTheorem
/-! The masked verifier with true labels and evaluators; it refines Mk.V. -/
open Finset
set_option linter.unusedSectionVars false
namespace TowerProofs
open IP AV
variable {K Msg Cell S α β γ δ V σ : Type} [Field K] [DecidableEq K] [Fintype K] [CharP K 2] (dK : Msg → ℕ → K) (s : Src K Cell) (X : ℕ) {n : ℕ} (sw : ℕ → ℕ) (sp : ℕ → ℕ → ℕ)
def mqX (k t : ℕ) (v : AV K n) : IP Msg Cell (List K × AV K n) :=
  roundsL (1 + X + 64) (s.ch 1) (fun _ => 4) (fun rs v m r => M sw (k + 2 * rs.length) (dK m) 0 + r • (v + M sw (k + 2 * rs.length) (dK m) 1 + r • M sw (k + 2 * rs.length) (dK m) 1)) t [] v
def mfrontX (ni : ℕ) (e : PlE K) (k l : ℕ) (x : List K) (v : AV K n) : IP Msg Cell (((List K × List K × K) × AV K n) × List (AV K n)) :=
  (roundsL (1 + X + 64) (s.ch 1) (fun _ => 4) (fun rs v m r => let M := M sw (k + 2 * rs.length) (dK m); v + x.getD rs.length 0 • (M 0 + M 1) + r • (M 0 + r • M 1)) (ni + 13) [] v).bind fun a => send 6 fun m =>
  let M := M sw (k + 2 * (ni + 13)) (dK m); resid (a.2 + (mul sw sp (k + 2 * (ni + 13)) (dK m) 0 1 + M 2)) <| chalL (2 + X + 64) (s.ch 2) fun al =>
  .ret (((a.1.take ni, a.1.drop ni, al), M 2 + al • (M 0 + al • M 1) + AV.c (e.C l al (a.1.drop ni) (a.1.take ni))), [])
def mslotX (ns : ℕ → ℕ) (e : PlE K) (k l : ℕ) (a : List K × List K × K) (v : AV K n) : IP Msg Cell ((ClX K × AV K n) × List (AV K n)) :=
  (mqX dK s X sw k (ns l) v).bind fun b => .ret ((⟨0, fun r => e.U l a.2.2 a.2.1 (b.1 ++ r), e.w l a.1 b.1, fun _ => 0⟩, b.2), [])
def mlayersX (ni : ℕ) (ns : ℕ → ℕ) (e : PlE K) (kl : ℕ → ℕ) : ℕ → List K → AV K n → IP Msg Cell ((ℕ → ClX K × AV K n) × List (AV K n))
  | 0, x, v => bindR (mfrontX dK s X sw sp ni e (kl 0) 0 x v) fun a => bindR (mslotX dK s X sw ns e (kl 0 + 2 * ni + 29) 0 a.1 a.2) fun c => .ret (fun _ => c, [])
  | l + 1, x, v => let k := kl (l + 1) + 2 * ni + 29
      bindR (mfrontX dK s X sw sp ni e (kl (l + 1)) (l + 1) x v) fun a => send 2 fun m => (mqX dK s X sw (k + 1) 13 (M sw k (dK m) 0)).bind fun q => send 2 fun b =>
      resid (q.2 + e.W (l + 1) a.1.2.2 a.1.2.1 q.1 • M sw (k + 27) (dK b) 0) <| bindR (mslotX dK s X sw ns e (k + 28) (l + 1) a.1 (a.2 + M sw k (dK m) 0)) fun c =>
      bindR (mlayersX ni ns e kl l (a.1.1 ++ q.1) (M sw (k + 27) (dK b) 0)) fun o => .ret (fun j => if j = l + 1 then c else o j, [])
def mtailX (pn no : ℕ) (e : SlotE K) (k : ℕ) (ν : List K) (κ : Ev K) (v : AV K n) : IP Msg Cell (((ClX K × List K) × AV K n) × List (AV K n)) :=
  (roundsL (2 + X + 64) (s.ch 2) (fun _ => 6) (fun rs v m r => let M := M sw (k + 3 * rs.length) (dK m); M 0 + r • (v + M 1 + M 2 + r • (M 1 + r • M 2))) pn [] v).bind fun r => send 8 fun m =>
  let M := fun i => if i < 2 then AV.c (dK m i) else M sw (k + 3 * pn - 2) (dK m) i
  resid (r.2 + (e.om ν r.1 • (AV.c (dK m 0 * dK m 1) + M 2) + κ r.1 • M 3)) <| chalL (1 + X + 128) (s.chv 1 2) fun t =>
  (mqX dK s X sw (k + 3 * pn + 2) no (AV.sum (2 ^ 2) fun i => eqT (List.ofFn t) i • M i)).bind fun c => .ret (((⟨0, e.F (List.ofFn t) r.1 c.1, e.w c.1 [], e.pb c.1 []⟩, c.1), c.2), [])
def mbatchX (xg xc : List K → List K) (TF : ℕ → K) (k np : ℕ) (CL : ℕ → AV K n) (P : ℕ → ClX K) : IP Msg Cell ((Ev K × K) × List (AV K n)) :=
  chalL (3 + X + 64) (s.ch 3) fun mu => (mqX dK s X sw k 11 (AV.sum np fun c => mu ^ c • CL c)).bind fun r => send (2 * np) fun a =>
  resid (r.2 + AV.sum np fun i => mu ^ i • (P i).U r.1 • (M sw (k + 22) (dK a) i + AV.c ((P i).pb r.1))) <| chalL (3 + X + 64) (s.ch 3) fun nu => send 64 fun m =>
  resid ((AV.sum np fun i => nu ^ i • M sw (k + 22) (dK a) i) + AV.c (∑ c ∈ range 32, eqT (xc r.1) c * dK m c)) <| chalL (X + 64 * 32) (s.chv 0 32) fun sg =>
  .ret ((fun p => ∑ j, sg j * ((∑ k ∈ range np, (nu ^ k) ^ 2 ^ (j : ℕ) * (P k).w j (p.drop 6)) * tenE j (eqP (xg r.1)) (p.take 6)), ∑ j, sg j * ∑ c ∈ range 32, TF c * dK m c ^ 2 ^ (j : ℕ)), [])
/-- output: the 8 coins, the weight on the column variables, value, pin values -/
def mfoldX (L : LvX K Cell S) (cb : Cell → Option K) (k : ℕ) (P : Pd K) (A : Ev K) (v : K) (rs : ℕ → Val K) : IP Msg Cell (List K × Ev K × K × (ℕ → K)) :=
  (roundsL L.lf L.fch (fun i => if i = 0 then 4 else 4 + 2 * L.np) (fun z (s : Val K × (ℕ → K)) m r => (fun d => quad (s.1 d) (pm L.nv sw (k + 2 * z.length) (dK m) d 0) (pm L.nv sw (k + 2 * z.length) (dK m) d 1) r,
    fun p => s.2 p + (r - (P.eta p).getD z.length 0) * (if z = [] then P.de p else dK m (2 + p)))) 7 [] (fun _ => v, P.al)).bind fun a => chalL (2 + X + 64) cb fun be => send (4 + 2 * L.np) fun m => chalL L.lf L.fch fun z =>
  .ret (a.1 ++ [z], fun r => A (a.1 ++ r) + z * (comb be a.2.1 3 rs (eqT r) + comb be a.2.1 3 rs 0 - A (a.1 ++ r)), quad (comb be a.2.1 3 rs 0) (dK m 0) (dK m 1) z,
    fun p => a.2.2 p + (z - (P.eta p).getD 7 0) * dK m (2 + p))
namespace Mk
variable {P : Slot K} {A : Clms K} (Z : Mk K Cell P A) (ns : ℕ → ℕ) (e : PlE K) (g : SlotE K) (w1 : List K → ℕ → Ev K) (lb nv : ℕ) (xg xc : List K → List K) (TF : ℕ → K)
def preX : IP Msg Cell ((List K × Ev K × AV K P.n) × List (AV K P.n)) :=
  chalL (4 + X + 64 * A.kv) Z.c0 fun c => send 2 fun V => (mqX dK s X Z.sw (Z.k1 + 1) (A.off 8) (M Z.sw Z.k1 (dK V) 0)).bind fun a => chalL (5 + X + 64 * (P.n + 1)) Z.c1 fun k => send (2 * (A.nf + 2 + Z.rl.length)) fun f =>
  let M' := M Z.sw Z.k2 (dK f); let p := fun c => pv Z.sw Z.sp Z.k2 (dK f) (Z.fl c).1 (Z.fl c).2
  chalL (A.gbe + X + 64) (s.ch A.gbe) fun be => .ret ((List.ofFn k.1, fun r => ∑ m ∈ range (A.nf + 1), be ^ (m + 1) * g.kt (List.ofFn c.1) a.1 m r, (AV.sum (A.nf + 1) fun m => be ^ (m + 1) • M' m) + M' (A.nf + 1)),
    (Z.rl.map fun t => M' t.1 + mul Z.sw Z.sp Z.k2 (dK f) t.2.1 t.2.2) ++ [a.2 + k.2 • M Z.sw Z.k1 (dK V) 0 + ((AV.sum (2 ^ A.kv) fun i => eqT (List.ofFn c.1) i • Z.zc i a.1 • (p i).1) + k.2 • M' A.nf + k.2 ^ 2 • M' (A.nf + 1))])
def midX : IP Msg Cell ((Ev K × K) × List (AV K nv)) :=
  chalL (5 + X + 64 * (Z.ni + 13)) Z.top fun t => (mlayersX dK s X Z.sw Z.sp Z.ni ns e Z.kl 3 (List.ofFn t) (c 0)).bind fun l => (Z.preX dK s X g).bind fun a => send 8 fun u =>
  check ((l.2 ++ a.2).length + 4 ≤ Z.nr) <| chalL lb Z.cb fun b =>
  let r := (l.2 ++ a.2).length; let F := (AV.sum (r + 4) fun i => b ^ (i + 1) • if i < r then (l.2 ++ a.2).getD i (c 0) else (l.1 (i - r)).2) + a.1.2.2
  bindR (mtailX dK s X Z.sq P.n P.no g 4 a.1.1 (fun p => a.1.2.1 p + (F.1 (eqT p) + F.1 0)) (c (F.1 0) + AV.sum (r + 4) fun i => b ^ (i + 1) • if i < r then c 0 else M Z.sq 0 (dK u) (i - r))) fun y =>
  mbatchX dK s X Z.sq xg xc TF Z.k3 6 (fun i => if i = 0 then y.2 else if i = 1 then c 0 else M Z.sq 0 (dK u) (i - 2))
    fun i => if i = 0 then y.1.1 else if i = 1 then ⟨0, fun _ => 0, w1 y.1.2, fun _ => 0⟩ else (l.1 (i - 2)).1
/-- The masked verifier after the key -/
def VX (g : S → SlotE K) (L0 L1 : LvX K Cell S) (Lr : List (LvX K Cell S)) : IOP Msg Cell S (S × List (List K) × (ℕ → K)) :=
  L0.comX dK fun D => .commit 1 <| .read 1 0 fun x => .send 28 fun _ => ((Z.midX dK s X ns e (g x) w1 lb L0.nv xg xc TF).bind fun b => check (b.2.length ≤ 3) (.ret b)).andThen fun b =>
    ((mfoldX dK X Z.sq L0 Z.cb2 Z.k4 D b.1.1 b.1.2 fun i => (b.2.getD i (c 0)).1).andThen fun a => L1.comX dK fun D' => L0.qryX 0 D a.1 (fun r => a.2.1 (r.drop 8)) a.2.2.1 a.2.2.2 fun A v =>
      (opnX dK s X Lr L1 2 3 D' A v).bind fun o => .ret (a.1 :: o.1, o.2)).bind fun o => .ret (x, o)
end Mk
variable [Fintype Cell] {dK s X sw sp} {R : α → β → Prop}
def RR (R : α → β → Prop) (a : α × List V) (b : β × List V) : Prop := R a.1 b.1 ∧ a.2 = b.2
theorem sim_resid {r r' : V} {k : IP Msg Cell (α × List V)} {k'} (e : r = r') (h : Sim (RR R) k k') : Sim (RR R) (resid r k) (resid r' k') := h.bind fun _ _ y => sim_ret ⟨y.1, by rw [e, y.2]⟩
theorem Sim.bindR {R' : γ → δ → Prop} {p : IP Msg Cell (α × List V)} {q f g} (t : Sim (RR R) p q) (h : ∀ a b, R a b → Sim (RR R') (f a) (g b)) : Sim (RR R') (bindR p f) (bindR q g) :=
  t.bind fun _ _ x => (h _ _ x.1).bind fun _ _ y => sim_ret ⟨y.1, by rw [x.2, y.2]⟩
theorem sim_inv {lab a len} {π : Cell → Option K} {st st' : List K → σ → Msg → K → σ} (e : st = st') (I : σ → Prop) (h : ∀ rs s m r, I s → I (st rs s m r)) :
    ∀ n rs s, I s → Sim (fun a b => a = b ∧ a.1.length = rs.length + n ∧ I a.2) (roundsL lab π len st n rs s) (rounds π a st' n rs s)
  | 0, _, _, i => sim_ret ⟨rfl, rfl, i⟩
  | n + 1, rs, s, i => sim_send fun m => sim_chal fun r => by subst e; simpa [add_assoc, add_comm 1] using sim_inv rfl I h n (rs ++ [r]) _ (h rs s m r i)
theorem cf_ext {F : Val K} (h : Aff n F) : Ext n (fun r => F (eqT r) + F 0) (cf F) := fun r l => by
  rw [mle_eq, l, ip_comm]; linear_combination h (eqT r) + F 0 * two0 (K := K)
theorem cfx (F : AV K n) (r) (l : r.length = n) : F.1 (eqT r) + F.1 0 = mle r (cf F.1) := cf_ext F.2 r l
theorem mlayersX_sim {e : PlE K} {Y : Sys K} {ni fi nJ kl} (he : e.Exact Y ni fi nJ) (l) : ∀ x (v : AV K n),
    Sim (RR fun a b => ∀ j, (a j).1.Rep nJ 0 (b j).1.U (b j).1.w 0 ∧ (a j).2 = (b j).2) (mlayersX dK s X sw sp ni Y.ns e kl l x v) (Y.mlayers dK s sw sp ni fi kl l x v) := by
  have f : ∀ k l x (v : AV K n), Sim (RR fun a b => a.1.2.1.length = 13 ∧ a.1.1.length = ni ∧ b = (⟨0, a.1.1, Sys.tp (Y.w l) a.1.2.2 a.1.2.1,
      fun x => Sys.tp (Y.t l) a.1.2.2 a.1.2.1 x + a.1.2.2 ^ 3 * if Y.out x then eqT a.1.2.1 x else 0, 0⟩, a.2)) (mfrontX dK s X sw sp ni e k l x v) (Y.mfront dK s sw sp ni fi k l x v) := fun k l x v => by
    unfold mfrontX Sys.mfront
    exact sim_rounds fun a x => sim_send fun _ => sim_resid rfl (sim_chal fun _ => sim_ret ⟨⟨by simp [x], by simp [x], by simp only; rw [he.c _ _ _ _ (by simp [x]) (by simp [x])]⟩, rfl⟩)
  have g : ∀ k l a (v : AV K n) UW, a.2.1.length = 13 → a.1.length = ni → Sim (RR fun a b => a.1.Rep nJ 0 b.1.U b.1.w 0 ∧ a.2 = b.2) (mslotX dK s X sw Y.ns e k l a v)
      (Y.mslot dK s sw ni fi k l ⟨0, a.1, Sys.tp (Y.w l) a.2.2 a.2.1, UW, 0⟩ v) := fun k l a v _ h h' => by
    unfold mslotX Sys.mslot mqX mq
    exact sim_rounds fun b hb => sim_ret ⟨⟨⟨rfl, fun r hr => by simp only; rw [he.U _ _ _ h _ (by simp [hb, hr]), mle, mle, folds_append], fun j => he.w _ _ _ j h' hb, fun r _ => by simp [mle_eq, ip]⟩, rfl⟩, rfl⟩
  induction l with
  | zero => intro x v; rw [mlayersX, Sys.mlayers]; refine (f _ 0 x v).bindR ?_; rintro a _ ⟨x, y, rfl⟩; exact (g _ _ _ _ _ x y).bindR fun _ _ z => sim_ret ⟨fun _ => z, rfl⟩
  | succ l ih =>
    intro x v; rw [mlayersX, Sys.mlayers]; refine (f _ _ x v).bindR ?_; rintro a _ ⟨x, y, rfl⟩
    unfold mqX mq
    exact sim_send fun m => sim_rounds fun q hq => sim_send fun b => sim_resid (by rw [he.W _ _ _ x _ hq]) ((g _ _ _ _ _ x y).bindR fun _ _ z => (ih _ _).bindR fun _ _ w => sim_ret ⟨fun j => by
      dsimp only; split_ifs; exacts [z, w j], rfl⟩)
theorem mbatchX_sim {sp : Split K} (hx : ∀ r, r.length = 11 → (sp.xg r).length = 6) {TF k n nJ nv} {CL : ℕ → AV K nv} {P : ℕ → ClX K} {P' : ℕ → Pair K}
    (h : ∀ k, (P k).Rep nJ 0 (P' k).U (P' k).w (P' k).pb ∧ (P' k).c = k) : Sim (RR fun a b => Ext (6 + nJ) a.1 b.1 ∧ a.2 = b.2) (mbatchX dK s X sw sp.xg sp.xc TF k n CL P) (mbatch dK s sw sp TF k n CL P') := by
    unfold mbatchX mbatch mqX mq
    refine sim_chal fun mu => sim_rounds fun r hr => sim_send fun _ => sim_resid (by simp only [(h _).2, (h _).1.2.1 _ hr, (h _).1.2.2.2 _ hr])
      (sim_chal fun nu => sim_send fun _ => sim_resid rfl (sim_chal fun sg => sim_ret ⟨⟨fun p hp => ?_, rfl⟩, rfl⟩))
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
theorem Mk.vx_sim {P : Slot K} {A : Clms K} {Z : Mk K Cell P A} {N : Core K Msg Cell S} {dX e w1 lb ε} {g : S → SlotE K} (ln : P.ln = 0) (he : e.Exact N.Y Z.ni Z.fi N.nJ)
    (hg : ∀ x, (g x).Exact P (dX x) N.nJ ∧ (g x).ExactA A P.n) (hw : ∀ r j, r.length = P.no → Ext N.nJ (w1 r j) fun J => Z.w1 r J ^ 2 ^ j) (hx : ∀ r, r.length = 11 → (N.sp.xg r).length = 6)
    {L0 L1 : LvX K Cell S} {Lr} (e0 : N.L0 = L0.toLv) (R8 : L0.R = 8 ∧ 7 + L0.nv = 6 + N.nJ) (hL : ∀ L ∈ L0 :: L1 :: Lr, L.Exact) (ch : Chain ε L0.toLv ((L1 :: Lr).map (·.toLv))) :
    OSim (Z.VX N.dK N.s X N.Y.ns e w1 lb N.sp.xg N.sp.xc N.TF g L0 L1 Lr) (Z.V N dX L1.toLv (Lr.map (·.toLv))) := by
  obtain ⟨dK, s, _, sp, TF, _, Y, _, _, _, nJ, _, _⟩ := N
  subst e0; unfold Mk.VX Mk.V mopn
  refine LvX.com_sim (hL L0 (by simp)) fun D hD => osim_stmt fun x => osim_skip (Sim.andThen (R := RR fun a b => Ext (6 + nJ) a.1 b.1 ∧ a.2 = b.2)
    (Sim.bind (R := RR fun a b => Ext (6 + nJ) a.1 b.1 ∧ a.2 = b.2) ?_ fun a b y => sim_check (y.2 ▸ id) fun _ => sim_ret y) fun a b y => OSim.bind (Sim.andThen (R := fun a b => a.1.length = 8 ∧ Ext L0.nv a.2.1 b.2.1 ∧ a.1 = b.1 ∧ a.2.2 = b.2.2) ?_ ?_) _)
  · unfold Mk.midX Mk.mid
    refine sim_chal fun t => (mlayersX_sim he 3 _ _).bind fun l l' y => Sim.bind (R := RR fun a b => a.1.length = P.n ∧ a.1 = b.1 ∧ Ext P.n a.2.1 b.2.1 ∧ a.2.2 = b.2.2) ?_ fun a a' z => sim_send fun u => ?_
    · unfold Mk.preX Mk.pre mqX mq
      exact sim_chal fun _ => sim_send fun _ => sim_rounds fun a ha => sim_chal fun _ => sim_send fun _ => sim_chal fun _ => sim_ret ⟨⟨by simp, rfl, fun r h => by
        dsimp only; rw [mle, folds_sum]; exact sum_congr rfl fun m _ => by rw [(hg x).2.kt _ _ m (by simp) ha r h, mle], rfl⟩, rfl⟩
    simp only [← y.2, ← z.2, ← z.1.2.1, ← z.1.2.2.2, ← fun j => (y.1 j).2]
    refine sim_check id fun _ => sim_chal fun b => Sim.bindR (R := fun a b => a.1.1.Rep nJ 0 b.1.1.U b.1.1.w b.1.1.pb ∧ a.1.2.length = P.no ∧ a.1.2 = b.1.2 ∧ a.2 = b.2) ?_ fun t t' w => ?_
    · unfold mtailX Slot.mtail mqX mq
      exact sim_rounds fun r hr => sim_send fun _ => sim_resid (by rw [(hg x).1.om _ z.1.1 _ hr, mle.eq_1 r.1 fun p => _ + _, mle_add, ← mle, ← mle, ← z.1.2.2.1 _ hr, ← cfx _ _ hr])
        (sim_chal fun _ => sim_rounds fun _ hc => sim_ret ⟨⟨⟨rfl, (hg x).1.F _ _ _ (by simp) hr hc, fun j => (hg x).1.w _ _ j hc ln.symm, (hg x).1.pb _ _ hc ln.symm⟩, hc, rfl, rfl⟩, rfl⟩)
    · rw [← w.2.2.1, ← w.2.2.2]
      refine mbatchX_sim hx fun k => ?_
      split_ifs; exacts [⟨w.1, rfl⟩, ⟨⟨rfl, fun r _ => by simp [mle_eq, ip], fun j => hw _ j w.2.1, fun r _ => by simp [mle_eq, ip]⟩, rfl⟩, ⟨(y.1 _).1, rfl⟩]
  · unfold mfoldX mfold; rw [← y.2, ← y.1.2]
    refine (sim_inv (by congr!) (fun s => Aff L0.nv s.1) (fun _ _ _ r i => i.quad (Aff.pm _ _ _ _ _) (Aff.pm _ _ _ _ _) r) 7 [] _ (Aff.const _ _)).bind ?_
    rintro t _ ⟨rfl, l, i⟩
    refine sim_chal fun be => sim_send fun _ => sim_chal fun z => sim_ret ⟨by simp [l], fun r hr => ?_, rfl, rfl⟩
    have := cf_ext ((Aff.sum (range 3) fun j => (a.2.getD j (c 0)).2.cmul (be ^ (j + 1))).add i) r hr
    simp only [CharTwo.sub_eq_add, y.1.1 (t.1 ++ r) (by have := R8.2; simp [l, hr]; omega), mle, mle_add, folds_append]
    exact congrArg _ (((mle_cmul r z _).trans (congrArg _ ((mle_add _ _ _).trans (congrArg (· + _) this.symm)))).symm)
  · rintro ⟨z, B, v⟩ ⟨_, B', _⟩ ⟨l, eB, rfl, rfl⟩
    have fo : ∀ z : List K, z.length = 8 → folds z (fun i => B' (i / 2 ^ 8)) = B' := fun z l => funext fun i => by
      have := mle_cmul z (B' i) fun _ => 1
      rw [mle_one, mul_one, mle_eq, ip] at this
      rw [folds_eq, ← this]; exact sum_congr rfl fun j m => by rw [l] at m ⊢; have := mem_range.mp m; congr 2; omega
    refine LvX.com_sim (hL L1 (by simp)) fun D' hD' => ?_
    have := LvX.qry_sim (l := 0) (v := v.1) (al := v.2) (A := fun r => B (r.drop 8)) (A' := fun i => B' (i / 2 ^ 8)) (hL L0 (by simp)) hD (l.trans R8.1.symm) (fun r hr => by
      rw [R8.1] at hr; rw [mle, ← List.take_append_drop 8 r, folds_append, fo _ (by simp; omega), List.take_append_drop]; exact eB _ (by simp; omega))
      fun A A' v e => (opn_sim (dK := dK) (s := s) (X := X) Lr L1 (fun a m => hL a (List.mem_cons_of_mem _ m)) ch.2.2.2 (l := 2) (n := 3) (v := v) hD' (ch.2.1 ▸ e)).bind fun o => .ret (z :: o.1, o.2)
    rwa [fo _ l] at this
#print axioms Mk.vx_sim
end TowerProofs
