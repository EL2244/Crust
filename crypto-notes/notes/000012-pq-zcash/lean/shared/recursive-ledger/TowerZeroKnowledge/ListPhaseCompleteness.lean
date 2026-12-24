import TowerZeroKnowledge.MaskedTopWitnessHiding
import TowerProofs.MaskedTopListPhase
/-! The masked top with any list phase (MkG; the top with the lift is one instance): prover and perfect completeness up to the eighth fold. -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace TowerProofs
open PT AV
open MkT (O2 d1)
variable {K Msg Cell S A α β : Type} [Field K] [Fintype K] [CharP K 2] [Fintype Cell]
theorem PT.Fq.all {enc : List K → Msg} {g : A → K} {φ : ℕ → β → α → Prop} {ψ n} {p : PT A Cell β} {V} (s : Fq enc g ψ p V) : (∀ j < n, Fq enc g (φ j) p V) → Fq enc g (fun b a => ∀ j < n, φ j b a) p V := by
  induction s with
  | ret _ => exact fun t => .ret fun j l => by cases t j l; assumption
  | abort => exact fun _ => .abort
  | send _ ih => exact fun t => .send (ih fun j l => by cases t j l; assumption)
  | coin _ ih => exact fun t => .coin fun y => ih y fun j l => by cases t j l with | coin u => exact u y
/-- all pad numbers lie in L -/
def TagP (L : List ℕ) (φ : α → Prop) : QT K Cell α → Prop
  | .ret a => φ a
  | .abort => True
  | .send m k => (∀ i ∈ m.filterMap (·.1), i ∈ L) ∧ TagP L φ k
  | .coin k => ∀ y, TagP L φ (k y)
variable {L : List ℕ} {s : Src K Cell}
theorem TagP.bind {φ : α → Prop} {ψ : β → Prop} {p : QT K Cell α} {f} (a : TagP L φ p) (b : ∀ x, φ x → TagP L ψ (f x)) : TagP L ψ (p.bind f) := by
  induction p with
  | ret x => exact b x a
  | abort => trivial
  | send _ _ ih => exact ⟨a.1, ih a.2⟩
  | coin _ ih => exact fun y => ih y (a y)
theorem TagP.chal {C} {φ : α → Prop} {π : Cell → Option C} {k : C → QT K Cell α} (a : ∀ c, TagP L φ (k c)) : TagP L φ (chal π k) := ⟨by simp, fun y => by beta_reduce; cases π y; exacts [trivial, a _]⟩
theorem TagP.pd {φ : α → Prop} {k w t} {q : QT K Cell α} (a : List.range' k w ⊆ L) (b : TagP L φ q) : TagP L φ (.send (pdw k w t ++ []) q) := ⟨(TS.pdEq (E1 := True) (E2 := True) (t := t) fun _ => rfl).2.1 ▸ a, b⟩
theorem rT_tg {π : Cell → Option K} {D w ix k N T} (a : List.range' k (w * N) ⊆ L) : TagP L (·.length = N) (rT π D w ix k N T fun _ => []) := by
  suffices ∀ m rs, rs.length + m = N → TagP L (·.length = N) (rq π _ m rs) from this N [] (by simp)
  intro m; induction m with
  | zero => exact fun _ e => e
  | succ m ih => exact fun rs e => .pd (fun i l => a (by have := Nat.mul_le_mul_left w (show rs.length + 1 ≤ N by omega); simp [List.mem_range'_1, mul_add] at *; omega)) (.chal fun _ => ih _ (by simp; omega))
theorem qtree_tg {kt kp F} : ∀ k c, tT kt kp k c.length ⊆ L → TagP L (fun _ => True) (qtree s kt kp F k c)
  | 0, _, _ => trivial
  | k + 1, c, a => by
    simp only [tT, List.append_subset] at a
    exact (rT_tg a.1).bind fun r l => .pd a.2.1 (.chal fun _ => qtree_tg k _ (by simpa [l] using a.2.2))
theorem qlayers_tg {Y : Sys K} {ni fi nJ W kl} : ∀ l c, Y.tL ni kl l ⊆ L → TagP L (fun _ => True) (Y.qlayers s ni fi nJ W kl l c) := by
  have f : ∀ k l c, Sys.tF ni k ⊆ L → TagP L (fun _ => True) (Y.qfront s ni fi nJ W k l c) := fun _ _ _ a => by
    simp only [Sys.tF, List.append_subset] at a; exact (rT_tg a.1).bind fun _ _ => .pd a.2.1 (.chal fun _ => trivial)
  have g : ∀ k l c, List.range' k (2 * Y.ns l) ⊆ L → TagP L (fun _ => True) (Y.qslot s ni fi nJ W k l c) := fun _ _ _ a => (rT_tg a).bind fun _ _ => trivial
  intro l; induction l with
  | zero => intro _ a; simp only [Sys.tL, List.append_subset] at a; rw [Sys.qlayers]; exact (f _ _ _ a.1).bind fun _ _ => (g _ _ _ a.2.1).bind fun _ _ => trivial
  | succ l ih =>
    intro _ a; simp only [Sys.tL, List.append_subset] at a; rw [Sys.qlayers]
    exact (f _ _ _ a.1).bind fun _ _ => .pd a.2.1 ((rT_tg a.2.2.1).bind fun _ _ => .pd a.2.2.2.1 ((g _ _ _ a.2.2.2.2.1).bind fun _ _ => (ih _ a.2.2.2.2.2.1).bind fun _ _ => trivial))
theorem PT.Fq.congr {enc : List K → Msg} {e e' : ℕ → K} {ψ : β → α → Prop} {φ} {p : QT K Cell β} {V} (h : ∀ i ∈ L, e i = e' i) (s : Fq enc (ap e) ψ p V) : TagP L φ p → Fq enc (ap e') ψ p V := by
  induction s with
  | ret z => exact fun _ => .ret z
  | abort => exact fun _ => .abort
  | send _ ih => exact fun t => .send (List.map_congr_left (f := ap e) (g := ap e') (fun x m => by
      obtain ⟨_ | i, _⟩ := x; exacts [rfl, congrArg _ (h i (t.1 i (List.mem_filterMap.mpr ⟨_, m, rfl⟩)))]) ▸ ih t.2)
  | coin _ ih => exact fun t => .coin fun y => ih y (t y)
namespace Slot
variable (s) (P : Slot K) (x : T3 K) (nJ : ℕ) (W : T2 K) (T0 : List K → Prop)
noncomputable def qpostG (t : ℕ) (b : ℕ → K) (m : ℕ → Cm K) : QT K Cell ((Cl2 K × List K) × List K × List K) :=
  (rT (s.ch 2) 3 3 ([0, 2, 3].getD · 0) 4 P.ln (fun i rs => ∑ k ∈ range t, b k * ∑ j ∈ range (2 ^ i), folds rs (eqT (m k).c) j * (P.Rg (m k).o (fun k p => folds rs (fun j => P.val (P.env x nJ W j) k p) j) +
    ip P.n (m k).κ fun p => folds rs (fun j => P.val (P.env x nJ W j) 3 p) j)) fun _ => []).bind fun r =>
  P.qtail s x nJ W T0 (4 + 3 * P.ln) (fun p => ∑ k ∈ range t, b k * mle r (eqT (m k).c) * (m k).o p) r fun p => ∑ k ∈ range t, b k * mle r (eqT (m k).c) * (m k).κ p
variable {s P x nJ W T0}
theorem qpostG_fr {enc : List K → Msg} {dK} (hd : ∀ m, dK (enc m) = (m.getD · 0)) {n sw d t b m} {v : AV K n} (h : v.1 d = ∑ k ∈ range t, b k * P.tru (fun j => P.val (P.env x nJ W j)) (m k)) :
    FR enc sw d (fun b a => a.1 = b.1 ∧ a.2.1 d = ip 11 b.1.1.U fun u => Sf nJ W b.1.1.w u + b.1.1.pb u) (P.qpostG s x nJ W T0 t b m) (P.mpostG dK s sw x t b m v) := by
  have dg : ∀ (o : ℕ → K) (F : ℕ → ℕ → ℕ → K) j, Deg 2 fun r => P.Rg o fun k p => fold r (F k p) j := fun o F j => Deg.sum _ fun _ _ => Deg.cmul _ (((fold_deg _ _).mul (fold_deg _ _)).add ((fold_deg _ _).le (by norm_num)))
  refine Fq.bind (cub_fq hd _ (fun k rs => ⟨?_, ?_⟩) _ _ (by exact h)) ?_
  · simp only [folds_snoc]
    exact Deg.sum _ fun _ _ => Deg.cmul _ (Deg.sum _ fun y _ => (fold_deg _ y).mul ((dg _ _ _).add (Deg.sum _ fun _ _ => Deg.cmul _ ((fold_deg _ _).le (by norm_num)))))
  · simp only [folds_snoc, fold_zero, fold_one, sum_pow k, sum_add_distrib (s := range (2 ^ k)), mul_add (b _), sum_add_distrib (s := range t)]
  rintro _ ⟨r, w⟩ ⟨rfl, l, y⟩
  refine qtail_fr hd (by simpa using l) (y.trans (Eq.symm ?_))
  simp only [pow_zero, sum_range_one, Rg, ← val_mle, mle, ip, mul_sum, sum_mul, ← sum_add_distrib]
  exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)
theorem qpostG_sy {W' t b κ κ'} : Sy (P.qpostG s x nJ W T0 t b κ) (P.qpostG s x nJ W' T0 t b κ') fun u v a c =>
    (a = c ∧ T0 a.2.1 ∧ a.2.1.length = P.n ∧ a.2.2.length = P.ln ∧ ∀ J, (∀ j c, P.pl j c ≠ some J) → a.1.1.w J = 0) ∧ TS (List.range' 4 (3 * P.ln + (3 * P.n + (2 + 2 * P.no)))) (P.env x nJ W = P.env x nJ W' ∧ κ = κ')
      (∀ i < 2, mle a.2.1 (P.val (P.fenv x nJ W a.2.2) i) = mle a.2.1 (P.val (P.fenv x nJ W' a.2.2) i)) u v := by
  have f : P.env x nJ W = P.env x nJ W' ∧ κ = κ' → P.fenv x nJ W = P.fenv x nJ W' := fun e => by unfold fenv; rw [e.1]
  refine Sy.bind (rT_sy0 (E1 := P.env x nJ W = P.env x nJ W' ∧ κ = κ') fun e => by simp only [e]) ?_
  rintro _ _ rp _ _ ⟨rfl, l, t⟩
  refine Sy.bind (rT_sy0 (E1 := P.env x nJ W = P.env x nJ W' ∧ κ = κ') fun e => by simp only [f e, e]) ?_
  rintro _ _ r _ _ ⟨rfl, l', t'⟩
  refine .check fun g => .send (by simp [pdw, clw]) (.chal fun _ => Sy.bind (rT_sy0 (E1 := P.env x nJ W = P.env x nJ W' ∧ κ = κ') fun e => by simp only [f e]) ?_)
  rintro _ _ c _ _ ⟨rfl, -, u⟩
  refine .ret ⟨⟨rfl, g, l', l, fun J h => push_nil fun _ => h _ _⟩, ?_⟩
  rw [← List.range'_append_1, ← List.range'_append_1, ← List.range'_append_1, show 4 + 3 * P.ln + 3 * P.n - 2 + 2 = 4 + 3 * P.ln + 3 * P.n by omega, List.append_nil, List.append_nil]
  exact (t.mono id).app ((t'.mono id).app (((TS.clw id).app (TS.pdw fun e => by simp only [f e])).app (u.mono id)))
end Slot
/-- a prover of the list phase: its words on the slot values, its pad numbers, its residuals, what it reads -/
structure Pre (K Cell : Type) where
  q : (ℕ → T2 K) → QT K Cell (ℕ → Cm K)
  I : List ℕ
  r : ℕ
  E : (ℕ → T2 K) → (ℕ → T2 K) → Prop
namespace MkG
variable {P : Slot K} (Z : MkG K Cell P) (N : Core K Msg Cell S) (dX : S → T3 K) (pre : S → IP Msg Cell ((ℕ → Cm K × AV K P.n) × List (AV K P.n))) (Rel : S → (ℕ → T2 K) → Prop) (Y : Pre K Cell) (x : S)
abbrev O1 (K : Type) := (ℕ → Claim K) × (ℕ → Cm K)
abbrev B1 (K : Type) [Field K] (n : ℕ) := ((ℕ → Claim K × AV K n) × List (AV K n)) × ((ℕ → Cm K × AV K n) × List (AV K n))
noncomputable def V1 : IP Msg Cell (B1 K P.n) := (IP.chal Z.top fun t => N.Y.mlayers N.dK N.s Z.sw Z.sp Z.ni Z.fi Z.kl 3 (List.ofFn t) (c 0)).bind fun l => (pre x).bind fun t => .ret (l, t)
noncomputable def FF (o : B1 K P.n) (be : K) : AV K P.n := let r := (o.1.2 ++ o.2.2).length
  AV.sum (r + 4 + Z.nc) fun i => be ^ (i + 1) • if i < r then (o.1.2 ++ o.2.2).getD i (c 0) else if i < r + 4 then (o.1.1 (i - r)).2 else (o.2.1 (i - (r + 4))).2
/-- mid, the test on residuals, seven folds, the coin β_2; output: coins, weight, value with its dual, pin values -/
noncomputable def V7 (D : Pd K) : IP Msg Cell (List K × (ℕ → K) × Val K × (ℕ → K)) := ((Z.mid N dX pre x).bind fun b => IP.check (b.2.length ≤ 3) (.ret b)).bind fun b =>
  (IP.rounds N.L0.fch 0 (fun z (s : Val K × (ℕ → K)) m r => (fun d => quad (s.1 d) (pm N.L0.nv Z.sq (Z.k4 + 2 * z.length) (N.dK m) d 0) (pm N.L0.nv Z.sq (Z.k4 + 2 * z.length) (N.dK m) d 1) r,
    fun p => s.2 p + (r - (D.eta p).getD z.length 0) * (if z = [] then D.de p else N.dK m (2 + p)))) 7 [] (fun _ => b.1.2, D.al)).bind fun a => IP.chal Z.cb2 fun be =>
  .ret (a.1, folds a.1 b.1.1, comb be a.2.1 3 fun i => (b.2.getD i (c 0)).1, a.2.2)
/-- V7 and one more round are the part of MkG.V between the pins and the second commitment -/
theorem V7_eq (D : Pd K) : (((Z.mid N dX pre x).bind fun b => IP.check (b.2.length ≤ 3) (.ret b)).bind fun b => mfold N.dK N.L0 Z.cb2 Z.sq Z.k4 D b.1.1 b.1.2 3 fun i => (b.2.getD i (c 0)).1) =
    (Z.V7 N dX pre x D).bind fun a => .send 0 fun m => IP.chal N.L0.fch fun z => .ret (a.1 ++ [z], fun i => a.2.1 i + z * (cf a.2.2.1 i - a.2.1 i), quad (a.2.2.1 0) (N.dK m 0) (N.dK m 1) z,
      fun p => a.2.2.2 p + (z - (D.eta p).getD 7 0) * N.dK m (2 + p)) := by
  simp only [V7, mfold, IP.assoc _ _ (fun a : List K × (ℕ → K) × Val K × (ℕ → K) => _), IP.chal_b, IP.bind]
variable (T0 : List K → Prop) (enc : List K → Msg) (f p : ℕ → K) (sl : List K → ℕ → K)
structure PreOK : Prop where
  fr : ∀ V ρ, (∀ q < 2 ^ P.n, P.Rg (Z.Mx q) (P.val ρ) = 0) → Rel x V → FR enc Z.sw (P.val ρ 3) (fun b a => ∀ k < Z.nc, (a k).1 = b k ∧ (a k).2.1 (P.val ρ 3) = P.tru V (b k)) (Y.q V) (pre x)
  rl : RL Y.r (pre x)
  tg : ∀ V L, Y.I ⊆ L → TagP L (fun _ => True) (Y.q V)
  sy : ∀ V V', Sy (Y.q V) (Y.q V') fun u v a b => a = b ∧ TS Y.I (Y.E V V') True u v
noncomputable def q1 (W : T2 K) : QT K Cell (O1 K) := (chal Z.top fun t => N.Y.qlayers N.s Z.ni Z.fi N.nJ W Z.kl 3 (List.ofFn t)).bind fun l => (Y.q fun j => P.val (P.env (dX x) N.nJ W j)).bind fun t => .ret (l, t)
noncomputable def q2 (o : O1 K) (κ : K → ℕ → K) : QT K Cell (O2 K) := (PT.send (pdw 0 4 (fun i => ip 11 (o.1 i).U (Sf N.nJ (N.bits f) (o.1 i).w)) ++ []) <| chal Z.c1 fun b =>
  (P.qpostG N.s (dX x) N.nJ (N.bits f) T0 (Z.nc + 1) (fun k => if k < Z.nc then b.1.1 ^ (7 + Y.r + 4 + k + 1) else 1)
    fun k => if k < Z.nc then o.2 k else ⟨List.ofFn b.2, fun p => ∑ q ∈ range (2 ^ P.n), eqT (List.ofFn b.1.2) q * Z.Mx q p, κ b.1.1⟩).bind fun g =>
  (qbatch N.s N.sp Z.k3 6 N.nJ (fun i => if i = 0 then ⟨i, g.1.1.U, g.1.1.w, g.1.1.pb⟩ else if i = 1 then ⟨i, 0, Z.w1 g.1.2, 0⟩ else ⟨i, (o.1 (i - 2)).U, (o.1 (i - 2)).w, 0⟩) fun i => N.cd (f i)).bind fun e => .ret (g.2, e)).bind fun e =>
  (rT N.L0.fch 2 2 (2 * ·) Z.k4 7 (fun m rs => ip (m + N.L0.nv) (folds rs e.2.1) (folds rs f)) fun rs => clw (if rs = [] then 0 else N.L0.np) (sl rs)).bind fun z => chal Z.cb2 fun _ => .ret (e.1, e.2, z)
noncomputable def P0 : PT K Cell (O2 K) := (join enc ((Z.q1 N dX Y x (N.bits f)).map (ap (pa P.n Z.sw (d1 (P := P) N dX x f)))) (Z.V1 N pre x)).bind fun o =>
  (Z.q2 N dX Y x T0 f sl o.1 fun be => cf (Z.FF o.2 be).1).map (ap (pa N.L0.nv Z.sq p))
def I1 : List ℕ := N.Y.tL Z.ni Z.kl 3 ++ (Y.I ++ [])
structure Hon : Prop where
  lay : (∀ y < 2 ^ (Z.ni + 13), Sys.fT Z.ni Z.fi (N.Y.low N.nJ (N.bits f) 4) y = 0) ∧ ∀ j ≤ 3, ∀ y < 2 ^ (Z.ni + 13), Sys.fT Z.ni Z.fi (N.Y.outs (N.Y.low N.nJ (N.bits f) j)) y = 0
  top : Z.Top dX Rel N.nJ (N.bits f) x
  eq : ∀ j < 2 ^ P.ln, ∀ i ∈ Z.I1 N Y, pa P.n Z.sw (P.val (P.env (dX x) N.nJ (N.bits f) j) 3) i = pa P.n Z.sw (d1 (P := P) N dX x f) i
  sym : ∀ i, f i = ∑ c ∈ range 32, N.TF c * N.cd (f i) c
variable {Z N dX pre Rel Y x T0 enc f p sl} {ε : ℝ} (h : Z.OK N pre Rel ε ∧ Z.PreOK pre Rel Y x enc) (hd : ∀ m, N.dK (enc m) = (m.getD · 0)) (hb : ∀ a c, Bit (N.cd a c)) (H : Z.Hon N dX Rel Y x f)
include h hd H
theorem q1_fq : Fq enc (ap (pa P.n Z.sw (d1 (P := P) N dX x f))) (fun b a => ∀ j < 2 ^ P.ln, let d := P.val (P.env (dX x) N.nJ (N.bits f) j) 3
    (a.1.2 ++ a.2.2).length = 7 + Y.r ∧ (∀ r ∈ a.1.2 ++ a.2.2, r.1 d = 0) ∧ (∀ j, (a.1.1 j).1 = b.1 j ∧ (a.1.1 j).2.1 d = ip 11 (b.1 j).U (Sf N.nJ (N.bits f) (b.1 j).w)) ∧
      ∀ k < Z.nc, (a.2.1 k).1 = b.2 k ∧ (a.2.1 k).2.1 d = P.tru (fun j => P.val (P.env (dX x) N.nJ (N.bits f) j)) (b.2 k)) (Z.q1 N dX Y x (N.bits f)) (Z.V1 N pre x) := by
  refine (fun t => Fq.all (t 0 (by positivity)) t) fun j m => ?_
  refine Fq.congr (φ := fun _ => True) (H.eq j m) ?_ (TagP.bind (.chal fun _ => qlayers_tg 3 _ (List.subset_append_left _ _)) fun _ _ => (h.2.tg _ _ (by simp [I1])).bind fun _ _ => trivial)
  refine Fq.bind (.chal fun t => Fq.safe (Sys.qlayers_fr hd (h.1.lf _ (H.top.1 j m)) 3 _ _ (by simp) ?_ H.lay.2) (mlayers_rl _ _ _)) fun l l' y =>
    Fq.bind (Fq.safe (h.2.fr _ _ (H.top.1 j m) H.top.2) h.2.rl) fun t t' z => .ret ⟨by simp [y.2, z.2], fun r m => (List.mem_append.mp m).elim (y.1.2 r) (z.1.2 r), y.1.1, z.1.1⟩
  rw [mle_eq, ip, List.length_ofFn]; exact (sum_eq_zero fun y m => by rw [H.lay.1 y (mem_range.mp m), mul_zero]).symm
include hb
theorem P0_fq (nr : 7 + Y.r + 4 + Z.nc ≤ Z.nr) (nv : 7 + N.L0.nv = 6 + N.nJ) (D) : Fq enc id (fun o a => a.1 = o.2.2 ∧ a.2.1 = folds o.2.2 o.2.1.1 ∧
    a.2.2.1 0 = ip N.L0.nv (folds o.2.2 o.2.1.1) (folds o.2.2 f) + ip N.L0.nv (cf a.2.2.1) p) (Z.P0 N dX pre Y x T0 enc f p sl) (Z.V7 N dX pre x D) := by
  have e : ∀ g : _ → IP Msg Cell (List K × (ℕ → K) × Val K × (ℕ → K)), (Z.mid N dX pre x).bind g = (Z.V1 N pre x).bind fun o => IP.bind (IP.send 8 fun u => IP.check ((o.1.2 ++ o.2.2).length + 4 + Z.nc ≤ Z.nr) <| IP.chal Z.c1 fun b =>
      let r := (o.1.2 ++ o.2.2).length
      bindR (P.mpostG N.dK N.s Z.sq (dX x) (Z.nc + 1) (fun k => if k < Z.nc then b.1.1 ^ (r + 4 + k + 1) else 1)
        (fun k => if k < Z.nc then (o.2.1 k).1 else ⟨List.ofFn b.2, fun p => ∑ q ∈ range (2 ^ P.n), eqT (List.ofFn b.1.2) q * Z.Mx q p, cf (Z.FF o b.1.1).1⟩)
        (c ((Z.FF o b.1.1).1 0) + AV.sum (r + 4 + Z.nc) fun i => b.1.1 ^ (i + 1) • if i < r then c 0 else if i < r + 4 then M Z.sq 0 (N.dK u) (i - r) else c 0)) fun g =>
      mbatch N.dK N.s Z.sq N.sp N.TF Z.k3 6 (fun i => if i = 0 then g.2 else if i = 1 then c 0 else M Z.sq 0 (N.dK u) (i - 2))
        fun i => if i = 0 then ⟨i, g.1.1.U, g.1.1.w, g.1.1.pb⟩ else if i = 1 then ⟨i, 0, Z.w1 g.1.2, 0⟩ else ⟨i, (o.1.1 (i - 2)).1.U, (o.1.1 (i - 2)).1.w, 0⟩) g := fun g => by
    simp only [mid, V1, IP.assoc, IP.chal_b]; rfl
  rw [V7, IP.assoc, e]
  refine (q1_fq h hd H).map.join.1.bind ?_
  rintro ⟨⟨l, t⟩, o⟩ _ ⟨rfl, al⟩
  dsimp only at al ⊢
  obtain ⟨r, -, cl, cm⟩ := al 0 (by positivity)
  refine Fq.map (Fq.bind (φ := fun b a => ZR p (fun b a => a.1 = b.2.1 ∧ a.2 = ip (6 + N.nJ) b.2.1 f) b a ∧ a.2.length = 1 + 2) (TaggedProvers.sendP hd fun u cu => ?_) ?_)
  · rw [IP.check, if_pos (by omega)]
    refine .chal fun b => Fq.safe ?_ (RL.bind (RL.any _ fun _ => RL.any _ fun _ _ => RL.resid (k := 0) (IP.safe_chal0 le_rfl fun _ => RL.any _ fun _ => rfl))
      fun _ => IP.safe_chal0 le_rfl fun _ => RL.any _ fun _ _ => RL.resid (IP.safe_chal0 le_rfl fun _ _ => RL.resid (k := 0) (IP.safe_chal0 le_rfl fun _ => rfl)))
    simp only [fun j => (cl j).1]
    rw [← r, show (fun k => if k < Z.nc then (o.2.1 k).1 else _) = fun k => if k < Z.nc then t k else _ from funext fun k => if_ctx_congr Iff.rfl (fun a => (cm k a).1) fun _ => rfl]
    refine FR.bind (Slot.qpostG_fr hd ?_) ?_
    · have o1 := sum_eq1 (List.ofFn b.2); rw [List.length_ofFn] at o1
      rw [sum_range_succ, sum_congr rfl fun i (m : i ∈ range Z.nc) => by rw [if_pos (mem_range.mp m), if_pos (mem_range.mp m)], if_neg (lt_irrefl _), if_neg (lt_irrefl _), one_mul, Slot.tru, add_v, c_v]
      generalize hB : ∑ i ∈ range Z.nc, b.1.1 ^ ((o.1.2 ++ o.2.2).length + 4 + i + 1) * P.tru _ (t i) = B
      generalize hA : Subtype.val (AV.sum _ _ : AV K N.L0.nv) p = A
      rw [sum_congr rfl (g := fun j => eqT (List.ofFn b.2) j * ((Z.FF o b.1.1).1 0 + A + B)) fun j m => congrArg _ ?_, ← sum_mul, o1]
      · linear_combination -B * two0 (K := K)
      obtain ⟨-, zr, cl, cm⟩ := al j (mem_range.mp m)
      have f1 := (Z.FF o b.1.1).2 (P.val (P.env (dX x) N.nJ (N.bits f) j) 3)
      have f2 : (Z.FF o b.1.1).1 (P.val (P.env (dX x) N.nJ (N.bits f) j) 3) + A = B := by
        rw [← hA, ← hB]; simp only [FF]; generalize o.1.2 ++ o.2.2 = rs at zr
        rw [sum_v, sum_v, ← sum_add_distrib, sum_range_add, sum_eq_zero fun i m => ?_, zero_add]
        · exact sum_congr rfl fun i m => by simp only [smul_v, if_neg (show ¬ rs.length + 4 + i < rs.length by omega), if_neg (show ¬ rs.length + 4 + i < rs.length + 4 by omega), c_v, Nat.add_sub_cancel_left, (cm i (mem_range.mp m)).2, mul_zero, add_zero]
        have := mem_range.mp m
        rw [smul_v, smul_v, ← mul_add]; refine mul_eq_zero_of_right _ ?_
        split_ifs with a
        · rw [c_v, add_zero, List.getD_eq_getElem _ _ a]; exact zr _ (List.getElem_mem _)
        · rw [M_v, cu _ (by omega), (cl _).2, CharTwo.add_self_eq_zero]
      rw [show P.Rg _ _ = 0 by
        refine Eq.trans ?_ (sum_eq_zero (s := range (2 ^ P.n)) fun q k => mul_eq_zero_of_right (eqT (List.ofFn b.1.2) q) (H.top.1 j (mem_range.mp m) q (mem_range.mp k)))
        simp only [Slot.Rg, sum_mul, mul_sum, mul_assoc]; exact sum_comm]
      linear_combination f2 - f1 - ((Z.FF o b.1.1).1 0 + A) * two0 (K := K)
    rintro g ⟨_, v⟩ ⟨rfl, y⟩
    have := qbatch_fr (s := N.s) (sw := Z.sq) (d := p) (nJ := N.nJ) hd (t := N.sp) (k := Z.k3) (np := 6) (CL := fun i => if i = 0 then v else if i = 1 then c 0 else M Z.sq 0 (N.dK u) (i - 2))
      (P := fun i => if i = 0 then ⟨i, g.1.1.U, g.1.1.w, g.1.1.pb⟩ else if i = 1 then ⟨i, 0, Z.w1 g.1.2, 0⟩ else ⟨i, (l (i - 2)).U, (l (i - 2)).w, 0⟩) (fun i => by split_ifs <;> rfl) (fun _ => hb _) H.sym fun i m => by
        split_ifs; exacts [y, by simp [ip], by rw [M_v, cu _ (by omega)]; simp only [Pi.zero_apply, add_zero]; rfl]
    exact Fq.left this
  rintro e ⟨⟨_, v⟩, rs⟩ ⟨⟨⟨rfl, y⟩, z⟩, w⟩
  rw [IP.check, if_pos w.le, IP.bind]
  refine Fq.bind (Fq.safe (ψ := fun a => Aff N.L0.nv a.2.1) (rT_fq hd (fun s : Val K × (ℕ → K) => s.1 p) (fun m rs s M r _ a b => ?_) (by rw [nv]; exact y)) ?_) ?_
  · dsimp only; rw [b 0 (by omega), b 1 (by omega), a, (ip_T _ _ _ m rs).2, ← q_step (ip_T _ _ _ m rs).1 r]; simp only [quad, two0, CharTwo.sub_eq_add, zero_mul, add_zero, mul_zero, mul_one]
  · generalize 7 = n
    suffices ∀ s : Val K × (ℕ → K), Aff N.L0.nv s.1 → ∀ rs, IP.Safe 0 (fun a => Aff N.L0.nv a.2.1) (IP.rounds _ _ _ n rs s) from this _ (Aff.const _ _) _
    induction n with
    | zero => exact fun _ a _ => a
    | succ n ih => exact fun _ a _ _ => IP.safe_chal0 le_rfl fun r => ih _ (a.quad (Aff.pm _ _ _ _ _) (Aff.pm _ _ _ _ _) r) _
  rintro _ a ⟨⟨rfl, -, u⟩, k⟩
  refine .chal fun be => .ret ⟨rfl, rfl, ?_⟩
  have := ((Aff.sum (range 3) fun i => (rs.getD i (c 0)).2.cmul (be ^ (i + 1))).add k) p
  have z0 : ∑ i ∈ range 3, be ^ (i + 1) * (rs.getD i (c 0)).1 p = 0 := sum_eq_zero fun i m => by rw [List.getD_eq_getElem _ _ (w ▸ mem_range.mp m), z _ (List.getElem_mem _), mul_zero]
  rw [zero_add] at u; unfold comb
  linear_combination u + z0 - this - ip N.L0.nv (cf fun d => ∑ i ∈ range 3, be ^ (i + 1) * (rs.getD i (c 0)).1 d + a.2.1 d) p * two0 (K := K)
end MkG
end TowerProofs
