import TowerZeroKnowledge.MaskedTopSameCoins
/-! The prover of the masked top up to the eighth fold; perfect completeness against MkT.mid and mfold. -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace TowerProofs
open PT AV
variable {K Msg Cell S A α β γ C : Type} [Field K] [Fintype K] [CharP K 2] [Fintype Cell]
theorem IP.assoc (p : IP Msg Cell α) (f : α → IP Msg Cell β) (g : β → IP Msg Cell γ) : (p.bind f).bind g = p.bind fun a => (f a).bind g := by induction p <;> simp_all [IP.bind]
theorem IP.chal_b (π : Cell → Option C) (k : C → IP Msg Cell α) (g : α → IP Msg Cell β) : (IP.chal π k).bind g = IP.chal π fun c => (k c).bind g := by
  simp only [IP.chal, IP.bind]; congr; funext _; congr; funext y; cases π y <;> rfl
theorem PT.Fq.safe {enc : List K → Msg} {g : A → K} {φ : β → α → Prop} {ψ} {p : PT A Cell β} {V} (s : Fq enc g φ p V) : IP.Safe 0 ψ V → Fq enc g (fun b a => φ b a ∧ ψ a) p V := by
  induction s with
  | ret h => exact fun z => .ret ⟨h, z⟩
  | abort => exact fun _ => .abort
  | send _ ih => exact fun z => .send (ih (z _))
  | coin _ ih => exact fun z => .coin fun y => ih y (by
      by_contra n; simp only [IP.Safe, zero_mul, Nat.cast_nonpos, card_eq_zero, filter_eq_empty_iff] at z; exact z (mem_univ y) n)
theorem PT.Fq.left {enc : List K → Msg} {g : A → K} {φ : γ → α → Prop} {k : β → γ} {p : PT A Cell β} {V} (s : Fq enc g (fun b => φ (k b)) p V) : Fq enc g φ (p.bind fun b => .ret (k b)) V := by
  induction s with
  | ret z => exact .ret z
  | abort => exact .abort
  | send _ ih => exact .send ih
  | coin _ ih => exact .coin ih
section Len
open IP
variable {dK : Msg → ℕ → K} {s : Src K Cell} {n : ℕ} {sw : ℕ → ℕ} {sp : ℕ → ℕ → ℕ} {V : Type}
def RL (k : ℕ) (p : IP Msg Cell (α × List V)) : Prop := Safe 0 (fun o => o.2.length = k) p
theorem RL.resid {k r} {p : IP Msg Cell (α × List V)} (h : RL k p) : RL (k + 1) (resid r p) := Safe.bind h fun _ e => congrArg (· + 1) e
theorem RL.bind {k j} {p : IP Msg Cell (α × List V)} {f : α → IP Msg Cell (β × List V)} (h : RL k p) (g : ∀ a, RL j (f a)) : RL (k + j) (bindR p f) :=
  Safe.bind h fun a e => Safe.bind (g a.1) fun _ e' => by simp [Safe, e, e']
theorem RL.any {k} (p : IP Msg Cell β) {f : β → IP Msg Cell (α × List V)} (g : ∀ a, RL k (f a)) : RL k (p.bind f) := (safe_true le_rfl _ fun _ => trivial).bind fun a _ => g a
theorem mlayers_rl {Y : Sys K} {ni fi kl} : ∀ l x (v : AV K n), RL (2 * l + 1) (Y.mlayers dK s sw sp ni fi kl l x v) := by
  have f : ∀ k l x (v : AV K n), RL 1 (Y.mfront dK s sw sp ni fi k l x v) := fun _ _ _ _ => .any _ fun _ _ => RL.resid (k := 0) (safe_chal0 le_rfl fun _ => rfl)
  have g : ∀ k l x (v : AV K n), RL 0 (Y.mslot dK s sw ni fi k l x v) := fun _ _ _ _ => .any _ fun _ => rfl
  intro l; induction l with
  | zero => intro _ _; rw [Sys.mlayers, show 2 * 0 + 1 = 1 + (0 + 0) by omega]; exact (f _ _ _ _).bind fun _ => (g _ _ _ _).bind (j := 0) fun _ => rfl
  | succ l ih =>
    intro _ _; rw [Sys.mlayers, show 2 * (l + 1) + 1 = 1 + (0 + (2 * l + 1 + 0) + 1) by omega]
    exact (f _ _ _ _).bind fun _ _ => RL.any _ fun _ _ => RL.resid ((g _ _ _ _).bind fun _ => (ih _ _).bind fun _ => rfl)
theorem mptree_rl {kt kp} : ∀ k x (v : AV K n), RL k (mptree dK s sw sp kt kp k x v)
  | 0, _, _ => rfl
  | k + 1, _, _ => .any _ fun _ _ => RL.resid (safe_chal0 le_rfl fun _ => mptree_rl k _ _)
end Len
namespace MkT
variable {P : Slot K} (Z : MkT K Cell P) (N : Core K Msg Cell S) (dX : S → T3 K) (dL : S → ℕ → K × K) (x : S)
abbrev O1 (K : Type) := (ℕ → Claim K) × (Fin 2 → K) × List K
abbrev B1 (K : Type) [Field K] (n : ℕ) := ((ℕ → Claim K × AV K n) × List (AV K n)) × (Fin 2 → K) × ((List K × AV K n) × List (AV K n))
noncomputable def V1 : IP Msg Cell (B1 K P.n) := (IP.chal Z.top fun t => N.Y.mlayers N.dK N.s Z.sw Z.sp Z.ni Z.fi Z.kl 3 (List.ofFn t) (c 0)).bind fun l => IP.chal Z.c0 fun f =>
  (mptree N.dK N.s Z.sw Z.sp Z.kt Z.kp (P.ln + Z.lb) [] (c (∏ i ∈ range (2 ^ (P.ln + Z.lb)), (f 0 + (dL x i).1 + f 1 * (dL x i).2)))).bind fun t => .ret (l, f, t)
noncomputable def FF (o : B1 K P.n) (be : K) : AV K P.n := let r := (o.1.2 ++ o.2.2.2).length
  AV.sum (r + 5) fun i => be ^ (i + 1) • if i < r then (o.1.2 ++ o.2.2.2).getD i (c 0) else if i < r + 4 then (o.1.1 (i - r)).2 else o.2.2.1.2 + c (o.2.1 0)
/-- mid, the test on residuals, seven folds, the coin β_2; output: coins, weight, value with its dual, pin values -/
noncomputable def V7 (D : Pd K) : IP Msg Cell (List K × (ℕ → K) × Val K × (ℕ → K)) := ((Z.mid N dX dL x).bind fun b => IP.check (b.2.length ≤ 3) (.ret b)).bind fun b =>
  (IP.rounds N.L0.fch 0 (fun z (s : Val K × (ℕ → K)) m r => (fun d => quad (s.1 d) (pm N.L0.nv Z.sq (Z.k4 + 2 * z.length) (N.dK m) d 0) (pm N.L0.nv Z.sq (Z.k4 + 2 * z.length) (N.dK m) d 1) r,
    fun p => s.2 p + (r - (D.eta p).getD z.length 0) * (if z = [] then D.de p else N.dK m (2 + p)))) 7 [] (fun _ => b.1.2, D.al)).bind fun a => IP.chal Z.cb2 fun be =>
  .ret (a.1, folds a.1 b.1.1, comb be a.2.1 3 fun i => (b.2.getD i (c 0)).1, a.2.2)
/-- V7 and one more round are the part of MkT.V between the pins and the second commitment -/
theorem V7_eq (D : Pd K) : (((Z.mid N dX dL x).bind fun b => IP.check (b.2.length ≤ 3) (.ret b)).bind fun b => mfold N.dK N.L0 Z.cb2 Z.sq Z.k4 D b.1.1 b.1.2 3 fun i => (b.2.getD i (c 0)).1) =
    (Z.V7 N dX dL x D).bind fun a => .send 0 fun m => IP.chal N.L0.fch fun z => .ret (a.1 ++ [z], fun i => a.2.1 i + z * (cf a.2.2.1 i - a.2.1 i), quad (a.2.2.1 0) (N.dK m 0) (N.dK m 1) z,
      fun p => a.2.2.2 p + (z - (D.eta p).getD 7 0) * N.dK m (2 + p)) := by
  simp only [V7, mfold, IP.assoc _ _ (fun a : List K × (ℕ → K) × Val K × (ℕ → K) => _), IP.chal_b, IP.bind]
variable (T0 : List K → Prop) (enc : List K → Msg) (f p : ℕ → K) (sl : List K → ℕ → K)
noncomputable def q1 (W : T2 K) : QT K Cell (O1 K) := (chal Z.top fun t => N.Y.qlayers N.s Z.ni Z.fi N.nJ W Z.kl 3 (List.ofFn t)).bind fun l => chal Z.c0 fun g =>
  (qtree N.s Z.kt Z.kp (trunc (2 ^ (P.ln + Z.lb)) fun J => g 0 + (P.pair (dX x) N.nJ W Z.a Z.lb J).1 + g 1 * (P.pair (dX x) N.nJ W Z.a Z.lb J).2) (P.ln + Z.lb) []).bind fun t => .ret (l, g, t)
/-- slot point, client point, weight A on symbols, weight X in the clear words, fold coins -/
abbrev O2 (K : Type) := (List K × List K) × ((ℕ → K) × (ℕ → K)) × List K
noncomputable def q2 (o : O1 K) (κ : K → ℕ → K) : QT K Cell (O2 K) := (PT.send (pdw 0 4 (fun i => ip 11 (o.1 i).U (Sf N.nJ (N.bits f) (o.1 i).w)) ++ []) <| chal Z.c1 fun b =>
  (P.qpost N.s (dX x) N.nJ (N.bits f) T0 (eqT (List.ofFn b.2)) (eqT (o.2.2.take P.ln)) (fun p => ∑ q ∈ range (2 ^ P.n), eqT (List.ofFn b.1.2) q * Z.Mx q p) (ten (swT Z.a (o.2.2.drop P.ln) (o.2.1 1)))
    (κ b.1.1) (b.1.1 ^ (7 + (P.ln + Z.lb) + 5))).bind fun g =>
  (qbatch N.s N.sp Z.k3 6 N.nJ (fun i => if i = 0 then ⟨i, g.1.1.U, g.1.1.w, g.1.1.pb⟩ else if i = 1 then ⟨i, 0, Z.w1 g.1.2, 0⟩ else ⟨i, (o.1 (i - 2)).U, (o.1 (i - 2)).w, 0⟩) fun i => N.cd (f i)).bind fun e => .ret (g.2, e)).bind fun e =>
  (rT N.L0.fch 2 2 (2 * ·) Z.k4 7 (fun m rs => ip (m + N.L0.nv) (folds rs e.2.1) (folds rs f)) fun rs => clw (if rs = [] then 0 else N.L0.np) (sl rs)).bind fun z => chal Z.cb2 fun _ => .ret (e.1, e.2, z)
def d1 : ℕ → K := P.val (P.env (dX x) N.nJ (N.bits f) 0) 3
noncomputable def P0 : PT K Cell (O2 K) := (join enc ((Z.q1 N dX x (N.bits f)).map (ap (pa P.n Z.sw (d1 (P := P) N dX x f)))) (Z.V1 N dL x)).bind fun o =>
  (Z.q2 N dX x T0 f sl o.1 fun be => cf (FF o.2 be).1).map (ap (pa N.L0.nv Z.sq p))
/-- an honest table: rows, list, equal leaves in all clients, symbols in the span of TF -/
structure Hon : Prop where
  lay : (∀ y < 2 ^ (Z.ni + 13), Sys.fT Z.ni Z.fi (N.Y.low N.nJ (N.bits f) 4) y = 0) ∧ ∀ j ≤ 3, ∀ y < 2 ^ (Z.ni + 13), Sys.fT Z.ni Z.fi (N.Y.outs (N.Y.low N.nJ (N.bits f) j)) y = 0
  top : P.Top (dX x) N.nJ (N.bits f) Z.Mx Z.a Z.lb (dL x)
  eq : ∀ j < 2 ^ P.ln, P.val (P.env (dX x) N.nJ (N.bits f) j) 3 = d1 (P := P) N dX x f
  sym : ∀ i, f i = ∑ c ∈ range 32, N.TF c * N.cd (f i) c
variable {Z N dX dL x T0 enc f p sl} {ε : ℝ} (h : Z.OK N ε) (hd : ∀ m, N.dK (enc m) = (m.getD · 0)) (hb : ∀ a c, Bit (N.cd a c)) (H : Z.Hon N dX dL x f)
include h hd H
theorem q1_fq : Fq enc (ap (pa P.n Z.sw (d1 (P := P) N dX x f))) (fun b a => (a.1.2 ++ a.2.2.2).length = 7 + (P.ln + Z.lb) ∧ (∀ r ∈ a.1.2 ++ a.2.2.2, r.1 (d1 (P := P) N dX x f) = 0) ∧
    (∀ j, (a.1.1 j).1 = b.1 j ∧ (a.1.1 j).2.1 (d1 (P := P) N dX x f) = ip 11 (b.1 j).U (Sf N.nJ (N.bits f) (b.1 j).w)) ∧ a.2.1 = b.2.1 ∧ a.2.2.1.1 = b.2.2 ∧ a.2.2.1.2.1 (d1 (P := P) N dX x f) =
      b.2.1 0 + ∑ j ∈ range (2 ^ P.ln), eqT (b.2.2.take P.ln) j * P.Rg (ten (swT Z.a (b.2.2.drop P.ln) (b.2.1 1))) (P.val (P.env (dX x) N.nJ (N.bits f) j))) (Z.q1 N dX x (N.bits f)) (Z.V1 N dL x) := by
  have lf := h.lf _ (H.top.1 0 (by positivity))
  refine Fq.bind (.chal fun t => Fq.safe (Sys.qlayers_fr hd lf.1 3 _ _ (by simp) ?_ H.lay.2) (mlayers_rl _ _ _)) fun l l' y => .chal fun g =>
    Fq.bind (Fq.safe (qtree_fr hd _ _ _ _ lf.2 ?_) (mptree_rl _ _ _)) fun t t' z => .ret ⟨by simp [y.2, z.2], fun r m => (List.mem_append.mp m).elim (y.1.2 r) (z.1.2 r), y.1.1, rfl, z.1.1.1,
      z.1.1.2.2.trans (Eq.trans (by
        rw [mle_eq, mle_eq, z.1.1.2.1, List.length_nil, zero_add]; unfold ip; exact sum_congr rfl fun i m => by rw [trunc, if_pos (mem_range.mp m)]) (P.leaf_mle h.n.1 (by simpa using z.1.1.2.1) _ _))⟩
  · rw [mle_eq, ip, List.length_ofFn]; exact (sum_eq_zero fun y m => by rw [H.lay.1 y (mem_range.mp m), mul_zero]).symm
  · have := congrArg (fun m => (m.map fun u : K × K => g 0 + u.1 + g 1 * u.2).prod) H.top.2
    simp [mle, pt_eq] at this ⊢; exact Eq.trans this (Eq.symm (prod_congr rfl fun i m => if_pos (mem_range.mp m)))
include hb
theorem P0_fq (nr : 7 + (P.ln + Z.lb) + 5 ≤ Z.nr) (nv : 7 + N.L0.nv = 6 + N.nJ) (D) : Fq enc id (fun o a => a.1 = o.2.2 ∧ a.2.1 = folds o.2.2 o.2.1.1 ∧
    a.2.2.1 0 = ip N.L0.nv (folds o.2.2 o.2.1.1) (folds o.2.2 f) + ip N.L0.nv (cf a.2.2.1) p) (Z.P0 N dX dL x T0 enc f p sl) (Z.V7 N dX dL x D) := by
  have e : ∀ g : _ → IP Msg Cell (List K × (ℕ → K) × Val K × (ℕ → K)), (Z.mid N dX dL x).bind g = (Z.V1 N dL x).bind fun o => IP.bind (IP.send 8 fun u => IP.check ((o.1.2 ++ o.2.2.2).length + 5 ≤ Z.nr) <| IP.chal Z.c1 fun b =>
      let r := (o.1.2 ++ o.2.2.2).length
      bindR (P.mpost N.dK N.s Z.sq (dX x) (eqT (List.ofFn b.2)) (eqT (o.2.2.1.1.take P.ln)) (fun p => ∑ q ∈ range (2 ^ P.n), eqT (List.ofFn b.1.2) q * Z.Mx q p) (ten (swT Z.a (o.2.2.1.1.drop P.ln) (o.2.1 1)))
        (cf (FF o b.1.1).1) (b.1.1 ^ (r + 5)) (c ((FF o b.1.1).1 0) + AV.sum (r + 5) fun i => b.1.1 ^ (i + 1) • if i < r then c 0 else if i < r + 4 then M Z.sq 0 (N.dK u) (i - r) else c 0)) fun g =>
      mbatch N.dK N.s Z.sq N.sp N.TF Z.k3 6 (fun i => if i = 0 then g.2 else if i = 1 then c 0 else M Z.sq 0 (N.dK u) (i - 2))
        fun i => if i = 0 then ⟨i, g.1.1.U, g.1.1.w, g.1.1.pb⟩ else if i = 1 then ⟨i, 0, Z.w1 g.1.2, 0⟩ else ⟨i, (o.1.1 (i - 2)).1.U, (o.1.1 (i - 2)).1.w, 0⟩) g := fun g => by
    simp only [mid, V1, IP.assoc, IP.chal_b]; rfl
  rw [V7, IP.assoc, e]
  refine (q1_fq h hd H).map.join.1.bind ?_
  rintro ⟨⟨l, g, t⟩, o⟩ _ ⟨rfl, r, zr, cl, e1, e2, tv⟩
  dsimp only at r zr cl e1 e2 tv ⊢
  subst e1 e2
  refine Fq.map (Fq.bind (φ := fun b a => ZR p (fun b a => a.1 = b.2.1 ∧ a.2 = ip (6 + N.nJ) b.2.1 f) b a ∧ a.2.length = 1 + 2) (TaggedProvers.sendP hd fun u cu => ?_) ?_)
  · rw [IP.check, if_pos (by omega)]
    refine .chal fun b => Fq.safe ?_ (RL.bind (RL.any _ fun _ => RL.any _ fun _ _ => RL.resid (k := 0) (IP.safe_chal0 le_rfl fun _ => RL.any _ fun _ => rfl))
      fun _ => IP.safe_chal0 le_rfl fun _ => RL.any _ fun _ _ => RL.resid (IP.safe_chal0 le_rfl fun _ _ => RL.resid (k := 0) (IP.safe_chal0 le_rfl fun _ => rfl)))
    simp only [fun j => (cl j).1]
    rw [← r]
    refine FR.bind (Slot.qpost_fr hd ?_) ?_
    · have o1 := sum_eq1 (List.ofFn b.2); rw [List.length_ofFn] at o1
      have f1 := (FF o b.1.1).2 (d1 (P := P) N dX x f)
      rw [sum_add_distrib, ← mul_sum, sum_congr rfl fun j m => by
        rw [H.eq j (mem_range.mp m), show P.Rg _ _ = 0 by
          refine Eq.trans ?_ (sum_eq_zero (s := range (2 ^ P.n)) fun q k => mul_eq_zero_of_right (eqT (List.ofFn b.1.2) q) (H.top.1 j (mem_range.mp m) q (mem_range.mp k)))
          simp only [Slot.Rg, sum_mul, mul_sum, mul_assoc]; exact sum_comm], ← sum_mul, o1, add_v, c_v]
      generalize ∑ j ∈ range (2 ^ P.ln), eqT _ j * P.Rg _ _ = B at tv
      have f2 : (FF o b.1.1).1 (d1 (P := P) N dX x f) + (AV.sum ((o.1.2 ++ o.2.2.2).length + 5) fun i => b.1.1 ^ (i + 1) • if i < (o.1.2 ++ o.2.2.2).length then c 0 else
          if i < (o.1.2 ++ o.2.2.2).length + 4 then M Z.sq 0 (N.dK u) (i - (o.1.2 ++ o.2.2.2).length) else c 0 : AV K N.L0.nv).1 p = b.1.1 ^ ((o.1.2 ++ o.2.2.2).length + 5) * B := by
        simp only [FF]; generalize o.1.2 ++ o.2.2.2 = rs at zr
        rw [sum_v, sum_v, ← sum_add_distrib, sum_range_succ, sum_eq_zero fun i m => ?_]
        · simp only [smul_v, if_neg (show ¬ rs.length + 4 < rs.length by omega), lt_irrefl, if_false, add_v, c_v, tv]; linear_combination b.1.1 ^ (rs.length + 5) * o.2.1 0 * two0 (K := K)
        have := mem_range.mp m
        rw [smul_v, smul_v, ← mul_add]; refine mul_eq_zero_of_right _ ?_
        split_ifs with a
        · rw [c_v, add_zero, List.getD_eq_getElem _ _ a]; exact zr _ (List.getElem_mem _)
        · rw [M_v, cu _ (by omega), (cl _).2, CharTwo.add_self_eq_zero]
      linear_combination f2 - f1 - ip P.n (cf (FF o b.1.1).1) (d1 (P := P) N dX x f) * two0 (K := K)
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
end MkT
end TowerProofs
