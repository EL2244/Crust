import TowerZeroKnowledge.MaskedNodeClaims
/-! The masked node: prover and perfect completeness up to the eighth fold, against Mk.mid. -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace TowerProofs
open PT AV
open MkT (O2 d1)
open MkG (O1)
variable {K Msg Cell S : Type} [Field K] [Fintype K] [CharP K 2] [Fintype Cell]
theorem Slot.qtail_sy {s : Src K Cell} {P : Slot K} {x nJ W W' T0 o κ κ'} (ln : P.ln = 0) : Sy (P.qtail s x nJ W T0 4 o [] κ) (P.qtail s x nJ W' T0 4 o [] κ') fun u v a c =>
    (a = c ∧ T0 a.2.1 ∧ a.2.1.length = P.n ∧ a.2.2.length = P.ln ∧ ∀ J, (∀ j c, P.pl j c ≠ some J) → a.1.1.w J = 0) ∧ TS (List.range' 4 (3 * P.ln + (3 * P.n + (2 + 2 * P.no)))) (P.env x nJ W = P.env x nJ W' ∧ κ = κ')
      (∀ i < 2, mle a.2.1 (P.val (P.fenv x nJ W a.2.2) i) = mle a.2.1 (P.val (P.fenv x nJ W' a.2.2) i)) u v := by
  have f : P.env x nJ W = P.env x nJ W' ∧ κ = κ' → P.fenv x nJ W = P.fenv x nJ W' := fun e => by unfold Slot.fenv; rw [e.1]
  refine Sy.bind (rT_sy0 (E1 := P.env x nJ W = P.env x nJ W' ∧ κ = κ') fun e => by simp only [f e, e]) ?_
  rintro _ _ r _ _ ⟨rfl, l', t'⟩
  refine .check fun g => .send (by simp [pdw, clw]) (.chal fun _ => Sy.bind (rT_sy0 (E1 := P.env x nJ W = P.env x nJ W' ∧ κ = κ') fun e => by simp only [f e]) ?_)
  rintro _ _ c _ _ ⟨rfl, -, u⟩
  refine .ret ⟨⟨rfl, g, l', ln.symm, fun J h => push_nil fun _ => h _ _⟩, ?_⟩
  rw [show 3 * P.ln + (3 * P.n + (2 + 2 * P.no)) = 3 * P.n + (2 + 2 * P.no) by omega, ← List.range'_append_1, ← List.range'_append_1, show 4 + 3 * P.n - 2 + 2 = 4 + 3 * P.n by omega, List.append_nil, List.append_nil]
  exact (t'.mono id).app (((TS.clw id).app (TS.pdw fun e => by simp only [f e])).app (u.mono id))
namespace Mk
variable {P : Slot K} {A : Clms K} (Z : Mk K Cell P A) (N : Core K Msg Cell S) (dX : S → T3 K) (x : S)
abbrev B1 (K : Type) [Field K] (n : ℕ) := ((ℕ → Claim K × AV K n) × List (AV K n)) × ((List K × (ℕ → K) × AV K n) × List (AV K n))
noncomputable def V1 : IP Msg Cell (B1 K P.n) := (IP.chal Z.top fun t => N.Y.mlayers N.dK N.s Z.sw Z.sp Z.ni Z.fi Z.kl 3 (List.ofFn t) (c 0)).bind fun l => (Z.pre N).bind fun t => .ret (l, t)
noncomputable def FF (_ : Mk K Cell P A) (o : B1 K P.n) (be : K) : AV K P.n := let r := (o.1.2 ++ o.2.2).length
  (AV.sum (r + 4) fun i => be ^ (i + 1) • if i < r then (o.1.2 ++ o.2.2).getD i (c 0) else (o.1.1 (i - r)).2) + o.2.1.2.2
/-- mid, the test on residuals, seven folds, the coin β_2; output: coins, weight, value with its dual, pin values -/
noncomputable def V7 (D : Pd K) : IP Msg Cell (List K × (ℕ → K) × Val K × (ℕ → K)) := ((Z.mid N dX x).bind fun b => IP.check (b.2.length ≤ 3) (.ret b)).bind fun b =>
  (IP.rounds N.L0.fch 0 (fun z (s : Val K × (ℕ → K)) m r => (fun d => quad (s.1 d) (pm N.L0.nv Z.sq (Z.k4 + 2 * z.length) (N.dK m) d 0) (pm N.L0.nv Z.sq (Z.k4 + 2 * z.length) (N.dK m) d 1) r,
    fun p => s.2 p + (r - (D.eta p).getD z.length 0) * (if z = [] then D.de p else N.dK m (2 + p)))) 7 [] (fun _ => b.1.2, D.al)).bind fun a => IP.chal Z.cb2 fun be =>
  .ret (a.1, folds a.1 b.1.1, comb be a.2.1 3 fun i => (b.2.getD i (c 0)).1, a.2.2)
/-- V7 and one more round are the part of Mk.V between the pins and the second commitment -/
theorem V7_eq (D : Pd K) : (((Z.mid N dX x).bind fun b => IP.check (b.2.length ≤ 3) (.ret b)).bind fun b => mfold N.dK N.L0 Z.cb2 Z.sq Z.k4 D b.1.1 b.1.2 3 fun i => (b.2.getD i (c 0)).1) =
    (Z.V7 N dX x D).bind fun a => .send 0 fun m => IP.chal N.L0.fch fun z => .ret (a.1 ++ [z], fun i => a.2.1 i + z * (cf a.2.2.1 i - a.2.1 i), quad (a.2.2.1 0) (N.dK m 0) (N.dK m 1) z,
      fun p => a.2.2.2 p + (z - (D.eta p).getD 7 0) * N.dK m (2 + p)) := by
  simp only [V7, mfold, IP.assoc _ _ (fun a : List K × (ℕ → K) × Val K × (ℕ → K) => _), IP.chal_b, IP.bind]
variable (T0 : List K → Prop) (enc : List K → Msg) (f p : ℕ → K) (sl : List K → ℕ → K)
noncomputable def q2 (o : O1 K) (κ : K → ℕ → K) : QT K Cell (O2 K) := (PT.send (pdw 0 4 (fun i => ip 11 (o.1 i).U (Sf N.nJ (N.bits f) (o.1 i).w)) ++ []) <| chal Z.cb fun b =>
  (P.qtail N.s (dX x) N.nJ (N.bits f) T0 4 (o.2 0).o [] fun p => (o.2 0).κ p + κ b p).bind fun g =>
  (qbatch N.s N.sp Z.k3 6 N.nJ (fun i => if i = 0 then ⟨i, g.1.1.U, g.1.1.w, g.1.1.pb⟩ else if i = 1 then ⟨i, 0, Z.w1 g.1.2, 0⟩ else ⟨i, (o.1 (i - 2)).U, (o.1 (i - 2)).w, 0⟩) fun i => N.cd (f i)).bind fun e => .ret (g.2, e)).bind fun e =>
  (rT N.L0.fch 2 2 (2 * ·) Z.k4 7 (fun m rs => ip (m + N.L0.nv) (folds rs e.2.1) (folds rs f)) fun rs => clw (if rs = [] then 0 else N.L0.np) (sl rs)).bind fun z => chal Z.cb2 fun _ => .ret (e.1, e.2, z)
noncomputable def P0 : PT K Cell (O2 K) := (join enc ((Z.g.q1 N dX (Z.Y N) x (N.bits f)).map (ap (pa P.n Z.sw (d1 (P := P) N dX x f)))) (Z.V1 N)).bind fun o =>
  (Z.q2 N dX x T0 f sl o.1 fun be => cf (Z.FF o.2 be).1).map (ap (pa N.L0.nv Z.sq p))
variable {Z N dX x T0 enc f p sl} {ε : ℝ} (h : Z.OK N ε ∧ Z.YOK N enc) (hd : ∀ m, N.dK (enc m) = (m.getD · 0)) (hb : ∀ a c, Bit (N.cd a c)) (H : Z.g.Hon N dX Z.Rel (Z.Y N) x f)
include H in
theorem rows : ∀ q < 2 ^ P.n, P.err (P.val (P.env (dX x) N.nJ (N.bits f) 0)) q = 0 := fun q l => (Z.g_row q _).symm.trans (H.top.1 0 (by positivity) q l)
include h hd H
theorem q1_fq : Fq enc (ap (pa P.n Z.sw (d1 (P := P) N dX x f))) (fun b a => let d := P.val (P.env (dX x) N.nJ (N.bits f) 0) 3
    (a.1.2 ++ a.2.2).length = 7 + (Z.rl.length + 1) ∧ (∀ r ∈ a.1.2 ++ a.2.2, r.1 d = 0) ∧ (∀ j, (a.1.1 j).1 = b.1 j ∧ (a.1.1 j).2.1 d = ip 11 (b.1 j).U (Sf N.nJ (N.bits f) (b.1 j).w)) ∧
      P.om a.2.1.1 = (b.2 0).o ∧ a.2.1.2.1 = (b.2 0).κ ∧ a.2.1.2.2.1 d = ip P.n a.2.1.2.1 d) (Z.g.q1 N dX (Z.Y N) x (N.bits f)) (Z.V1 N) := by
  refine Fq.bind (.chal fun t => Fq.safe (Sys.qlayers_fr hd (h.1.lf _ (rows H)).1 3 _ _ (by simp) ?_ H.lay.2) (mlayers_rl _ _ _)) fun l l' y =>
    Fq.bind (Fq.safe (h.2.fr _ _ rfl (rows H) H.top.2) h.2.rl) fun t t' z => .ret ⟨by simp [y.2, z.2], fun r m => (List.mem_append.mp m).elim (y.1.2 r) (z.1.2 r), y.1.1, z.1.1.2⟩
  rw [mle_eq, ip, List.length_ofFn]; exact (sum_eq_zero fun y m => by rw [H.lay.1 y (mem_range.mp m), mul_zero]).symm
include hb
theorem P0_fq (nr : 7 + (Z.rl.length + 1) + 4 ≤ Z.nr) (nv : 7 + N.L0.nv = 6 + N.nJ) (D) : Fq enc id (fun o a => a.1 = o.2.2 ∧ a.2.1 = folds o.2.2 o.2.1.1 ∧
    a.2.2.1 0 = ip N.L0.nv (folds o.2.2 o.2.1.1) (folds o.2.2 f) + ip N.L0.nv (cf a.2.2.1) p) (Z.P0 N dX x T0 enc f p sl) (Z.V7 N dX x D) := by
  have e : ∀ g : _ → IP Msg Cell (List K × (ℕ → K) × Val K × (ℕ → K)), (Z.mid N dX x).bind g = (Z.V1 N).bind fun o => IP.bind (IP.send 8 fun u => IP.check ((o.1.2 ++ o.2.2).length + 4 ≤ Z.nr) <| IP.chal Z.cb fun b =>
      let r := (o.1.2 ++ o.2.2).length
      bindR (P.mtailG N.dK N.s Z.sq (dX x) 4 (P.om o.2.1.1) [] (fun p => o.2.1.2.1 p + cf (Z.FF o b).1 p)
        (c ((Z.FF o b).1 0) + AV.sum (r + 4) fun i => b ^ (i + 1) • if i < r then c 0 else M Z.sq 0 (N.dK u) (i - r))) fun g =>
      mbatch N.dK N.s Z.sq N.sp N.TF Z.k3 6 (fun i => if i = 0 then g.2 else if i = 1 then c 0 else M Z.sq 0 (N.dK u) (i - 2))
        fun i => if i = 0 then ⟨i, g.1.1.U, g.1.1.w, g.1.1.pb⟩ else if i = 1 then ⟨i, 0, Z.w1 g.1.2, 0⟩ else ⟨i, (o.1.1 (i - 2)).1.U, (o.1.1 (i - 2)).1.w, 0⟩) g := fun g => by
    simp only [mid, V1, IP.assoc, IP.chal_b]; rfl
  rw [V7, IP.assoc, e]
  refine (q1_fq h hd H).map.join.1.bind ?_
  rintro ⟨⟨l, t⟩, o⟩ _ ⟨rfl, r, zr, cl, c1, c2, c3⟩
  dsimp only at r zr cl c1 c2 c3 ⊢
  refine Fq.map (Fq.bind (φ := fun b a => ZR p (fun b a => a.1 = b.2.1 ∧ a.2 = ip (6 + N.nJ) b.2.1 f) b a ∧ a.2.length = 1 + 2) (TaggedProvers.sendP hd fun u cu => ?_) ?_)
  · rw [IP.check, if_pos (by omega)]
    refine .chal fun b => Fq.safe ?_ (RL.bind (RL.any _ fun _ _ => RL.resid (k := 0) (IP.safe_chal0 le_rfl fun _ => RL.any _ fun _ => rfl))
      fun _ => IP.safe_chal0 le_rfl fun _ => RL.any _ fun _ _ => RL.resid (IP.safe_chal0 le_rfl fun _ _ => RL.resid (k := 0) (IP.safe_chal0 le_rfl fun _ => rfl)))
    simp only [fun j => (cl j).1]
    rw [← c1, ← c2]
    refine FR.bind (Slot.qtail_fr hd h.1.ln.symm ?_) ?_
    · rw [show P.fenv (dX x) N.nJ (N.bits f) [] = P.env (dX x) N.nJ (N.bits f) 0 from rfl, add_v, c_v,
        show P.Rg _ _ = 0 from (P.R_eq _ _).trans (sum_eq_zero fun q k => mul_eq_zero_of_right _ (rows H q (mem_range.mp k)))]
      generalize hA : Subtype.val (AV.sum _ _ : AV K N.L0.nv) p = B
      generalize P.val (P.env (dX x) N.nJ (N.bits f) 0) 3 = d at *
      have f1 := (Z.FF o b).2 d
      have f2 : (Z.FF o b).1 d + B = ip P.n o.2.1.2.1 d := by
        rw [← hA, ← c3]; simp only [FF]; generalize o.1.2 ++ o.2.2 = rs at zr
        rw [add_v, add_right_comm, sum_v, sum_v, ← sum_add_distrib, sum_eq_zero fun i m => ?_, zero_add]
        have := mem_range.mp m
        rw [smul_v, smul_v, ← mul_add]; refine mul_eq_zero_of_right _ ?_
        split_ifs with a
        · rw [c_v, add_zero, List.getD_eq_getElem _ _ a]; exact zr _ (List.getElem_mem _)
        · rw [M_v, cu _ (by omega), (cl _).2, CharTwo.add_self_eq_zero]
      rw [show (ip P.n (fun p => o.2.1.2.1 p + cf (Z.FF o b).1 p) d) = ip P.n o.2.1.2.1 d + ip P.n (cf (Z.FF o b).1) d by simp only [ip, add_mul, sum_add_distrib]]
      linear_combination f2 - f1 - ip P.n (cf (Z.FF o b).1) d * two0 (K := K)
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
end Mk
#print axioms Mk.P0_fq
end TowerProofs
