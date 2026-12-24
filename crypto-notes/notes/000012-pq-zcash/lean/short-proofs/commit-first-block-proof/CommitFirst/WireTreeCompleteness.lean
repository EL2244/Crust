import CommitFirst.ThreeTreeCompleteness

/-! The tree after its first round with messages in wire format, and its proof in this form. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Polynomial Finset Module
namespace CommitFirst
open SampledLists PinProtocolCounts PinRoundKnowledge Pt Fold SampledLists.BuiltInstances
open UniformProbability (Pr Pr_mono Pr_false Pr_nonneg)
variable {F0 F K U R J : Type} [Field F0] [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F0 K] [Algebra F K]
  [Fintype U] [DecidableEq U] [Fintype R] [Fintype J] {b n l : ℕ}
  {U2 Re Rl JE JL Ω ΩE ΩL ι ι2 C C2 X S0 : Type} [Fintype U2] [DecidableEq U2] [Fintype Re] [Fintype Rl]
  [DecidableEq Re] [DecidableEq Rl] [DecidableEq J] [Fintype JE] [DecidableEq JE] [Fintype JL] [DecidableEq JL]
  [Fintype Ω] [Fintype ΩE] [Fintype ΩL] [Fintype ι] [DecidableEq ι] [Fintype ι2] [DecidableEq ι2] [Fintype C]
  [Fintype C2] {b2 n2 l2 lh : ℕ}
namespace T3
section
variable (P : T3 F0 F K U U2 R Re Rl J JE JL Ω ΩE ΩL ι ι2 C C2 X S0 b n l b2 n2 l2 lh) (t : C1 F K R J Ω ι b n)
  (ε : Eps) (cl : Prop → Prop → (((Pl R b n → K) → Prop) → Prop) → Prop)
open Classical in
noncomputable def lowW (gd ac : Prop) (mE : Tb F ι2 Re) (ωE : ΩE) (yE : JE → K) : Pt Prop :=
  .round ε.eL (ι2 → Rl → F) ΩL inferInstance fun vL ωL => let mL : Tb F ι2 Rl := (vL, fun _ => True); if P.PL.ok ωL then
  .round ε.eQ (JL → K) (Fin P.q → C) inferInstance fun yL Q =>
  let o := fun s => P.p1.ix (Q s)
  .round ε.em (Fin P.q → K) K inferInstance fun Ts gm =>
  (hIter ε.e6 lh (∑ s : Fin P.q, gm ^ ((s : ℕ) + 1) * Ts s)).bind fun e =>
  (P.L2.B.rounds ε.e1 (P.v2 t o gm Ts)).bind fun f =>
  let Bw := fun p => P.L2.B.wt f.1 (P.W2 t o gm p)
  .round ε.ez2 {h : F[X] // h.natDegree ≤ P.L2.dh} K inferInstance fun h ζ => let h := h.1; if P.Zs ζ then
  .round ε.eg2 {y // P.L2.top ζ y = aeval ζ h} (Fin P.η → (JE ⊕ JL → K) × (Fin b2 → K)) inferInstance fun y' c => let y' := y'.1
  .round ε.eQ2 {z : Fin P.η → F[X] // ∀ k, (z k).degree < P.κ2} (Fin P.q2 → C2) inferInstance fun z Q2 => let z := z.1
  let v := fun i => Sum.elim (mE.1 i) (mL.1 i)
  let ok := fun i => mE.2 i ∧ mL.2 i ∧ ∀ k, (z k).eval (P.p2.x i) = prj F P.u0 (P.L2.Tv (P.ξ2 ωE ωL) (P.φ2 ωE ωL)
    (Sum.elim yE yL) ζ (P.L2.psi Bw ζ) y' (c k) (P.p2.x i) (v i))
  .ret (cl (gd ∧ IsUnit (P.L1.el t.ζ t.c.2) ∧ (∀ s, P.p1.rng (Q s)) ∧ (∀ β, e.1 β ≠ 0) ∧ ∀ s, P.p2.rng (Q2 s))
    (ac ∧ (∀ s, t.tb.2 (o s)) ∧ e.2 = P.endv t o gm e.1 ∧ P.L2.ckh h f.2 ∧ P.L2.top ζ y' = aeval ζ h ∧
      (∀ k, (z k).degree < P.κ2) ∧ ∀ s, ok (P.p2.ix (Q2 s)))
    fun Wit => Good P.p2.x v P.κ2 P.a2 (P.L2.Wv P.p2.x v (P.ξ2 ωE ωL) (P.φ2 ωE ωL) (Sum.elim yE yL) ζ
      (P.L2.psi Bw ζ) y') ok fun π2 => P.Got1 t Wit (P.yof (P.L2.arr π2)) (P.dG (P.L2.arr π2)))
  else .ret (cl False False fun _ => False) else .ret (cl False False fun _ => False)

open Classical in
noncomputable def treeW (st : X) (tb : Tb F ι R) (ω : Ω) : Pt Prop := if P.P1.ok ω then
  .round ε.eE (ι2 → Re → F) ΩE inferInstance fun vE ωE => if P.PE.ok ωE then
  .round 0 (JE → K) Unit inferInstance fun yE _ => (P.front st).bind fun s => (P.L1.B.rounds ε.e1 (P.val s)).bind fun f =>
  .round ε.ez {h : F[X] // h.natDegree ≤ P.L1.dh} (K × (J → K) × (Fin b → K)) inferInstance fun h c => if P.Zs c.1 then
  P.lowW ⟨tb, ω, fun p => P.L1.B.wt f.1 (P.W s p), h, c.1, c.2⟩ ε cl (P.ck s) (P.L1.ckh h f.2) (vE, fun _ => True) ωE yE
  else .ret (cl False False fun _ => False) else .ret (cl False False fun _ => False) else .ret (cl False False fun _ => False)
end
variable {P : T3 F0 F K U U2 R Re Rl J JE JL Ω ΩE ΩL ι ι2 C C2 X S0 b n l b2 n2 l2 lh}
  {ε : Eps} {σ t1 σ2 t2 : ℕ} {εp εg La kl La2 k2 : ℚ} (O : P.OKLabels ε σ2 t2 La2 k2) (O1 : P.OK1 σ t1 εp εg La kl)
include O O1 in
theorem completeW (M : P.Room) (st : X) (om) (front : Wins (fun s => P.ck s → P.val s = P.L1.tv (P.W s) om) (P.front st)) (ω) :
    Wins id (P.treeW ε (fun g a _ => g → a) st (fun i r => (P.L1.row om r).eval (P.p1.x i), fun _ => True) ω) := by
  classical
  have g2 : ∀ {a : K}, Gen F a (finrank F K) → Gen F a 2 := fun h p a d => h p a (d.trans_le O.h2)
  have d1 : ∀ i, (P.L1.row om i).natDegree ≤ P.κ := fun i => Nat.le_of_succ_le_succ ((P.L1.row_deg om i).trans M.k1.1)
  unfold treeW
  split_ifs with ok
  swap; · exact .ret False.elim
  obtain ⟨oE, hE⟩ := M.hy fun j => ∑ i, P.P1.φ ω j i * aeval (P.P1.ξ ω j) (P.L1.row om i)
  refine .round (fun i r => (P.L2.row oE r).eval (P.p2.x i)) fun ωE => ?_
  split_ifs with okE
  swap; · exact .ret False.elim
  refine .round (fun j => ∑ i, P.PE.φ ωE j i * aeval (P.PE.ξ ωE j) (P.L2.row oE i)) fun _ => front.bind fun s hs =>
    (P.L1.rd_win O.e1 (P.W s) om _).bind fun f hf => ?_
  set Bw := fun p => P.L1.B.wt f.1 (P.W s p)
  refine .round ⟨_, (P.L1.hh_ck M.k1.2 Bw om).1⟩ fun c => ?_
  split_ifs with z
  swap; · exact .ret False.elim
  obtain ⟨G, G1, G2⟩ := P.L1.gpoly (P.P1.φ ω) P.u0 (fun j => g2 (O1.hξ ω ok j)) d1 (P.L1.psi Bw c.1) c.2 (O.hZ _ z) O.h2
  have mg := P.L1.merged (π := (1, P.L1.row om)) (σ0 := 0) (x := id) (v := fun x i => (P.L1.row om i).eval x) (S := univ)
    (fun j => g2 (O1.hξ ω ok j)) (O.hZ _ z) O.h2 (nrm_le.2 ⟨by simp, d1⟩) (fun j => by simp [Fit]) _ _ G1
    (fun _ _ _ _ => id) (fun _ _ => mem_Ag.2 (by simp)) M.hF fun x _ => G2 x
  obtain ⟨o2, rfl, rfl⟩ := M.hG G G1 oE
  set t : C1 F K R J Ω ι b n := ⟨(fun i r => (P.L1.row om r).eval (P.p1.x i), fun _ => True), ω, Bw, P.L1.hh Bw om, c.1, c.2⟩
  refine .round (fun i r => (P.L2.row o2 (.inr r)).eval (P.p2.x i)) fun ωL => ?_
  dsimp only
  split_ifs with okL
  swap; · exact .ret False.elim
  refine .round (fun j => ∑ i, P.PL.φ ωL j i * aeval (P.PL.ξ ωL j) (P.L2.row o2 i)) fun Q => ?_
  set o := fun s => P.p1.ix (Q s)
  refine .round (fun s => P.T1 t 0 (o s)) fun gm => (helper t o gm O.e6 O.hr O.hφ).compl.bind fun e he =>
    (P.L2.rd_win O.e1 (P.W2 t o gm) o2 _).bind fun f2 hf2 => ?_
  set B2 := fun p => P.L2.B.wt f2.1 (P.W2 t o gm p)
  refine .round ⟨_, (P.L2.hh_ck M.k2.2 B2 o2).1⟩ fun ζ => ?_
  dsimp only
  split_ifs with z2
  swap; · exact .ret False.elim
  refine .round ⟨_, P.L2.hh_top B2 o2 ζ⟩ fun c2 => ?_
  choose zz z3 z4 using fun k => P.L2.zpoly (ξ := P.ξ2 ωE ωL) (P.φ2 ωE ωL) P.u0
    (Sum.rec (fun j => g2 (O.hE _ okE j)) fun j => g2 (O.hL _ okL j))
    (fun i => Nat.le_of_succ_le_succ ((P.L2.row_deg o2 i).trans M.k2.1)) (P.L2.psi B2 ζ) (c2 k) (g2 (O.hZ _ z2))
  refine .round ⟨zz, z3⟩ fun Q2 => .ret fun ⟨a0, a1, _, a3, _⟩ => ⟨hf (hs a0) ▸ P.L1.hh_ck M.k1.2 Bw om, fun _ => trivial, he a3,
    hf2 ?_ ▸ P.L2.hh_ck M.k2.2 B2 o2, P.L2.hh_top B2 o2 ζ, z3, fun s => ⟨trivial, trivial, fun k => (z4 k _).trans ?_⟩⟩
  · rw [Lam_tv, v2, Lam]
    congr 1
    · refine sum_congr rfl fun s _ => ?_
      rw [T1_eq t (P.yof o2), prj_add, mul_add, G2, yof, hE]; rfl
    · rw [map_one, mul_one] at mg
      rw [tG, tc, mg, mul_smul_comm, ← mul_assoc, Ring.inverse_mul_cancel _ a1, one_mul, map_smul, P.L1.hh_top]; rfl
  · congr 2
    · funext j; rcases j with j | j
      · simp [φ2, ξ2]; rfl
      · rfl
    · funext i; rcases i with i | i <;> rfl
end T3
variable [Algebra (ZMod 2) F] [Algebra (ZMod 2) K] [IsScalarTower (ZMod 2) F K] {s : ByteVerifier.Sh} (E : Env F K U s) (H : s.Cert)
  (k : s.Kmid < 2 ^ 32) {front : X → Pt S0} {ck : S0 → Prop} {val : S0 → K} {W : S0 → Pl (Fin s.RD) s.mu s.J → U → K}
include H k in
theorem Env.completeW (st : X) (om) (hf : Wins (fun o => ck o → val o = E.L1.tv (W o) om) (front st)) (ω) :
    Wins id ((E.t3 front ck val W).treeW s.eps (fun g a _ => g → a) st (fun i r => (E.L1.row om r).eval (E.om i), fun _ => True) ω) := by
  obtain ⟨t, εp, εg, La, kl, La2, k2, O1, O2, -⟩ := E.oks H (front := front) (ck := ck) (val := val) (W := W)
  obtain ⟨_, _, _, _, ⟨⟨a1, a2, -⟩, -⟩, -⟩ := H
  have kp : (E.t3 front ck val W).κp = s.Kmid := by rw [T3.κp, E.hK]; rfl
  have m3 : 0 < s.G2 := Nat.mul_pos (Nat.two_pow_pos _) a2
  refine T3.completeW O2 O1 ⟨?_, ?_, by rwa [kp, cardF E.hF], fun y => ?_, fun G d oE => ?_⟩ st om hf ω
  · simp only [Env.t3, E.h1.2.1, E.h1.2.2]
    rw [Nat.sub_add_cancel (by omega), mul_left_comm, mul_assoc]; omega
  · simp only [Env.t3, E.h2.2.1, E.h2.2.2]
    rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega), mul_left_comm, ByteVerifier.Sh.G2]; omega
  · let g := fun t => if h : t < s.p then y ⟨t, h⟩ else 0
    exact ⟨fun p => g (s.M2 * s.J2 * p.1 + (s.M2 * p.2.2 + p.2.1)), funext fun j =>
      (nth_eq id (lt_ceil m3 j.2) g fun _ _ _ => rfl).trans (dif_pos j.2)⟩
  · obtain ⟨a, rfl⟩ := span_X (b := s.Kmid) (fun e => XX_degree e) G (kp ▸ d)
    let g := fun t => ∑ u : Fin 4, (if h : 4 * t + u < s.Kmid then a ⟨_, h⟩ else 0) • E.L2.B.e u
    refine ⟨fun p => p.1.elim (fun i => oE (i, p.2)) fun i : Fin s.rL => g (s.M2 * s.J2 * i + (s.M2 * p.2.2 + p.2.1)), rfl,
      (LinearMap.sum_apply _ _ _).trans ((Finset.sum_range _).trans (sum_congr rfl fun e _ => ?_))⟩
    have : e / 4 < s.Kmid / 4 := by
      have := e.2; have : s.Kmid = 4 * (s.mu * s.J + s.mu) := by rw [ByteVerifier.Sh.Kmid]; ring
      omega
    rw [LinearMap.smulRight_apply, LinearMap.comp_apply, nth_eq (r := s.rL) Sum.inr (lt_ceil m3 this) g fun _ _ _ => rfl, Basis.coord_apply,
      Basis.repr_sum_self]
    simp only [Nat.div_add_mod, e.2, dite_true]
end CommitFirst
#print axioms CommitFirst.Env.completeW
