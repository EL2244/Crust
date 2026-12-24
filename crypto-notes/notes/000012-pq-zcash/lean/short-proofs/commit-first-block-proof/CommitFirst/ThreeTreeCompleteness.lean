import CommitFirst.CertifiedShapeInstance

/-! Completeness of the tree protocol: honest tables pass every check on coins that the verifier does not refuse. -/
set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
open Polynomial Finset Module
namespace CommitFirst
open SampledLists PinProtocolCounts PinRoundKnowledge Pt Fold SampledLists.BuiltInstances
variable {F0 F K U R J : Type} [Field F0] [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F0 K] [Algebra F K]
  [Fintype U] [DecidableEq U] [Fintype R] [Fintype J] {b n l : ℕ}
  {U2 Re Rl JE JL Ω ΩE ΩL ι ι2 C C2 X S0 : Type} [Fintype U2] [DecidableEq U2] [Fintype Re] [Fintype Rl]
  [DecidableEq Re] [DecidableEq Rl] [DecidableEq J] [Fintype JE] [DecidableEq JE] [Fintype JL] [DecidableEq JL]
  [Fintype Ω] [Fintype ΩE] [Fintype ΩL] [Fintype ι] [DecidableEq ι] [Fintype ι2] [DecidableEq ι2] [Fintype C]
  [Fintype C2] {b2 n2 l2 lh : ℕ}
lemma iter_win {ε : ℚ} : ∀ k u (v : K), Wins (fun _ => True) (iter ε K k u v)
  | 0, _, _ => .ret trivial
  | k + 1, _, _ => .round 0 fun _ => (iter_win k _ _).bind fun _ _ => .ret trivial
namespace Lv
variable (L : Lv F0 F K U b n l)
lemma rd_win {ε : ℚ} (h1 : 1 / (Fintype.card K : ℚ) ≤ ε) (W : Pl R b n → U → K) (om v) :
    Wins (fun o => v = L.tv W om → o.2 = ∑ p, L.B.wt o.1 (W p) * om p) (L.B.rounds ε v) := by
  by_cases e : v = L.tv W om
  · subst e; exact (L.rd h1 W om).compl.mono fun _ a _ => a trivial
  · exact (iter_win _ _ _).mono fun _ _ a => absurd a e
lemma enc_ex (s : Fin n → K) : ∃ f : F[X], f.natDegree ≤ (L.db + 1) * n - 1 ∧
    ∀ j, L.la0 (aeval L.t0 (L.Xd j) * aeval L.t0 f) = s j := by
  let w := rep L.hsg L.et (∑ j, s j • aeval L.t0 (L.Xj j))
  refine ⟨∑ k ∈ range n, (L.br (w.coeff k)).comp L.sg * Polynomial.X ^ k, natDegree_sum_le_of_forall_le _ _ fun k h =>
    natDegree_mul_le.trans ?_, fun j => ?_⟩
  · rw [natDegree_comp, L.hsg.deg, natDegree_X_pow, add_mul]
    have := Nat.mul_le_mul_right n (L.hdb (w.coeff k)); have := mem_range.1 h; omega
  · have e := aeval_eq_sum_range' (rep_deg L.hsg L.et (∑ j, s j • aeval L.t0 (L.Xj j))) L.t0
    rw [AdjoinRoot.aeval_eq, mk_rep] at e
    simp only [map_sum (aeval L.t0), map_mul, aeval_cmp, L.hbr, map_pow, aeval_X, ← Algebra.smul_def]
    rw [← e]
    simp only [la0, mul_sum, mul_smul_comm, map_sum, map_smul, L.dual K L.et]
    simp
noncomputable def cmp (om : Pl R b n → K) (i : R) (c : Fin b) : F[X] := (L.enc_ex fun j => om (i, c, j)).choose
/-- the honest rows and h -/
noncomputable def row (om : Pl R b n → K) (i : R) : F[X] := asmX L.T L.Xc (L.cmp om i)
noncomputable def hh (Bw om : Pl R b n → K) : F[X] := ∑ i, ∑ c, L.BF Bw i c * L.cmp om i c
lemma row_deg (om : Pl R b n → K) (i) : (L.row om i).natDegree + 1 ≤ b * ((L.db + 1) * n - 1 + 1) :=
  asmX_deg L.hT L.hX fun _ => (L.enc_ex _).choose_spec.1
lemma hh_ck (h : 2 * ((L.db + 1) * n - 1) ≤ L.dh) (Bw om : Pl R b n → K) : L.ckh (L.hh Bw om) (∑ p, Bw p * om p) := by
  refine ⟨natDegree_sum_le_of_forall_le _ _ fun i _ => natDegree_sum_le_of_forall_le _ _ fun c _ => natDegree_mul_le.trans
    ((add_le_add (L.BF_deg Bw i c) (L.enc_ex _).choose_spec.1).trans (by omega)), ?_⟩
  simp only [hh, map_sum (aeval L.t0), map_mul (aeval L.t0), la_BF]
  exact sum_congr rfl fun p _ => congrArg _ ((L.enc_ex _).choose_spec.2 p.2.2)
lemma hh_top (Bw om : Pl R b n → K) (ζ : K) :
    L.top ζ (∑ i, L.psi Bw ζ i * aeval (th L.T ζ) (L.row om i)) = aeval ζ (L.hh Bw om) := by
  simp only [row, asmX, hh, map_sum, map_mul, aeval_cmp, mul_sum, mul_smul_comm, mul_comm _ (algebraMap K _ _),
    ← Algebra.smul_def, map_smul, top, psi, L.hS.psi, smul_eq_mul, mul_comm (aeval ζ (L.cmp om _ _))]
variable {ξ : J → K} (φ : J → R → K) {ζ : K} (u : K) (hξ : ∀ j, Gen F (ξ j) 2) {g : R → F[X]} {κ : ℕ}
  (hg : ∀ i, (g i).natDegree ≤ κ) (ψ : R → Rt L.T ζ) (c : (J → K) × (Fin b → K))
omit L in
lemma div_deg {p q : K[X]} {d : ℕ} (m : q.Monic) (h : p.natDegree < d + q.natDegree) : (p /ₘ q).degree < d := by
  by_cases z : p /ₘ q = 0
  · rw [z]; exact WithBot.bot_lt_coe _
  have := natDegree_le_natDegree (not_lt.1 fun k => z ((divByMonic_eq_zero_iff m).2 k))
  rw [degree_eq_natDegree z, natDegree_divByMonic _ m]; exact_mod_cast (by omega)
include hξ hg
lemma zpoly (hζ : Gen F ζ 2) : ∃ z : F[X], z.degree < κ ∧ ∀ x, z.eval x = prj F u (L.Tv ξ φ
    (fun j => ∑ i, φ j i * aeval (ξ j) (g i)) ζ ψ (∑ i, ψ i * aeval (th L.T ζ) (g i)) c x fun i => (g i).eval x) := by
  let a := algebraMap F K
  let N : J → K[X] := fun j => ∑ i, Polynomial.C (φ j i) * (g i).map a - Polynomial.C (∑ i, φ j i * aeval (ξ j) (g i))
  let A : K[X] := ∑ i, rep L.hT ζ (L.el ζ c.2 * ψ i) * (g i).map a -
    rep L.hT ζ (L.el ζ c.2 * ∑ i, ψ i * aeval (th L.T ζ) (g i))
  obtain ⟨z, z1, z2⟩ := prj_poly (F := F) u (∑ j, Polynomial.C (c.1 j) * (N j /ₘ (Polynomial.X - Polynomial.C (ξ j))) +
    A /ₘ (L.T.map a - Polynomial.C ζ))
  have rd := rep_deg L.hT ζ
  refine ⟨z, z1.trans_lt ((degree_add_le _ _).trans_lt (max_lt ((degree_sum_le _ _).trans_lt
    ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun j _ => ?_)) (div_deg (L.hT.mon' ζ) ?_))), fun x => ?_⟩
  · rw [← smul_eq_C_mul]
    refine (degree_smul_le _ _).trans_lt (div_deg (monic_X_sub_C _) ?_)
    rw [natDegree_X_sub_C, natDegree_sub_C]
    exact Nat.lt_succ_of_le (natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans (hg i)))
  · rw [L.hT.deg' ζ]
    have := L.hT.pos
    refine (natDegree_sub_le _ _).trans_lt (max_lt (lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := b - 1 + κ)
      fun i _ => natDegree_mul_le.trans (add_le_add (Nat.le_sub_one_of_lt (rd _)) (natDegree_map_le.trans (hg i))))
      (by omega)) ((rd _).trans_le (by omega)))
  rw [z2, Tv, eval_add, eval_finsetSum]
  congr 2
  · refine sum_congr rfl fun j _ => ?_
    have := congrArg (eval (a x)) (mul_divByMonic_eq_iff_isRoot.2 (show (N j).IsRoot (ξ j) by
      simp [N, a, IsRoot, eval_finsetSum, eval_map_algebraMap]))
    rw [eval_mul, eval_sub, eval_X, eval_C, mul_comm, ← eq_div_iff ((hξ j).unit le_rfl x).ne_zero] at this
    rw [eval_mul, eval_C, this]
    simp only [N, a, eval_sub, eval_C, eval_finsetSum, eval_mul, eval_map_apply, Algebra.smul_def, mul_comm (φ j _)]
  · have := congrArg (eval (a x)) (modByMonic_add_div A (L.T.map a - Polynomial.C ζ))
    rw [(modByMonic_eq_zero_iff_dvd (L.hT.mon' ζ)).2 (AdjoinRoot.mk_eq_zero.1 (by
      simp only [A, map_sub, map_sum (AdjoinRoot.mk _), map_mul (AdjoinRoot.mk _), mk_rep, mul_sum, mul_assoc]
      simp only [← AdjoinRoot.aeval_eq, a, aeval_map_algebraMap, sub_self])), zero_add, eval_mul, eval_sub, eval_C,
      eval_map_apply, mul_comm, ← eq_div_iff (hζ.unit le_rfl _).ne_zero] at this
    rw [this]
    simp only [A, a, ev, eval_sub, eval_finsetSum, eval_mul, eval_map_apply, Algebra.smul_def, mul_comm (algebraMap F K _)]
lemma gpoly (hζ : Gen F ζ (finrank F K)) (h2 : 2 ≤ finrank F K) : ∃ G : F[X], G.degree < (κ + finrank F K * b : ℕ) ∧
    ∀ x, G.eval x = (L.Mp ζ).eval x * prj F u (L.Tv ξ φ (fun j => ∑ i, φ j i * aeval (ξ j) (g i)) ζ ψ 0 c x
      fun i => (g i).eval x) := by
  obtain ⟨z, z1, z2⟩ := L.zpoly φ u hξ hg ψ c fun p a d => hζ p a (d.trans_le h2)
  generalize ∑ i, ψ i * aeval (th L.T ζ) (g i) = y' at z2
  obtain ⟨r, r1, r2⟩ := prj_poly (F := F) u ((minpolyDiv F ζ).comp (L.T.map (algebraMap F K)) * rep L.hT ζ (L.el ζ c.2 * y'))
  refine ⟨L.Mp ζ * z + r, (degree_add_le _ _).trans_lt (max_lt ?_ (r1.trans_lt (degree_le_natDegree.trans_lt
    (Nat.cast_lt.2 (natDegree_mul_le.trans_lt ?_))))), fun x => ?_⟩
  · rw [degree_mul, degree_eq_natDegree (L.Mp_deg hζ).2, (L.Mp_deg hζ).1, Nat.cast_add, add_comm]
    exact WithBot.add_lt_add_right (WithBot.natCast_ne_bot _) z1
  · have := rep_deg L.hT ζ (L.el ζ c.2 * y')
    rw [natDegree_comp, natDegree_map, L.hT.deg, ← mp_deg hζ, ← natDegree_minpolyDiv_succ (.of_finite F ζ), add_mul]
    omega
  rw [eval_add, eval_mul, z2, r2, ← prj_smul, ← prj_smul, ← prj_add]
  congr 1
  have m := congrArg (eval (algebraMap F K (L.T.eval x))) (minpolyDiv_spec F ζ)
  have ne := (hζ.unit h2 (L.T.eval x)).ne_zero
  simp only [Tv, ev, Mp, mul_zero, map_zero, eval_zero, sub_zero, eval_mul, eval_C, eval_sub, eval_X, eval_map_apply,
    eval_comp] at m ⊢
  rw [← m]
  field_simp
  ring
end Lv
namespace T3
variable {P : T3 F0 F K U U2 R Re Rl J JE JL Ω ΩE ΩL ι ι2 C C2 X S0 b n l b2 n2 l2 lh}
  {ε : Eps} {σ t1 σ2 t2 : ℕ} {εp εg La kl La2 k2 : ℚ} (O : P.OKLabels ε σ2 t2 La2 k2) (O1 : P.OK1 σ t1 εp εg La kl)
variable (P) in
/-- space for honest words -/
structure Room : Prop where
  k1 : b * ((P.L1.db + 1) * n - 1 + 1) ≤ P.κ + 1 ∧ 2 * ((P.L1.db + 1) * n - 1) ≤ P.L1.dh
  k2 : b2 * ((P.L2.db + 1) * n2 - 1 + 1) ≤ P.κ2 + 1 ∧ 2 * ((P.L2.db + 1) * n2 - 1) ≤ P.L2.dh
  hF : P.κp < Fintype.card F
  hy : Function.Surjective P.dy
  hG : ∀ G : F[X], G.degree < P.κp → ∀ oE : Pl Re b2 n2 → K, ∃ om, (fun p => om (.inl p.1, p.2)) = oE ∧ P.dG om = G
include O O1 in
/-- **completeness**: the table of om, all columns live -/
theorem complete (M : P.Room) (st : X) (om) (front : Wins (fun s => P.ck s → P.val s = P.L1.tv (P.W s) om) (P.front st)) :
    Wins id (P.tree ε fun x g a _ => g → x = st ∧ a) := by
  classical
  have g2 : ∀ {a : K}, Gen F a (finrank F K) → Gen F a 2 := fun h p a d => h p a (d.trans_le O.h2)
  have d1 : ∀ i, (P.L1.row om i).natDegree ≤ P.κ := fun i => Nat.le_of_succ_le_succ ((P.L1.row_deg om i).trans M.k1.1)
  refine .round (st, fun i r => (P.L1.row om r).eval (P.p1.x i), fun _ => True) fun ω => ?_
  split_ifs with ok
  swap; · exact .ret False.elim
  obtain ⟨oE, hE⟩ := M.hy fun j => ∑ i, P.P1.φ ω j i * aeval (P.P1.ξ ω j) (P.L1.row om i)
  refine .round (fun i r => (P.L2.row oE r).eval (P.p2.x i), fun _ => True) fun ωE => ?_
  split_ifs with okE
  swap; · exact .ret False.elim
  refine .round (fun j => ∑ i, P.PE.φ ωE j i * aeval (P.PE.ξ ωE j) (P.L2.row oE i)) fun _ => front.bind fun s hs =>
    (P.L1.rd_win O.e1 (P.W s) om _).bind fun f hf => ?_
  set Bw := fun p => P.L1.B.wt f.1 (P.W s p)
  refine .round (P.L1.hh Bw om) fun c => ?_
  split_ifs with z
  swap; · exact .ret False.elim
  obtain ⟨G, G1, G2⟩ := P.L1.gpoly (P.P1.φ ω) P.u0 (fun j => g2 (O1.hξ ω ok j)) d1 (P.L1.psi Bw c.1) c.2 (O.hZ _ z) O.h2
  have mg := P.L1.merged (π := (1, P.L1.row om)) (σ0 := 0) (x := id) (v := fun x i => (P.L1.row om i).eval x) (S := univ)
    (fun j => g2 (O1.hξ ω ok j)) (O.hZ _ z) O.h2 (nrm_le.2 ⟨by simp, d1⟩) (fun j => by simp [Fit]) _ _ G1
    (fun _ _ _ _ => id) (fun _ _ => mem_Ag.2 (by simp)) M.hF fun x _ => G2 x
  obtain ⟨o2, rfl, rfl⟩ := M.hG G G1 oE
  set t : C1 F K R J Ω ι b n := ⟨(fun i r => (P.L1.row om r).eval (P.p1.x i), fun _ => True), ω, Bw, P.L1.hh Bw om, c.1, c.2⟩
  refine .round (fun i r => (P.L2.row o2 (.inr r)).eval (P.p2.x i), fun _ => True) fun ωL => ?_
  split_ifs with okL
  swap; · exact .ret False.elim
  refine .round (fun j => ∑ i, P.PL.φ ωL j i * aeval (P.PL.ξ ωL j) (P.L2.row o2 i)) fun Q => ?_
  set o := fun s => P.p1.ix (Q s)
  refine .round (fun s => P.T1 t 0 (o s)) fun gm => (helper t o gm O.e6 O.hr O.hφ).compl.bind fun e he =>
    (P.L2.rd_win O.e1 (P.W2 t o gm) o2 _).bind fun f2 hf2 => ?_
  set B2 := fun p => P.L2.B.wt f2.1 (P.W2 t o gm p)
  refine .round (P.L2.hh B2 o2) fun ζ => ?_
  split_ifs with z2
  swap; · exact .ret False.elim
  refine .round (∑ i, P.L2.psi B2 ζ i * aeval (th P.L2.T ζ) (P.L2.row o2 i)) fun c2 => ?_
  choose zz z3 z4 using fun k => P.L2.zpoly (ξ := P.ξ2 ωE ωL) (P.φ2 ωE ωL) P.u0
    (Sum.rec (fun j => g2 (O.hE _ okE j)) fun j => g2 (O.hL _ okL j))
    (fun i => Nat.le_of_succ_le_succ ((P.L2.row_deg o2 i).trans M.k2.1)) (P.L2.psi B2 ζ) (c2 k) (g2 (O.hZ _ z2))
  refine .round zz fun Q2 => .ret fun ⟨a0, a1, _, a3, _⟩ => ⟨rfl, hf (hs a0) ▸ P.L1.hh_ck M.k1.2 Bw om, fun _ => trivial, he a3,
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
lemma nth_eq {r : ℕ} (f : Fin r → R) {t : ℕ} (h : t < r * (b * n)) (g : ℕ → K) {om : Pl R b n → K}
    (e : ∀ i c j, om (f i, c, j) = g (b * n * i + (b * j + c))) : nth F f t om = g t := by
  have p : 0 < b * n := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt h)
  rw [nth, dif_pos ⟨Nat.div_lt_of_lt_mul (by rwa [mul_comm]), Nat.mod_lt _ (Nat.pos_of_mul_pos_right p),
    Nat.div_lt_of_lt_mul (Nat.mod_lt _ p)⟩, LinearMap.proj_apply, e]
  dsimp only
  rw [← Nat.mod_mul_right_mod t b n, Nat.div_add_mod, Nat.div_add_mod]
lemma lt_ceil {t a g : ℕ} (p : 0 < g) (h : t < a) : t < (a + g - 1) / g * g := by
  have := Nat.lt_mul_div_succ (a + g - 1) p; rw [mul_add, mul_comm] at this; omega
variable [Algebra (ZMod 2) F] [Algebra (ZMod 2) K] [IsScalarTower (ZMod 2) F K] {s : ByteVerifier.Sh} (E : Env F K U s) (H : s.Cert)
  (k : s.Kmid < 2 ^ 32) {front : X → Pt S0} {ck : S0 → Prop} {val : S0 → K} {W : S0 → Pl (Fin s.RD) s.mu s.J → U → K}
include H k in
theorem Env.complete (st : X) (om) (hf : Wins (fun o => ck o → val o = E.L1.tv (W o) om) (front st)) :
    Wins id ((E.t3 front ck val W).tree s.eps fun x g a _ => g → x = st ∧ a) := by
  obtain ⟨t, εp, εg, La, kl, La2, k2, O1, O2, -⟩ := E.oks H (front := front) (ck := ck) (val := val) (W := W)
  obtain ⟨_, _, _, _, ⟨⟨a1, a2, -⟩, -⟩, -⟩ := H
  have kp : (E.t3 front ck val W).κp = s.Kmid := by rw [T3.κp, E.hK]; rfl
  have m3 : 0 < s.G2 := Nat.mul_pos (Nat.two_pow_pos _) a2
  refine T3.complete O2 O1 ⟨?_, ?_, by rwa [kp, cardF E.hF], fun y => ?_, fun G d oE => ?_⟩ st om hf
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
#print axioms CommitFirst.T3.complete
#print axioms CommitFirst.Env.complete
