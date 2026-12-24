import Join.SheafStubBound
/-! Stage 1 with the ledger's constants drawn in the game: work factors and names in the mean. -/
open Finset BigOperators Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace LoggedLedger
open TapeTheorems TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car TapeTheorems.CompiledLine.Sys TapeTheorems.CompiledLine.Main TapeTheorems.Space
namespace Flat
variable {S : Sys} {B : Bind S} {M : Main S} {U : Flat B M} (ok : S.OK)
variable (U) in
/-- The budgets of Hyp. -/
structure Fix (_ : Flat B M) (Q T : ℕ) (Wd Ws : ℝ) : Prop where
  hQ : ∀ H, M.t.nq H ≤ Q
  QT : Q ≤ T
  hT : ∀ s, #(M.flds s) ≤ T
  (Wd0 : 0 < Wd) (Ws0 : 0 < Ws)
variable (U) in
/-- The two finders' chances less what their work factors allow. -/
noncomputable def excess (T Wd Ws : ℝ) : ℝ :=
  (((sp M).MeanU fun H tp => ind (U.Dev H tp)).toReal - T / Wd * ((sp M).MeanU fun H tp => 1 + along H tp U.dv).toReal) +
  (((sp M).MeanU fun H tp => ind (U.Solved H tp)).toReal - T / Ws * ((sp M).MeanU fun H tp => 2 + along H tp U.ex).toReal)
theorem spill (A : M.Run → (M.Fork → List M.Run) → Prop) {g} {u c : ℝ} (g0 : ∀ H tp, 0 ≤ g H tp)
    (mono : ∀ H tp tp', (∀ s, tp s <+: tp' s) → A H tp → A H tp') (u0 : 0 ≤ u) (hc : ∀ n, (sp M).Mean n g ≤ c) (n) :
    (sp M).Mean n (fun H tp => ind (A H tp)) ≤ u * c + (((sp M).MeanU fun H tp => ind (A H tp)).toReal - u * ((sp M).MeanU g).toReal) := by
  have a := (ENNReal.ofReal_le_iff_le_toReal (((sp M).MeanU_le (fun H tp => ind_nonneg (A H tp)) fun n => ((sp M).Mean_mono n fun _ _ _ =>
    ind_le_one _).trans_eq ((sp M).Mean_run n _)).trans_lt ENNReal.ofReal_lt_top).ne).1
    ((sp M).le_MeanU (fun H tp => ind_nonneg (A H tp)) (fun H tp tp' p => ind_mono (mono H tp tp' p)) n)
  have b := mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal (((sp M).Mean_nonneg 0 g0).trans (hc 0)) ((sp M).MeanU_le g0 hc)) u0
  linarith
include ok
/-- bound with no work factor assumed. -/
theorem bound' {Q T : ℕ} {Wd Ws m : ℝ} (h : U.Fix Q T Wd Ws) (m0 : 0 ≤ m)
    (hm : ∀ id, U.ty id → ∀ i ≤ S.last id, (1 / 2) ^ S.b id i * charge T Wd Ws id i ≤ m) :
    M.law.P U.Win ≤ M.law.P U.Short + M.law.P (fun H => ¬ M.Clash H ∧ ¬ M.Read H) +
      (1.5 * Q * T / Fintype.card S.Link + T / Wd + 2 * (T / Ws)) + m * M.law.E (fun H => M.t.nq H) + U.excess T Wd Ws := by
  have cd := fun n => mean_along (U := U) n fun s => (costs ok n s).1
  have cx := fun n => mean_along (U := U) n fun s => (costs ok n s).2
  have w1 := spill (U.Dev) (g := fun H tp => 1 + along H tp U.dv) (fun _ _ => add_nonneg zero_le_one (along_ge U.ge0.1).1)
    (fun H tp tp' => Dev.mono) (div_nonneg T.cast_nonneg h.Wd0.le) (cd · 1)
  have w2 := spill (U.Solved) (g := fun H tp => 2 + along H tp U.ex) (fun _ _ => add_nonneg zero_le_two (along_ge U.ge0.2).1)
    (fun H tp tp' => Solved.mono ok) (div_nonneg T.cast_nonneg h.Ws0.le) (cx · 2)
  have bu : ∑ s, M.reach s * _ ≤ m * M.law.E _ := M.t.budget' S.oracle m (U.wt (charge T Wd Ws)) fun s => by
    by_cases e : ∃ H π, U.At s H π
    · obtain ⟨H, π, e⟩ := e
      have := hm _ (U.out_ok _ _ e.2.1).2.1 _ e.2.2.1
      rw [e.wt, e.2.2.2]; revert this; cases M.rnd s <;> exact id
    · rw [Flat.wt, pick, dif_neg fun ⟨_, _, _, x, _⟩ => e ⟨_, _, x⟩]; exact (mul_zero _).trans_le m0
  have b : ∀ n, (sp M).Mean n (fun H tp => ind (∃ e ∈ M.t.log H, U.BadAt tp e.1 e.2)) ≤ ∑ s, M.reach s * U.wt eps s := fun n =>
    (Law.E_comm _ _ _).trans_le (Law.E_le _ fun v => (M.t.union S.oracle (U.BadAt (un v))).trans (sum_le_sum fun s _ =>
      mul_le_mul_of_nonneg_left (bad_small ok s) (Tree.reach_nonneg _ _ s)))
  rw [show ∑ s, M.reach s * U.wt (charge T Wd Ws) s = ∑ s, M.reach s * U.wt eps s + T / Wd * ∑ s, M.reach s * U.wt (fun _ _ => 1) s +
      T / Ws * ∑ s, M.reach s * U.wt (fun id i => ind (i = 0) * (S.ℓ id + 1)) s by
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    unfold wt charge; cases pick _ <;> simp only [Option.elim] <;> ring] at bu
  generalize ∑ s, M.reach s * U.wt eps s = N0, ∑ s, M.reach s * U.wt (fun _ _ => 1) s = N1,
    ∑ s, M.reach s * U.wt (fun id i => ind (i = 0) * (S.ℓ id + 1)) s = N2 at *
  have cl := M.clash_prob Q T h.hQ h.hT h.QT
  refine le_of_forall_pos_le_add fun δ δ0 => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt ((0 + N1 + (0 + N2)) / δ)
  have n0 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have k := (sp M).Mean_mono (n + 1) fun H tp len => point (U := U) (H := H) ok n0 len
  rw [Mean_add, Mean_add, Mean_add, Mean_add, Mean_add, Mean_add, Mean_div, Mean_add, Mean_run, Mean_run, Mean_run, Mean_run] at k
  have := k.trans (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add le_rfl cl) (b _)) (w1 _)) (w2 _))
    ((div_le_div_of_nonneg_right (add_le_add (cd _ 0) (cx _ 0)) n0.le).trans ((div_le_iff₀' n0).mpr
    ((div_le_iff₀ δ0).mp (hn.le.trans (Nat.cast_le.mpr n.le_succ))))))
  refine le_trans this ?_
  change M.law.P U.Short + M.law.P _ + _ + _ + _ + _ + _ ≤ _
  unfold excess
  linarith
end Flat
open WitnessLedger WitnessLedger.Par Prog
variable {C : Car} {B K4 K1 Cp : Type} [Field B] [Algebra NodeRounds.F2 B] [Algebra NodeRounds.F2 C.K] [Algebra B C.K] [IsScalarTower NodeRounds.F2 B C.K]
  [Fintype B] [Field K4] [Algebra B K4] [Algebra K4 C.K] [IsScalarTower B K4 C.K] [Fintype K4] [Field K1] [Algebra B K1]
  [Algebra K1 C.K] [IsScalarTower B K1 C.K] [Fintype K1] [Fintype Cp] {Z : Sponge B C.K Cp}
  {R R0 : Kit C} {F : Fmt R.sys} {is : F.Is} {P : Par R.sys.Hash} {Y : Bytes R0.sys Z}
theorem stage1_block' (Γ : Game is P) {k} (s : Γ.Stage1 k) {A : Type} [Fintype A] (Λ : Seals Γ.toReads A (1 / 2 ^ 133))
    (lab : 2 ^ 256 ≤ Fintype.card Λ.V.Lab) {r : NRow} (kit : r.Holds) {π ap} (built : R.Built K4 K1 Y r π ap)
    (pay : ∀ id b l, Γ.typed id b l → ¬ ap id) {c : CRow} (row : c.Holds) {T : ℕ} (hT : (T : ℝ) ^ 10 ≤ 2 ^ c.bits)
    (lazy : Λ.V.Lazy Λ.Done Γ.p (fun _ => none) T) (work : s.flat.Fix Γ.Q T (c.W 60) (c.W 62)) :
    Γ.M.law.P (fun H => Γ.ledgerGame.Acc H ∧ Γ.ledgerGame.Three H) + c.c * (T + 1) ^ 2 / 2 ^ 256 + 1 / 2 ^ 69 ≤
      c.level + (s.flat.excess T (c.W 60) (c.W 62) + (Γ.M.law.P Γ.ShortCol - c.ch * T / 2 ^ 127)) := by
  obtain ⟨-, t0, t1, m1, c0, mx, tot⟩ := row
  have ok := (built.ok kit).sys
  have le : (T : ℝ) ≤ c.T1 := le_of_pow_le_pow_left₀ (by norm_num) t0 (hT.trans t1)
  have m0 : 0 ≤ c.m := le_trans (by positivity) m1
  have w1 := work.Wd0
  have w2 := work.Ws0
  have a : Γ.M.law.P (fun H => Γ.ledgerGame.Acc H ∧ Γ.ledgerGame.Three H) ≤ Γ.M.law.P Γ.ShortCol + _ + _ + _ + _ := Flat.bound' ok work m0 fun id ⟨_, _, ty⟩ i l => by
    obtain ⟨-, -, z⟩ := (built.sized kit).leaves id (s.leaf id)
    rw [if_neg (pay _ _ _ ty)] at z
    obtain ⟨-, z1 : _ = 6, z2 : _ ≤ 8, z3 : _ ≤ 65536, z⟩ := z
    obtain ⟨z4 : _ ≤ εL i, z5 : bL i ≤ _⟩ := z i (l.trans z1.le)
    have e0 := ok.ε0 id i
    have := ind_nonneg (i = 0)
    refine le_trans (mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num) z5) (add_le_add (add_le_add ?_ ?_) ?_)
      (by unfold Flat.charge Flat.eps; positivity) (by positivity)) (mx i (l.trans z1.le))
    · rw [Flat.eps, z1]
      refine mul_le_mul ?_ z4 e0 (by positivity)
      split_ifs; exacts [by exact_mod_cast z2, Nat.cast_one.le]
    · rw [mul_one]; gcongr
    · refine mul_le_mul (by gcongr) ?_ (by positivity) (by positivity)
      unfold ind; split_ifs; exacts [by rw [one_mul]; exact_mod_cast Nat.succ_le_succ z3, (zero_mul _).le]
  have a2 := Law.P_mono Γ.M.law (A := fun H => ¬ Γ.M.Clash H ∧ ¬ Γ.M.Read H) fun _ h => Γ.misread h.2
  have a3 := Γ.kappa Λ (by positivity) m0 lazy
  have l1 : (2 : ℝ) ^ 256 ≤ Fintype.card Λ.V.Lab := by exact_mod_cast lab
  have l2 : (2 : ℝ) ^ 256 ≤ Fintype.card C.Link := by exact_mod_cast built.lk
  have q : (Γ.Q : ℝ) ≤ c.T1 + 1 := (Nat.cast_le.mpr work.QT).trans (by linarith)
  have b1 : 2 * (T + 1 : ℝ) ^ 2 / Fintype.card Λ.V.Lab ≤ 2 * (c.T1 + 1) ^ 2 / 2 ^ 256 := by gcongr
  have b2 : 1.5 * (Γ.Q : ℝ) * T / Fintype.card C.Link ≤ 1.5 * (c.T1 + 1) * (c.T1 + 1) / 2 ^ 256 := by gcongr; linarith
  have b3 : c.ch * (T : ℝ) / 2 ^ 127 + T * c.m + T / c.W 60 + 2 * (T / c.W 62) + c.c * (T + 1) ^ 2 / 2 ^ 256 ≤
    c.ch * c.T1 / 2 ^ 127 + c.T1 * c.m + c.T1 / c.W 60 + 2 * (c.T1 / c.W 62) + c.c * (c.T1 + 1) ^ 2 / 2 ^ 256 := by gcongr
  rw [max_eq_left m1] at a3
  linarith
theorem stage1_calls' (X : Bare is P) (Λ : Seals X.toReads X.X.A (1 / 2 ^ 133)) {em} (beside : X.X.Beside Λ.V em)
    (lab : 2 ^ 256 ≤ Fintype.card Λ.V.Lab) {r : NRow} (kit : r.Holds) (K0 : r.K = 0) {π ap} (built : R.Built K4 K1 Y r π ap)
    (pay : ∀ id b l, X.typed id b l → ¬ ap id) {k} (cls : ∀ id b l, X.typed id b l → F.cls id = k) {c : CRow} (row : c ∈ crows) {T : ℕ}
    (hT : (T : ℝ) ^ 10 ≤ 2 ^ c.bits) (fields : X.Fd ≤ 8 * T) : let Γ := (X.whole.reading Λ em).game
    let U := (X.stage1 Λ em (no_node (built.sized kit) K0) cls).flat; U.Fix X.Q T (c.W 60) (c.W 62) →
    X.p.val X.X.μ (fun tr o => ind (X.Broken tr (Λ.v9 (tr ∘ em) id (X.toReads.whole o)))) (fun _ => none) + 1 / 2 ^ 69 ≤
      c.level + (U.excess T (c.W 60) (c.W 62) + (Γ.M.law.P Γ.ShortCol - c.ch * T / 2 ^ 127)) := by
  intro Γ U work
  have a := stage1_block' Γ _ Λ lab kit built pay (crows_hold.2 c row).1 hT ((X.whole.lazy Λ em beside).mono work.QT) work
  have b : X.p.val _ (fun tr o => ind (X.Broken tr (Λ.v9 (tr ∘ em) (Λ.read (tr ∘ em)) (X.toReads.whole o)))) _ ≤ _ +
      (X.Q : ℝ) * ((X.Fd + X.Q : ℕ) / Fintype.card C.Link) := (Wp.val_track X.X.μ (fun _ => X.toReads.whole)
      (fun tr o => ind (X.Broken tr (Λ.v9 (tr ∘ em) (Λ.read (tr ∘ em)) o))) X.p _).ge.trans
    ((Wp.val_track X.X.μ _ (fun tr o => ind (X.Broken tr o)) X.whole.p _).ge.trans (X.whole.reading Λ em).real)
  simp only [X.broken_read] at b
  have := work.QT
  have q : (X.Q : ℝ) ≤ T + 1 := by exact_mod_cast (by omega : X.Q ≤ T + 1)
  have f : ((X.Fd + X.Q : ℕ) : ℝ) ≤ 9 * (T + 1) := by exact_mod_cast (by omega : X.Fd + X.Q ≤ 9 * (T + 1))
  have lk : (2 : ℝ) ^ 256 ≤ Fintype.card C.Link := by exact_mod_cast built.lk
  have c : (X.Q : ℝ) * ((X.Fd + X.Q : ℕ) / Fintype.card C.Link) ≤ (T + 1) * (9 * (T + 1) / 2 ^ 256) := by gcongr
  rw [(crows_hold.2 _ row).2] at a
  linarith [show (T + 1 : ℝ) * (9 * (T + 1) / 2 ^ 256) = 9 * (T + 1) ^ 2 / 2 ^ 256 by ring]
open WitnessLedger.Real LoggedLedger.Frame in
/-- stage1_spec in the mean over ν. -/
theorem stage1_mean {Bs Ks K' Yy J L Ω Bk : Type} [Field Ks] [Fintype Ks] [Algebra Seal.F2 Ks] [Field Bs] [Fintype Bs] [Algebra Bs Ks] [Field K']
    [Fintype K'] [Algebra Seal.F2 K'] [CharP K' 2] [Fintype Yy] [DecidableEq Yy] [Fintype J] [Field L] [Fintype Ω] (ν : Law Ω)
    (R : Ω → Kit (bytes C)) (V : Ω → Side L) {R0 : Ω → Kit (bytes C)} {Y : ∀ a, Bytes (R0 a).sys Z} {fill gap lM mid cgap lO lI lC lS dep plc nx g} :
    let w := Wire.std C (fun _ => false) fill gap lM mid cgap lO lI lC lS dep plc nx g
    ∀ (G : ∀ _a, _) (X : ∀ a, Told (framed_is (R a) w) (V a).par (G a)) (Θ : ∀ a, Closer Bs Ks K' Yy J (X a).toReads (G a) Bk) (r : NRow)
      (kit : r.Holds) (K0 : r.K = 0) (π ap) (built : ∀ a, (framed (R a) w).Built K4 K1 (Y a) r π ap) (c : CRow) (T : ℕ),
    (∀ a id b l, (X a).typed id b l → ¬ ap id) → c ∈ crows → (T : ℝ) ^ 10 ≤ 2 ^ c.bits → (∀ a, (X a).Fd ≤ 8 * T) →
    let Γ := fun a => ((X a).bare.whole.reading (Θ a).seals (Θ a).call).game
    let U := fun a => ((X a).bare.stage1 (Θ a).seals (Θ a).call (k := false) (no_node ((built a).sized kit) K0) fun _ _ _ _ => rfl).flat
    (∀ a, (U a).Fix (X a).Q T (c.W 60) (c.W 62)) → ν.E (fun a => (U a).excess T (c.W 60) (c.W 62)) ≤ 0 →
    ν.E (fun a => (Γ a).M.law.P (Γ a).ShortCol) ≤ c.ch * T / 2 ^ 127 → ν.E (fun a => (X a).p.val (fun _ => (G a).μ) (fun tr o => ind ((X a).bare.Broken tr
      ((Θ a).seals.v9 (tr ∘ (Θ a).call) id ((X a).toReads.whole o)))) fun _ => none) + 1 / 2 ^ 69 ≤ c.level := by
  intro w G X Θ r kit K0 π ap built c T pay row hT fields Γ U fix work names
  have a := ν.E_mono fun a => stage1_calls' (C := bytes C) (X a).bare (Θ a).seals (Θ a).beside (built a).lk kit K0 (built a) (pay a)
    (fun _ _ _ _ => rfl) row hT (fields a) (fix a)
  simp only [sub_eq_add_neg, Law.E_add, Law.E_const] at a
  exact a.trans (add_le_of_nonpos_right (add_nonpos work (add_neg_le_iff_le_add.mpr (names.trans_eq (zero_add _).symm))))
end LoggedLedger
