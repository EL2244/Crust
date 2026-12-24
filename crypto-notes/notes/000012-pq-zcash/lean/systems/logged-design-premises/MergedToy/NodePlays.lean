import Join.SingleSlotProves
/-! The one-slot node as a strategy: each message is a function of the coins before it, and the logged value evaluates the word. -/
open Finset Polynomial Classical Module
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option maxRecDepth 4000
namespace LoggedLedger
open TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car ClaimLayer.LayerProofs LoggedLedger.Frame TapeTheorems.NodeRounds.Sys
theorem Pack.lone_value {F B K' K J I A1 A2 T2 E σ Q I' : Type} [Field F] [Field B] [Field K'] [Field K] [Algebra F B] [Algebra F K]
    [Algebra B K'] [Fintype K] [Fintype J] [Fintype I] [Fintype A1] [Fintype A2] [Fintype T2] [Fintype E] [Fintype σ] [Fintype Q] [Fintype I']
    {S : NodeRounds.Sys F B K J I A1 A2 T2 E σ Q} {P : Pack F B I J I' S.k S.Dom} (c : Fin S.cb) (h : P.OK S) (W : S.Rows) (f : I' → B[X])
    (pd : ∀ i, (f i).natDegree ≤ P.μ * S.k - 1) (pc : ∀ i j, P.y.cmp (f i) j = vp (W (P.rw (i, j)))) (ψ : I' → K'[X]) (hψ : ∀ i, (ψ i).natDegree ≤ S.r) (Γ)
    (eq : S.Eqs W c Γ 0) (ρ2) : ∃ P1 P', ∀ ρ3, ∃ P2, ∀ x2, ∃ v Jp, ∀ ρ5, ∃ g', ∀ ρ6,
      P.Lone S c ((S.Gh (S.G2 Γ ρ2.1 ρ3.1 x2)).eval ρ5.2) (fun i p => (f i).eval p.1) ψ (∑ i, ψ i * (f i).map (algebraMap B K')) ρ2 P1 P'
        (∑ a, ∑ t, ρ2.2.1 a * S.word W c a t * ρ2.2.2 t) ρ3 P2 x2 v Jp ρ5 g' ρ6 := by
  have k := h.ok
  obtain ⟨P1, a1, b1⟩ := pfP1 k W c Γ ρ2.1
  obtain ⟨P', a2, b2⟩ := pfP' k W c ρ2.2.2
  refine ⟨P1, P', fun ρ3 => ?_⟩
  obtain ⟨P2, a3, b3⟩ := pfP2 k W c Γ ρ2.1 ρ2.2.2 ρ3.1 ρ3.2
  refine ⟨P2, fun x2 => ⟨S.rr W c ρ3.1 x2, _, fun ρ5 => ⟨_, fun ρ6 => ⟨a1, a2, a3, GS_deg _ _, by simp [b1, sumΦ k, eq _],
    by rw [← sumΦ' k]; simp only [b2], by simp only [b1, b2, b3, sum_add_distrib, mul_sum], ?_, eval_mul,
    (show fold S W (fun x => S.ex2 (fun a b => S.co c a b x) ρ3.1 x2) = S.rr W c ρ3.1 x2 from
      funext fun n => by simp only [fold, rr, cell, ex2_sum]) ▸ Pack.complete h W f pd pc ψ hψ _ ρ5.1 ρ6⟩⟩⟩⟩
  simp only [coef, b3, Φ, Φ', form, add_mul, sum_add_distrib, mul_sum, mul_assoc, add_assoc]
namespace NarrowNodeRig.Rig
variable {B K' K1 ι : Type} {C : Car} [Field B] [Field K'] [Algebra F2 B] [Algebra F2 C.K] [Algebra B C.K] [Algebra B K']
  [Algebra K' C.K] [IsScalarTower B K' C.K] [IsScalarTower F2 B C.K] [Fintype B] [Fintype K'] [Fintype ι] [Field K1] [Algebra B K1]
  [Algebra K1 C.K] [IsScalarTower B K1 C.K] [Fintype K1] {T : Rig B K' C.K ι} {κ1 : Basis (Fin 4) B K1} {ch ev c0 D} {R : Kit (bytes C)} {id}
  (h : T.IsOne κ1 ch ev c0 D R id)
include h in
/-- bd ρ is the body for the coins ρ; its value in round i reads only the coins before i, and its columns read none. -/
theorem IsOne.plays (sp : Splits T.β T.lo1) (en : Function.Injective R.en) (hd : C.Hd) (Γ : T.N0.Gam) (W) (z : ∀ i j k, ¬ Used1 i → W ((i, j), k) = 0)
    (eq : (rebase (T.M1 T.co1) T.A.1).Eqs W (0 : Fin 1) Γ 0) : ∃ bd : (ℕ → C.Chal) → (bytes C).Body,
    (∀ ρ ρ' i, (∀ j < i, ρ j = ρ' j) → (bd ρ).τ i = (bd ρ').τ i) ∧ (∀ ρ ρ', (bd ρ).col = (bd ρ').col ∧ (bd ρ).salt = (bd ρ').salt ∧ (bd ρ).path = (bd ρ').path) ∧
    ∀ x : (bytes C).Rec, x.id = id → x.hd = hd → (∀ i ≤ 5, (x.st i).d = D.w.D R.h id ((bd fun i => (x.st i).ρ).τ i)) →
      ev (x.st 2).cl = ∑ a, ∑ t, (ch (x.st 1).ρ).2.1.2.1 a * (rebase (T.M1 T.co1) T.A.1).word W (0 : Fin 1) a t * (ch (x.st 1).ρ).2.1.2.2 t →
      x.nv c0 = R.en ((T.lone κ1 ch ev fun _ _ _ => Γ).nat hd c0 [] (x.past 5)) → (framed R D.w).sys.Check x (bd fun i => (x.st i).ρ) := by
  let Y := T.lone κ1 ch ev 0
  have ok : T.pack1.OK (Y.N hd) := {T.pack1ok with ok := rebase_ok (T.M1 T.co1) _ {T.N1ok with}}
  obtain ⟨f0, fd, fc⟩ := Pack.packs (S := Y.N hd) (P := T.pack1) ok.μ1 ok.ok.k1 _ (fun j => (natDegree_C_mul_X_pow_le _ _).trans
    (Nat.le_of_lt_succ j.2.2)) (fun j j' => by convert sp.dual _ _ j j') W
  let f := fun i => if Used1 i then f0 i else 0
  let F := fun p m => (f (Fin.ofNat _ (m / 68), Fin.ofNat _ m)).eval (T.pt (Fin.ofNat _ (p / 1024), Fin.ofNat _ p)).1
  obtain ⟨top, path, tr⟩ := trees R D.w id (fun p => R.h (D.w.encLeaf id (⟨zero 32, zero_len _⟩, T.wr (68 * 8 - 4) (504 ≤ back 8 ·) (F p)))) 10 1024 rfl
  let bd := fun t => T.body1 t F top path
  have oc : Y.orc (bd 0).col = fun i p => (f i).eval p.1 := funext₂ fun i p => by
    obtain ⟨p, rfl⟩ := T.pt.surjective p
    refine (T.rd_wr ..).trans ?_
    simp only [F, show Y.ix (T.pt p) = p.2 + 1024 * p.1 from congrArg (fun x => (finProdFinEquiv x).1) (T.pt.symm_apply_apply p)]
    rw [show (Fin.ofNat 8 _, Fin.ofNat 68 _) = i from Prod.ext (Fin.ext (show _ % _ = _ by omega)) (Fin.ext (show _ % _ = _ by omega)),
      show (Fin.ofNat 64 _, Fin.ofNat 1024 _) = p from Prod.ext (Fin.ext (show (_ + 1024 * _) / 1024 % _ = _ by omega))
        (Fin.ext (show (_ + 1024 * _) % _ = _ by omega))]
    split_ifs with u
    exacts [rfl, by rw [show f i = 0 from if_neg u, eval_zero]]
  have cp := fun ρ0 => Pack.lone_value (0 : Fin 1) ok W f (fun i => by
    unfold f; split_ifs; exacts [fd i, Nat.zero_le _]) (fun i j => by
      unfold f; split_ifs with u
      exacts [fc i j, ((congrArg _ (mul_zero _)).trans (map_zero _)).trans ((congrArg vp (z _ _ _ u)).trans (by simp [vp])).symm])
    (psi (Y.c1 ρ0)) (psi_le _) Γ eq
  choose P1 P' P2 v Jp g' ac using cp
  have ac0 := fun o a b c θ => ac o a b c θ default
  have θ0 := Y.d5 default
  have lt : ∀ {a b c d : ℕ}, a = 1 → b = 1640 → (c = 194 → a * b + c = 1833 + 1) ∧ (c = 128 → d ≤ a * b - 1 + (a * (c + 1) - 1) → d < 1767 + 1) := by
    rintro _ _ _ _ rfl rfl; omega
  choose c1 a1 using fun o => graded (nov_deg K1) (n := 1833 + 1) (((ClaimLayer.deg_lt_iff _ _).mp (ac0 o 0 0 0 θ0).tail.dg).elim
    (fun e => (congrArg _ e).trans_lt (Nat.succ_pos _)) (·.trans_eq ((lt (d := 0) rfl rfl).1 rfl)))
  choose c2 a2 using fun o r2 => graded (nov_deg C.K) (Nat.lt_succ_of_le ((ac0 o r2 0 0 θ0).d1.trans_eq (by simp [Y] : _ = 315)))
  choose c2' a2' using fun o r2 => values T.x1.injective ((ac0 o r2 0 0 θ0).d'.trans_eq (congrArg (· - 1) (Fintype.card_fin _)))
  let j2 := fun (n : ℕ) (a b : ℕ → C.K) j => if j < n then a j else b (j - n)
  have ja : ∀ n a b, ∀ i < n, j2 n a b (0 + i) = a i := fun n a b i l => by simp [j2, l]
  have jb : ∀ n a b i, j2 n a b (n + i) = b i := fun n a b i => by simp [j2]
  choose c3 a3 using fun o r2 r3 => graded (nov_deg C.K) (Nat.lt_succ_of_le ((ac0 o r2 r3 0 θ0).d2.trans_eq (by simp [Y] : _ = 630)))
  choose c4 a4 using fun o r2 r3 x2 => graded (degree_X_pow (R := C.K)) (n := 485) (Nat.lt_succ_of_le (ac0 o r2 r3 x2 θ0).dJ)
  choose c5 a5 using fun o r2 r3 x2 θ => graded (nov_deg B) (n := 1767 + 1) ((lt rfl rfl).2 rfl (ac0 o r2 r3 x2 θ).tail.dg')
  let tx := fun (ρ : ℕ → C.Chal) (i : ℕ) => let o := ρ 0; let r2 := Y.d2 (ρ 1); let r3 := Y.d3 (ρ 2); let x2 := Y.cK (ρ 3)
    [0, sym κ1 (c1 o), sym T.κ (j2 316 (c2 o r2) (c2' o r2)), sym T.κ (c3 o r2 r3),
      sym T.κ (j2 485 (c4 o r2 r3 x2) (ApprovalProof.pad (upL B T.A.1 (v o r2 r3 x2)))), c5 o r2 r3 x2 (Y.d5 (ρ 4))].getD i 0
  have tq : ∀ ρ ρ' i, (∀ j < i, ρ j = ρ' j) → tx ρ i = tx ρ' i := fun ρ ρ' i e => by
    rcases i with _ | _ | _ | _ | _ | _ | i <;> simp only [tx, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil]
    · rw [e 0 (by omega)]
    · rw [e 0 (by omega), e 1 (by omega)]
    · rw [e 0 (by omega), e 1 (by omega), e 2 (by omega)]
    · rw [e 0 (by omega), e 1 (by omega), e 2 (by omega), e 3 (by omega)]
    · rw [e 0 (by omega), e 1 (by omega), e 2 (by omega), e 3 (by omega), e 4 (by omega)]
  refine ⟨fun ρ => bd (tx ρ), fun ρ ρ' i e => ?_, fun _ _ => ⟨rfl, rfl, rfl⟩, ?_⟩
  · induction i with
    | zero => rfl
    | succ i ih => exact congrArg₂ Tau.next (ih fun j l => e j (by omega)) (congrArg (T.ms1 _) (tq _ _ _ e))
  rintro ⟨_, _, st, nv⟩ rfl rfl d hω (hn : nv c0 = _)
  refine (h.checks _ _ rfl tr d ?_).2.1
  let o := (st 0).ρ
  let r2 := Y.d2 (st 1).ρ
  let r3 := Y.d3 (st 2).ρ
  let x2 := Y.cK (st 3).ρ
  let θ := Y.d5 (st 4).ρ
  let t4 : ℕ → B := sym T.κ (j2 485 (c4 o r2 r3 x2) (ApprovalProof.pad (upL B T.A.1 (v o r2 r3 x2))))
  have := ac o r2 r3 x2 θ (Y.c8 (st 5).ρ)
  rw [← Function.leftInverse_invFun en (eval θ.2 _), ← pb_sym κ1 (L := 1834) (o := 0) (T.tx_ms1 1 _) le_rfl (a1 o) fun i _ => congrArg (c1 o) (zero_add i),
    ← pb_sym T.κ (L := 380) (T.tx_ms1 2 _) (by decide) (a2 o r2) (ja 316 _ (c2' o r2)),
    ← pb_sym T.κ (L := 380) (T.tx_ms1 2 _) le_rfl (a2' o r2) fun i _ => jb 316 (c2 o r2) _ i,
    ← pb_sym T.κ (L := 631) (o := 0) (T.tx_ms1 3 _) le_rfl (a3 o r2 r3) fun i _ => congrArg (c3 o r2 r3) (zero_add i),
    ← pb_sym T.κ (L := 2125) (T.tx_ms1 4 t4) (by decide) (a4 o r2 r3 x2) (ja 485 _ _),
    ← pb_sym (Basis.singleton (Fin 1) B) (L := 1768) (o := 0) (c := c5 o r2 r3 x2 θ) (a := T.tx1 5 (T.ms1 5 (c5 o r2 r3 x2 θ))) (fun y l => (T.tx_ms1 5 _ _ l).trans (by
      rw [sym, Basis.singleton_repr, Nat.div_one])) le_rfl (a5 o r2 r3 x2 θ) fun i _ => congrArg (c5 o r2 r3 x2 θ) (zero_add i),
    show ⇑(Basis.singleton (Fin 1) B) = fun _ => 1 from funext (Basis.singleton_apply _ _), ← oc,
    show (∑ a, ∑ t, r2.2.1 a * (Y.N _).word W (0 : Fin 1) a t * r2.2.2 t) = ev (st 2).cl from hω.symm,
    ← up_up (B := B) (v o r2 r3 x2) T.A⁻¹, inv_inv, ← show LinearMap.pi (T.ent 485) (T.tx1 4 (T.ms1 4 t4)) = upL B T.A.1 (v o r2 r3 x2) from
      funext fun n => (el_sym T.κ (L := 2125) (T.tx_ms1 4 t4) (by have := n.2; omega)).trans ((jb ..).trans (dif_pos n.2)),
    ← LinearMap.comp_apply, ← vL] at this
  show (T.lone κ1 ch ev 0).acc _ _ (R.dn (nv c0)) _ _ _
  rw [hn]
  exact this
end NarrowNodeRig.Rig
end LoggedLedger
