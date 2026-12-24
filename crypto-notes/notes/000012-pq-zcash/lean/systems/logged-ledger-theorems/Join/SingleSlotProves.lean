import Join.FourSlotProves
import Join.SingleSlotNode
/-! The one-slot node proves: from rows that solve the slots to a body on bytes that passes Check, against any answers. -/
open Finset Polynomial Classical Module
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4000
namespace LoggedLedger.NarrowNodeRig
open TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car ClaimLayer.LayerProofs LoggedLedger.Frame TapeTheorems.NodeRounds.Sys
namespace Rig
variable {B K' K1 ι : Type} {C : Car} [Field B] [Field K'] [Algebra F2 B] [Algebra F2 C.K] [Algebra B C.K] [Algebra B K']
  [Algebra K' C.K] [IsScalarTower B K' C.K] [IsScalarTower F2 B C.K] [Fintype B] [Fintype K'] [Fintype ι] [Field K1] [Algebra B K1]
  [Algebra K1 C.K] [IsScalarTower B K1 C.K] [Fintype K1] (T : Rig B K' C.K ι)
noncomputable def ms1 (i : ℕ) (t : ℕ → B) : (bytes C).Msg := ((T.wr (68 * nb1 i - 4) (z1 i) (t ∘ back (nb1 i)), 0), 0, [])
theorem tx_ms1 (i t y) (l : y < ln1 i) : T.tx1 i (T.ms1 i t) y = t y := by
  have : ln1 i ≤ 68 * nb1 i - 4 := by unfold ln1 nb1; split <;> decide
  have b := (back_spot (n := nb1 i) (y := y) (by omega)).2
  exact (T.rd_wr ..).trans ((if_pos ⟨by unfold spot; split_ifs <;> omega, by unfold z1; omega⟩).trans (congrArg t b))
def Used1 (i : Fin 8 × Fin 68) : Prop := 68 * i.1.1 + i.2.1 < 68 * 8 - 4 ∧ ¬ 504 ≤ back 8 (68 * i.1.1 + i.2.1)
theorem used1 (z : (Cell 31 × Fin 4) ⊕ Fin 128) : Used1 (row1 (pc (z.map id some))).1.1 := by
  have k : (pc (z.map id some)).2.1 < 126 := by
    rcases z with x | x; exacts [show 4 * _ + _ < _ by omega, show 4 * 31 + _ / 64 < _ by omega]
  simp only [Used1, row1, Fin.val_ofNat]
  generalize pc (z.map id some) = a at *
  have l : 4 * a.2.1 + a.1.1 / 16 < 504 := by omega
  generalize 4 * a.2.1 + a.1.1 / 16 = y at *
  obtain ⟨a1, a2⟩ := back_spot (n := 8) (y := y) (by omega)
  rw [show 68 * (spot 8 y / 68 % 8) + spot 8 y % 68 = spot 8 y by omega, a2]
  unfold spot; split_ifs <;> omega
variable {T} {κ1 : Basis (Fin 4) B K1} {ch ev c0 D} {R : Kit (bytes C)} {id} (h : T.IsOne κ1 ch ev c0 D R id)
variable (T) in
noncomputable def body1 (t f : ℕ → ℕ → B) (top : ℕ → Wd 64) (path : ℕ → List (Wd 64)) : (bytes C).Body :=
  ⟨([], [], none), (([], 0, 0), (T.ms1 0 fun y => rdS T.sy (top (y / 32)).1 (y % 32)).1.1, 0, []), fun i => T.ms1 i (t i),
    fun p => T.wr (68 * 8 - 4) (504 ≤ back 8 ·) (f p), fun _ => ⟨zero 32, zero_len _⟩, path⟩
/-- The roots of such a body have depth 0. -/
theorem IsOne.checks_flat (t f) {top path} {x : (bytes C).Rec} (e : x.id = id) : let b := T.body1 t f top path
    (∀ p, (path p).length = 10 ∧ climbH R.h (D.w.encNode id) 0 (R.h (D.w.encLeaf id (b.salt p, b.col p))) p (path p) = top (p / 1024)) →
    (∀ i ≤ 5, (x.st i).d = D.w.D R.h id (b.τ i)) → (T.lone κ1 ch ev 0).acc x.hd b.col (R.dn (x.nv c0)) (b.τ 5) (x.past 5) (x.st 5).ρ →
    (h.nf.lay h.h).Range x ∧ (framed R D.w).sys.Check x b ∧ ∃ u, (h.nf.lay h.h).Shows x u (fun _ => []) b := by
  intro b tr d a
  have l := h.last.1
  have g : ∀ i ≤ R.sys.last id, (x.st i).d.2 = 0 ∧ (x.st i).d.1.length = 64 := fun i y => by
    rw [d i (y.trans l.le)]; cases i <;> simp [Wire.D, Std.w, Wire.std, Wire.hb, h.fmt.1, Body.τ, Wire.place, b, body1, ms1]
  have s : (h.nf.lay h.h).Shows x (Sum.elim (fun z => Nat.casesOn (motive := fun _ => ℕ → B) z.1.1 (fun y => rdS T.sy (top (y / 32)).1 (y % 32))
      (fun j => t (j + 1)) (back (nb1 z.1) z.2.1)) fun z => f (T.en1 ch x z.1) z.2.1) (fun _ => []) b :=
    ⟨fun i y => (congrArg Prod.fst (g i y).1).symm, rfl, Prod.ext rfl (Prod.ext ((T.wr_def ..).trans (congrArg (byts T.sy) (by
      rw [NodeFmt.sg, dif_pos (Nat.succ_pos _)]; rfl))) (Prod.ext (congrArg Prod.snd (g 0 (Nat.zero_le _)).1).symm rfl)), fun i y =>
      Prod.ext (Prod.ext ((T.wr_def ..).trans (congrArg (byts T.sy) (by rw [NodeFmt.sg, dif_pos (Nat.succ_lt_succ y)]; rfl))) rfl)
        (Prod.ext (congrArg Prod.snd (g _ y).1).symm rfl), fun _ => Prod.ext rfl (T.wr_def ..)⟩
  refine ⟨fun i y => ⟨(congrArg Prod.fst (g i y).1).trans_le (Nat.zero_le _), (g i y).2⟩, ?_, _, s⟩
  subst e
  refine ⟨fun i y => d i (y.trans l.le), fun p m => ⟨(tr p).1.trans h.last.2.symm, (tr p).2.trans ?_⟩,
    (h.acc x b rfl).mpr ⟨⟨h.nf.shape (ys := fun _ => []) s.y s.rt s.m _ _ l.ge, (h.reads s).2⟩, a⟩⟩
  obtain ⟨q, rfl⟩ := (h.nf.en_pos x p rfl).mp m
  have : h.nf.en x q / 1024 < 64 := Nat.div_lt_of_lt_mul (Fin.is_lt _)
  refine Eq.trans ?_ (congrFun₂ h.cap _ _).symm
  refine (Equiv.eq_symm_apply _).mpr (funext fun o => ((T.tx_ms1 0 _ _ (show _ < 2048 by omega)).trans ?_).symm)
  rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt o.2, Nat.mul_add_mod, Nat.mod_eq_of_lt o.2, add_zero]; rfl
theorem IsOne.checks (t f) {top path} {x : (bytes C).Rec} (e : x.id = id) : let b := T.body1 t f top path
    (∀ p, (path p).length = 10 ∧ climbH R.h (D.w.encNode id) 0 (R.h (D.w.encLeaf id (b.salt p, b.col p))) p (path p) = top (p / 1024)) →
    (∀ i ≤ 5, (x.st i).d = D.w.D R.h id (b.τ i)) → (T.lone κ1 ch ev 0).acc x.hd b.col (R.dn (x.nv c0)) (b.τ 5) (x.past 5) (x.st 5).ρ →
    (h.nf.lay h.h).Range x ∧ (framed R D.w).sys.Check x b ∧ ∃ u ys, (h.nf.lay h.h).Shows x u ys b := by
  intro b tr d a
  exact (h.checks_flat t f e tr d a).imp_right (.imp_right fun ⟨u, s⟩ => ⟨u, _, s⟩)
theorem IsOne.proves_flat (sp : Splits T.β T.lo1) (en : Function.Injective R.en) (cl : C.K → C.Cl) (ec : ∀ ω, ev (cl ω) = ω)
    (hd : C.Hd) (Γ : T.N0.Gam) (W) (z : ∀ i j k, ¬ Used1 i → W ((i, j), k) = 0) (eq : (rebase (T.M1 T.co1) T.A.1).Eqs W (0 : Fin 1) Γ 0)
    (G : List (bytes C).Step → (bytes C).Dig → C.Cl → C.Link × C.Chal) : ∃ (x : (bytes C).Rec) (b : _), x.id = id ∧ x.hd = hd ∧
    (∀ i ≤ 5, ((x.st i).lk, (x.st i).ρ) = G (x.past i) (x.st i).d (x.st i).cl) ∧ (∀ i, 5 < i → x.st i = x.st 0) ∧
    (∀ s, x.nv s = R.en ((T.lone κ1 ch ev fun _ _ _ => Γ).nat hd s [] (x.past 5))) ∧
    (h.nf.lay h.h).Range x ∧ (framed R D.w).sys.Check x b ∧ ∃ u, (h.nf.lay h.h).Shows x u (fun _ => []) b := by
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
  let st := fun (l : List (bytes C).Step) τ ω => let d := D.w.D R.h id τ; (⟨d, cl ω, (G l d (cl ω)).1, (G l d (cl ω)).2⟩ : (bytes C).Step)
  let τ0 := (bd 0).τ 0
  let e0 := st [] τ0 0
  have cp := Pack.lone_complete (0 : Fin 1) ok W f (fun i => by
    unfold f; split_ifs; exacts [fd i, Nat.zero_le _]) (fun i j => by
      unfold f; split_ifs with u
      exacts [fc i j, ((congrArg _ (mul_zero _)).trans (map_zero _)).trans ((congrArg vp (z _ _ _ u)).trans (by simp [vp])).symm])
    (psi (Y.c1 e0.ρ)) (psi_le _) Γ eq
  choose P1 P' ω P2 v Jp g' ac using cp
  have ac0 := fun a b c θ => ac a b c θ default
  have θ0 := Y.d5 default
  have lt : ∀ {a b c d : ℕ}, a = 1 → b = 1640 → (c = 194 → a * b + c = 1833 + 1) ∧ (c = 128 → d ≤ a * b - 1 + (a * (c + 1) - 1) → d < 1767 + 1) := by
    rintro _ _ _ _ rfl rfl; omega
  obtain ⟨c1, a1⟩ := graded (nov_deg K1) (n := 1833 + 1) (((ClaimLayer.deg_lt_iff _ _).mp (ac0 0 0 0 θ0).tail.dg).elim
    (fun e => (congrArg _ e).trans_lt (Nat.succ_pos _)) (·.trans_eq ((lt (d := 0) rfl rfl).1 rfl)))
  let τ1 := τ0.next (T.ms1 1 (sym κ1 c1))
  let e1 := st [e0] τ1 0
  let r2 := Y.d2 e1.ρ
  obtain ⟨c2, a2⟩ := graded (nov_deg C.K) (Nat.lt_succ_of_le ((ac0 r2 0 0 θ0).d1.trans_eq (by simp [Y] : _ = 315)))
  obtain ⟨c2', a2'⟩ := values T.x1.injective ((ac0 r2 0 0 θ0).d'.trans_eq (congrArg (· - 1) (Fintype.card_fin _)))
  let j2 := fun (n : ℕ) (a b : ℕ → C.K) j => if j < n then a j else b (j - n)
  have ja : ∀ n a b, ∀ i < n, j2 n a b (0 + i) = a i := fun n a b i l => by simp [j2, l]
  have jb : ∀ n a b i, j2 n a b (n + i) = b i := fun n a b i => by simp [j2]
  let τ2 := τ1.next (T.ms1 2 (sym T.κ (j2 316 c2 c2')))
  let e2 := st [e1, e0] τ2 (ω r2)
  let r3 := Y.d3 e2.ρ
  obtain ⟨c3, a3⟩ := graded (nov_deg C.K) (Nat.lt_succ_of_le ((ac0 r2 r3 0 θ0).d2.trans_eq (by simp [Y] : _ = 630)))
  let τ3 := τ2.next (T.ms1 3 (sym T.κ c3))
  let e3 := st [e2, e1, e0] τ3 0
  let x2 := Y.cK e3.ρ
  obtain ⟨c4, a4⟩ := graded (degree_X_pow (R := C.K)) (n := 485) (Nat.lt_succ_of_le (ac0 r2 r3 x2 θ0).dJ)
  let t4 : ℕ → B := sym T.κ (j2 485 c4 (ApprovalProof.pad (upL B T.A.1 (v r2 r3 x2))))
  let τ4 := τ3.next (T.ms1 4 t4)
  let e4 := st [e3, e2, e1, e0] τ4 0
  let θ := Y.d5 e4.ρ
  obtain ⟨c5, a5⟩ := graded (nov_deg B) (n := 1767 + 1) ((lt rfl rfl).2 rfl (ac0 r2 r3 x2 θ).tail.dg')
  let e5 := st [e4, e3, e2, e1, e0] (τ4.next (T.ms1 5 c5)) 0
  let x : (bytes C).Rec := ⟨id, hd, fun i => [e0, e1, e2, e3, e4, e5].getD i e0, fun s => R.en (((Y.N hd).Gh ((Y.N hd).G2 Γ r2.1 r3.1 x2)).eval θ.2)⟩
  refine ⟨x, bd fun i => [0, sym κ1 c1, sym T.κ (j2 316 c2 c2'), sym T.κ c3, t4, c5].getD i 0, rfl, rfl, fun i l => ?_,
    fun i l => List.getD_eq_default _ _ l, fun _ => rfl, h.checks_flat _ _ rfl tr (fun i l => ?_) ?_⟩
  iterate 2 interval_cases i <;> rfl
  have := ac r2 r3 x2 θ (Y.c8 e5.ρ)
  rw [← Function.leftInverse_invFun en (eval θ.2 _), ← pb_sym κ1 (L := 1834) (o := 0) (T.tx_ms1 1 _) le_rfl a1 fun i _ => congrArg c1 (zero_add i),
    ← pb_sym T.κ (L := 380) (T.tx_ms1 2 _) (by decide) a2 (ja 316 c2 c2'), ← pb_sym T.κ (L := 380) (T.tx_ms1 2 _) le_rfl a2' fun i _ => jb 316 c2 c2' i,
    ← pb_sym T.κ (L := 631) (o := 0) (T.tx_ms1 3 _) le_rfl a3 fun i _ => congrArg c3 (zero_add i),
    ← pb_sym T.κ (L := 2125) (T.tx_ms1 4 t4) (by decide) a4 (ja 485 c4 _),
    ← pb_sym (Basis.singleton (Fin 1) B) (L := 1768) (o := 0) (c := c5) (a := T.tx1 5 (T.ms1 5 c5)) (fun y l => (T.tx_ms1 5 _ _ l).trans (by
      rw [sym, Basis.singleton_repr, Nat.div_one])) le_rfl a5 fun i _ => congrArg c5 (zero_add i),
    show ⇑(Basis.singleton (Fin 1) B) = fun _ => 1 from funext (Basis.singleton_apply _ _), ← oc, ← ec (ω r2),
    ← up_up (B := B) (v r2 r3 x2) T.A⁻¹, inv_inv, ← show LinearMap.pi (T.ent 485) (T.tx1 4 (T.ms1 4 t4)) = upL B T.A.1 (v r2 r3 x2) from
      funext fun n => (el_sym T.κ (L := 2125) (T.tx_ms1 4 t4) (by have := n.2; omega)).trans ((jb ..).trans (dif_pos n.2)),
    ← LinearMap.comp_apply, ← vL] at this
  exact this
theorem IsOne.proves (sp : Splits T.β T.lo1) (en : Function.Injective R.en) (cl : C.K → C.Cl) (ec : ∀ ω, ev (cl ω) = ω)
    (hd : C.Hd) (Γ : T.N0.Gam) (W) (z : ∀ i j k, ¬ Used1 i → W ((i, j), k) = 0) (eq : (rebase (T.M1 T.co1) T.A.1).Eqs W (0 : Fin 1) Γ 0)
    (G : List (bytes C).Step → (bytes C).Dig → C.Cl → C.Link × C.Chal) : ∃ (x : (bytes C).Rec) (b : _), x.id = id ∧ x.hd = hd ∧
    (∀ i ≤ 5, ((x.st i).lk, (x.st i).ρ) = G (x.past i) (x.st i).d (x.st i).cl) ∧ (∀ i, 5 < i → x.st i = x.st 0) ∧
    (∀ s, x.nv s = R.en ((T.lone κ1 ch ev fun _ _ _ => Γ).nat hd s [] (x.past 5))) ∧
    (h.nf.lay h.h).Range x ∧ (framed R D.w).sys.Check x b ∧ ∃ u ys, (h.nf.lay h.h).Shows x u ys b := by
  obtain ⟨x, b, a1, a2, a3, a4, a5, a6, a7, u, s⟩ := h.proves_flat sp en cl ec hd Γ W z eq G
  exact ⟨x, b, a1, a2, a3, a4, a5, a6, a7, u, _, s⟩
end Rig
end LoggedLedger.NarrowNodeRig
