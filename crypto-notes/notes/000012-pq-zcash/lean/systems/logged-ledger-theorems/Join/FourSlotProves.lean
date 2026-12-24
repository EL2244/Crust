import Join.WorkingNode
import Join.ByteDevice
/-! The four-slot node proves: from rows that solve the slots to a body on bytes that passes Check, against any answers. -/
open Finset Polynomial Classical Module
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4000
namespace LoggedLedger.NarrowNodeRig
open TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car ClaimLayer.LayerProofs LoggedLedger.Frame TapeTheorems.NodeRounds.Sys
section
variable {B E : Type} [Field B] [Field E] [Algebra B E] {w n : ℕ} [NeZero w] (κ : Basis (Fin w) B E) {bas : ℕ → E[X]} {P : E[X]}
def Onto (bas : ℕ → E[X]) (n : ℕ) (P : E[X]) : Prop := ∃ c : ℕ → E, ∑ i ∈ range n, c i • bas i = P
theorem onto_of (c : Fin n → E) (e : ∑ i, c i • bas i = P) : Onto bas n P :=
  ⟨ApprovalProof.pad c, (sum_range _).trans (Eq.trans (sum_congr rfl fun i _ => by rw [ApprovalProof.pad, dif_pos i.2]) e)⟩
theorem graded (g : ∀ i, (bas i).degree = i) (h : P.natDegree < n) : Onto bas n P :=
  ((Submodule.mem_span_range_iff_exists_fun E).mp ((ApprovalProof.spans_graded (fun i : Fin n => bas i) fun i => g i).2 P
    ((ClaimLayer.deg_lt_iff _ _).mpr (.inr h)))).elim onto_of
theorem lt_of {a b c : ℕ} (h : P.degree < (a * b + c : ℕ)) (x : a = 2) (y : b = 1640) (z : c = 696) : P.natDegree < 3975 + 1 := by
  subst x y z; exact ((ClaimLayer.deg_lt_iff _ _).mp h).elim (fun e => by simp [e]) id
theorem lt_of' {a b : ℕ} (h : P.natDegree ≤ a * b - 1 + (a * (127 + 1) - 1)) (x : a = 2) (y : b = 1640) : P.natDegree < 3535 + 1 := by
  subst x y; omega
theorem values {x : Fin (n + 1) → E} (i : Function.Injective x) (h : P.natDegree ≤ n) :
    Onto (fun i => Lagrange.basis univ x (Fin.ofNat _ i)) (n + 1) P := onto_of (fun i => P.eval (x i)) (by
  simp only [smul_eq_C_mul, Fin.ofNat_val_eq_self, ← Lagrange.interpolate_apply]
  exact (Lagrange.eq_interpolate i.injOn ((ClaimLayer.deg_lt_iff _ _).mpr (.inr (by simpa using Nat.lt_succ_of_le h)))).symm)
theorem psi_le {I1 I2 : Type} (ρ : Fin (n + 1) → (I1 → E) × (I2 → E)) (i) : (psi ρ i).natDegree ≤ n :=
  natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_le _ _).trans
    ((natDegree_eq_of_degree_eq_some (nov_deg E j)).trans_le (Nat.le_of_lt_succ j.2))
/-- Elements as symbols. -/
noncomputable def sym (c : ℕ → E) (y : ℕ) : B := κ.repr (c (y / w)) (Fin.ofNat w y)
theorem el_sym {c L j} {a : ℕ → B} (h : ∀ y < w * L, a y = sym κ c y) (l : j < L) : el κ (w * j) a = c j := by
  rw [el, LinearMap.sum_apply, ← κ.sum_repr (c j)]
  refine sum_congr rfl fun u _ => congrArg (· • κ u) ((h (w * j + u) ((Nat.add_lt_add_left u.2 _).trans_le (Nat.mul_le_mul_left w l))).trans ?_)
  rw [sym, Nat.mul_add_div (NeZero.pos w), Nat.div_eq_of_lt u.2, add_zero]
  exact congrArg _ (Fin.ext ((Nat.mul_add_mod _ _ _).trans (Nat.mod_eq_of_lt u.2)))
theorem pb_sym {c d : ℕ → E} {L o} {a : ℕ → B} (h : ∀ y < w * L, a y = sym κ c y) (l : o + n ≤ L) (e : ∑ i ∈ range n, d i • bas i = P)
    (x : ∀ i < n, c (o + i) = d i) : pb bas κ o n a = P := by
  rw [pb_def, LinearMap.sum_apply, ← e]
  exact sum_congr rfl fun i m => have m := mem_range.mp m; congrArg (· • bas i) ((el_sym κ h (by omega)).trans (x i m))
variable [Algebra F2 B] {J : Type} [Fintype J] {μ k : ℕ} (β : Basis J F2 B) (y : ClaimLayer.Layout F2 B (J × Fin μ) μ k)
/-- Every polynomial is the sum of its components. -/
def Splits : Prop := ∀ f : B[X], f = ∑ j : J × Fin μ, C (β j.1) * X ^ (j.2 : ℕ) * y.lift (y.cmp f j)
theorem Splits.dual (h : Splits β y) (j j' : J × Fin μ) : y.cmp (C (β j'.1) * X ^ (j'.2 : ℕ)) j = if j' = j then 1 else 0 := by
  have d := fun j => eq_C_of_degree_le_zero (p := y.cmp (C (β j'.1) * X ^ (j'.2 : ℕ)) j) (Nat.WithBot.lt_one_iff_le_zero.mp (y.cmp_deg j _ 1
    ((degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast j'.2.2.trans_eq (mul_one _).symm))))
  have e := congrArg (fun p => β.repr (p.coeff j.2) j.1) (h (C (β j'.1) * X ^ (j'.2 : ℕ)))
  rw [sum_congr rfl fun x _ => by rw [d x]] at e
  rw [d j]
  simp only [ClaimLayer.Layout.lift, C_comp, map_C, finset_sum_coeff, coeff_mul_C, coeff_C_mul, coeff_X_pow, mul_comm _ (algebraMap F2 B _),
    ← Algebra.smul_def, map_sum, map_smul, mul_ite, mul_one, mul_zero, apply_ite β.repr, map_zero, β.repr_self, Finsupp.finset_sum_apply,
    Finsupp.smul_apply, apply_ite (· j.1 : (J →₀ F2) → F2), Finsupp.single_apply, Finsupp.zero_apply, Fin.val_inj, smul_eq_mul, ← ite_and] at e
  rw [Fintype.sum_eq_single j fun x n => if_neg fun z => n (Prod.ext z.2 z.1.symm), if_pos (⟨rfl, rfl⟩ : j.2 = j.2 ∧ j.1 = j.1)] at e
  rw [← e, apply_ite C, C_1, C_0]
  exact if_congr ⟨fun z => Prod.ext z.2 z.1.symm, fun z => z ▸ ⟨rfl, rfl⟩⟩ rfl rfl
end
/-- Wide.complete as a strategy; g' is as short as bin allows. -/
theorem tight {F B K' K J I A1 A2 T2 E σ Q I' : Type} [Field F] [Field B] [Field K'] [Field K] [Algebra F B] [Algebra F K] [Algebra B K']
    [Fintype K] [Fintype J] [Fintype I] [Fintype A1] [Fintype A2] [Fintype T2] [Fintype E] [Fintype σ] [Fintype Q] [Fintype I']
    {S : NodeRounds.Sys F B K J I A1 A2 T2 E σ Q} {nf w} {X : Wide S nf} {P : Pack F B I J I' S.k S.Dom} (h : X.OK) (hP : P.OK {S with w := w}) (l : w ≤ S.w)
    (W : S.Rows) (f : I' → B[X]) (pd : ∀ i, (f i).natDegree ≤ P.μ * S.k - 1) (pc : ∀ i j, P.y.cmp (f i) j = vp (W (P.rw (i, j))))
    (ψ : I' → K'[X]) (hψ : ∀ i, (ψ i).natDegree ≤ S.r) (Γ : _ → S.Gam) (eq : ∀ c, S.Eqs W c (Γ c) 0) (ρ2) :
    ∃ (P1 : _ → _) (P' ω : _), ∀ x1, ∃ (P2 : _ → _) (P2' : _), ∀ x2, ∃ Jp : _ → _, ∀ x4, ∃ J' J'', ∀ x5, ∃ v, ∀ θ, ∃ g', ∀ ρ8 c,
      X.Accept P c 0 (X.nv c (Γ c) ρ2.1 x1 x2 x4) (fun i p => (f i).eval p.1) ψ (∑ i, ψ i * (f i).map (algebraMap B K')) ρ2 x1 x2 x4 x5 θ ρ8
        ⟨P1 c, P', P2 c, P2', Jp c, J', J'', ω, v, g'⟩ ∧ g'.natDegree ≤ P.μ * S.k - 1 + (P.μ * (w + 1) - 1) := by
  have := Wide.complete (S := {S with w := w}) (X := {X with}) ⟨hP.ok, h.z, h.U, h.pk⟩ hP W f pd pc ψ hψ Γ 0 eq ρ2
  choose P1 P' ω P2 P2' Jp J' J'' v g' a using this
  exact ⟨P1, P', ω, fun x1 => ⟨_, _, fun x2 => ⟨_, fun x4 => ⟨_, _, fun x5 => ⟨_, fun θ => ⟨_, fun ρ c => let a := a x1 x2 x4 x5 θ ρ c
    ⟨{a with tail := {a.tail with dg' := a.tail.dg'.trans (by gcongr)}}, a.tail.dg'⟩⟩⟩⟩⟩⟩⟩
theorem trees {C : Car} (R : Kit (bytes C)) (Y : Wire (bytes C)) (id) (lv : ℕ → Wd 64) (n m) (e : 2 ^ n = m) : ∃ (top : ℕ → Wd 64) (path : ℕ → _),
    ∀ p, (path p).length = n ∧ climbH R.h (Y.encNode id) 0 (lv p) p (path p) = top (p / m) :=
  ⟨_, _, fun p => ⟨by simp, e ▸ tree_climb R Y id lv n 0 p⟩⟩
namespace Rig
variable {B K' ι : Type} {C : Car} [Field B] [Field K'] [Algebra F2 B] [Algebra F2 C.K] [Algebra B C.K] [Algebra B K']
  [Algebra K' C.K] [IsScalarTower B K' C.K] [IsScalarTower F2 B C.K] [Fintype B] [Fintype K'] [Fintype ι] (T : Rig B K' C.K ι)
noncomputable irreducible_def wr (n : ℕ) (z : ℕ → Prop) (t : ℕ → B) : Str := byts T.sy (seg 0 fun m : Dat n z => t m.1)
theorem rd_wr (n z t m) : rdS T.sy (T.wr n z t) m = if m < n ∧ ¬ z m then t m else 0 := by
  rw [wr_def]
  refine (congrFun (rd_seg T.sy (fun m : Dat n z => t m.1) id) _).trans ?_
  rw [segL, LinearMap.pi_apply]; split_ifs <;> rfl
noncomputable def ms (i : ℕ) (t : ℕ → B) : (bytes C).Msg := ((T.wr (68 * nb4 i - 4) (z4 i) (t ∘ back (nb4 i)), 0), 0, [])
theorem tx_ms (i t y) (l : y < ln4 i) (x : i = 7 → spot 53 y < 68 * 52 + 40) : T.tx i (T.ms i t) y = t y := by
  have : ln4 i ≤ 68 * nb4 i - 4 := by unfold ln4 nb4; split <;> decide
  have b := (back_spot (n := nb4 i) (y := y) (by omega)).2
  refine (T.rd_wr ..).trans ((if_pos ⟨by unfold spot; split_ifs <;> omega, fun z => z.elim (by omega) fun z => ?_⟩).trans (congrArg t b))
  obtain ⟨rfl, z⟩ := z
  exact z.not_gt (x rfl)
def Used (i : Fin 15 × Fin 68) : Prop := 68 * i.1.1 + i.2.1 < 68 * 15 - 4 ∧ ¬ 1008 ≤ back 15 (68 * i.1.1 + i.2.1)
theorem used (z : Fin 4 × ((Cell 31 × Fin 4) ⊕ Fin 128)) : Used (row (z.1, pc (z.2.map id some))).1.1 := by
  have k : (pc (z.2.map id some)).2.1 < 126 := by
    rcases z.2 with x | x; exacts [show 4 * _ + _ < _ by omega, show 4 * 31 + _ / 64 < _ by omega]
  simp only [Used, row, Fin.val_ofNat]
  generalize pc (z.2.map id some) = a at *
  have l : 4 * ((126 * z.1.1 + a.2.1) / 2) + a.1.1 / 16 < 1008 := by omega
  generalize 4 * ((126 * z.1.1 + a.2.1) / 2) + a.1.1 / 16 = y at *
  obtain ⟨a1, a2⟩ := back_spot (n := 15) (y := y) (by omega)
  rw [show 68 * (spot 15 y / 68 % 15) + spot 15 y % 68 = spot 15 y by omega, a2]
  unfold spot; split_ifs <;> omega
variable {T} {ch sl ev ls D} {R : Kit (bytes C)} {id} (h : T.IsFour ch sl ev ls D R id)
variable (T) in
noncomputable def body (t f : ℕ → ℕ → B) (top : ℕ → Wd 64) (path : ℕ → List (Wd 64)) : (bytes C).Body :=
  ⟨([], [], none), (([], 0, 0), (T.ms 0 fun y => rdS T.sy (top (y / 32)).1 (y % 32)).1.1, 0, []), fun i => T.ms i (t i),
    fun p => T.wr (68 * 15 - 4) (1008 ≤ back 15 ·) (f p), fun _ => ⟨zero 32, zero_len _⟩, path⟩
/-- The roots of such a body have depth 0. -/
theorem IsFour.checks_flat (t f) {top path} {x : (bytes C).Rec} (e : x.id = id) : let b := T.body t f top path
    (∀ p, (path p).length = 10 ∧ climbH R.h (D.w.encNode id) 0 (R.h (D.w.encLeaf id (b.salt p, b.col p))) p (path p) = top (p / 1024)) →
    (∀ i ≤ 7, (x.st i).d = D.w.D R.h id (b.τ i)) → (∀ c, (T.node ch sl ev 0).acc x.hd b.col c (R.dn (x.nv (ls c))) (b.τ 7) (x.past 7) (x.st 7).ρ) →
    (h.nf.lay h.h).Range x ∧ (framed R D.w).sys.Check x b ∧ ∃ u, (h.nf.lay h.h).Shows x u (fun _ => []) b := by
  intro b tr d a
  have l := h.last.1
  have g : ∀ i ≤ R.sys.last id, (x.st i).d.2 = 0 ∧ (x.st i).d.1.length = 64 := fun i y => by
    rw [d i (y.trans l.le)]; cases i <;> simp [Wire.D, Std.w, Wire.std, Wire.hb, h.fmt.1, Body.τ, Wire.place, b, body, ms]
  have s : (h.nf.lay h.h).Shows x (Sum.elim (fun z => Nat.casesOn (motive := fun _ => ℕ → B) z.1.1 (fun y => rdS T.sy (top (y / 32)).1 (y % 32))
      (fun j => t (j + 1)) (back (nb4 z.1) z.2.1)) fun z => f (T.en ch x z.1) z.2.1) (fun _ => []) b :=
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
  refine (Equiv.eq_symm_apply _).mpr (funext fun o => ((T.tx_ms 0 _ _ (show _ < 2048 by omega) nofun).trans ?_).symm)
  rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt o.2, Nat.mul_add_mod, Nat.mod_eq_of_lt o.2, add_zero]; rfl
theorem IsFour.checks (t f) {top path} {x : (bytes C).Rec} (e : x.id = id) : let b := T.body t f top path
    (∀ p, (path p).length = 10 ∧ climbH R.h (D.w.encNode id) 0 (R.h (D.w.encLeaf id (b.salt p, b.col p))) p (path p) = top (p / 1024)) →
    (∀ i ≤ 7, (x.st i).d = D.w.D R.h id (b.τ i)) → (∀ c, (T.node ch sl ev 0).acc x.hd b.col c (R.dn (x.nv (ls c))) (b.τ 7) (x.past 7) (x.st 7).ρ) →
    (h.nf.lay h.h).Range x ∧ (framed R D.w).sys.Check x b ∧ ∃ u ys, (h.nf.lay h.h).Shows x u ys b := by
  intro b tr d a
  exact (h.checks_flat t f e tr d a).imp_right (.imp_right fun ⟨u, s⟩ => ⟨u, _, s⟩)
/-- G answers each round from the steps before, the digest and the claim. -/
theorem IsFour.proves_flat (sp : Splits T.β T.lo) (en : Function.Injective R.en) (cl : C.K → C.Cl) (ec : ∀ ω, ev (cl ω) = ω) (sc : ∀ c, sl (ls c) = c)
    (hd : C.Hd) (Γ : Fin 4 → T.N0.Gam) (W) (z : ∀ i j k, ¬ Used i → W ((i, j), k) = 0) (eq : ∀ c, (rebase (T.NN T.p1) T.A.1).Eqs W c (Γ c) 0)
    (G : List (bytes C).Step → (bytes C).Dig → C.Cl → C.Link × C.Chal) : ∃ (x : (bytes C).Rec) (b : _), x.id = id ∧ x.hd = hd ∧
    (∀ i ≤ 7, ((x.st i).lk, (x.st i).ρ) = G (x.past i) (x.st i).d (x.st i).cl) ∧ (∀ i, 7 < i → x.st i = x.st 0) ∧
    (∀ s, x.nv s = R.en ((T.node ch sl ev fun _ s _ => Γ (sl s)).nat hd s [] (x.past 7))) ∧
    (h.nf.lay h.h).Range x ∧ (framed R D.w).sys.Check x b ∧ ∃ u, (h.nf.lay h.h).Shows x u (fun _ => []) b := by
  let Y := T.node ch sl ev 0
  have ok : T.pack.OK (Y.N hd) := {T.packok with ok := rebase_ok _ _ (T.NNok _)}
  obtain ⟨f0, fd, fc⟩ := Pack.packs (S := Y.N hd) (P := T.pack) ok.μ1 ok.ok.k1 _ (fun j => (natDegree_C_mul_X_pow_le _ _).trans
    (Nat.le_of_lt_succ j.2.2)) (fun j j' => by convert sp.dual _ _ j j') W
  let f := fun i => if Used i then f0 i else 0
  let F := fun p m => (f (Fin.ofNat _ (m / 68), Fin.ofNat _ m)).eval (T.pt (Fin.ofNat _ (p / 1024), Fin.ofNat _ p)).1
  obtain ⟨top, path, tr⟩ := trees R D.w id (fun p => R.h (D.w.encLeaf id (⟨zero 32, zero_len _⟩, T.wr (68 * 15 - 4) (1008 ≤ back 15 ·) (F p)))) 10 1024 rfl
  let bd := fun t => T.body t F top path
  have oc : Y.orc (bd 0).col = fun i p => (f i).eval p.1 := funext₂ fun i p => by
    obtain ⟨p, rfl⟩ := T.pt.surjective p
    refine (T.rd_wr ..).trans ?_
    simp only [F, show Y.ix (T.pt p) = p.2 + 1024 * p.1 from congrArg (fun x => (finProdFinEquiv x).1) (T.pt.symm_apply_apply p)]
    rw [show (Fin.ofNat 15 _, Fin.ofNat 68 _) = i from Prod.ext (Fin.ext (show _ % _ = _ by omega)) (Fin.ext (show _ % _ = _ by omega)),
      show (Fin.ofNat 64 _, Fin.ofNat 1024 _) = p from Prod.ext (Fin.ext (show (_ + 1024 * _) / 1024 % _ = _ by omega))
        (Fin.ext (show (_ + 1024 * _) % _ = _ by omega))]
    split_ifs with u
    exacts [rfl, by rw [show f i = 0 from if_neg u, eval_zero]]
  let st := fun (l : List (bytes C).Step) τ ω => let d := D.w.D R.h id τ; (⟨d, cl ω, (G l d (cl ω)).1, (G l d (cl ω)).2⟩ : (bytes C).Step)
  let τ0 := (bd 0).τ 0
  let e0 := st [] τ0 0
  have cp := tight (X := Y.X hd) (w := 127) ⟨ok.ok, T.z.injective, fun _ => rfl, T.pk0⟩
    {ok with ok := {ok.ok with bin := T.toTow.N0ok.bin, Θ := T.toTow.N0ok.Θ}, Θ := T.toTow.packok.Θ} (Nat.le_succ _) W f (fun i => by
    unfold f; split_ifs; exacts [fd i, Nat.zero_le _]) (fun i j => by
      unfold f; split_ifs with u
      exacts [fc i j, ((congrArg _ (mul_zero _)).trans (map_zero _)).trans ((congrArg vp (z _ _ _ u)).trans (by simp [vp])).symm])
    (psi (Y.c1 e0.ρ)) (psi_le _) Γ eq
  choose P1 P' ω P2 P2' Jp J' J'' v g' ac dg using cp
  have ac0 := fun a b c d e θ => ac a b c d e θ default
  have θ0 := Y.c7 default
  obtain ⟨c1, a1⟩ := graded (nov_deg K') (n := 3975 + 1) (lt_of (ac0 0 0 0 0 0 θ0 (0 : Fin 4)).tail.dg rfl rfl rfl)
  let τ1 := τ0.next (T.ms 1 (sym T.κ' c1))
  let e1 := st [e0] τ1 0
  let r2 := Y.c2 e1.ρ
  choose c2 a2 using fun c => graded (nov_deg C.K) (Nat.lt_succ_of_le ((ac0 r2 0 0 0 0 θ0 c).d1.trans_eq (by simp [Y] : _ = 315)))
  obtain ⟨c2', a2'⟩ := values T.x1.injective ((ac0 r2 0 0 0 0 θ0 (0 : Fin 4)).d1'.trans_eq (congrArg (· - 1) (Fintype.card_fin _)))
  let j4 := fun (n : ℕ) (a : Fin 4 → ℕ → C.K) (b : ℕ → C.K) j => if j < n * 4 then a (Fin.ofNat 4 (j / n)) (j % n) else b (j - n * 4)
  have ja : ∀ n a b (c : Fin 4), ∀ i < n, j4 n a b (n * c + i) = a c i := fun n a b c i l => (if_pos ((Nat.add_lt_add_left l _).trans_le (Nat.mul_le_mul_left n c.2))).trans (by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt l, add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt l, Fin.ofNat_val_eq_self])
  have jb : ∀ n a b i, j4 n a b (n * 4 + i) = b i := fun n a b i => (if_neg (by omega)).trans (by rw [Nat.add_sub_cancel_left])
  let τ2 := τ1.next (T.ms 2 (sym T.κ (j4 316 c2 c2')))
  let e2 := st [e1, e0] τ2 (ω r2)
  let x1 := Y.cK e2.ρ
  choose c3 a3 using fun c => graded (nov_deg C.K) (Nat.lt_succ_of_le ((ac0 r2 x1 0 0 0 θ0 c).d2.trans_eq (by simp [Y] : _ = 630)))
  obtain ⟨c3', a3'⟩ := graded (nov_deg C.K) (Nat.lt_succ_of_le ((ac0 r2 x1 0 0 0 θ0 (0 : Fin 4)).d2'.trans_eq (by simp [Y] : _ = 156)))
  let τ3 := τ2.next (T.ms 3 (sym T.κ (j4 631 c3 c3')))
  let e3 := st [e2, e1, e0] τ3 0
  let x2 := Y.cK e3.ρ
  choose c4 a4 using fun c => graded (degree_X_pow (R := C.K)) (n := 487) (Nat.lt_succ_of_le (ac0 r2 x1 x2 0 0 θ0 c).dJ)
  let τ4 := τ3.next (T.ms 4 (sym T.κ (j4 487 c4 0)))
  let e4 := st [e3, e2, e1, e0] τ4 0
  let x4 := Y.cK e4.ρ
  obtain ⟨c5, a5⟩ := graded (nov_deg C.K) (n := 12 + 1) (Nat.lt_succ_of_le (ac0 r2 x1 x2 x4 0 θ0 (0 : Fin 4)).dJ')
  obtain ⟨c5', a5'⟩ := graded (nov_deg C.K) (n := 6 + 1) (Nat.lt_succ_of_le (ac0 r2 x1 x2 x4 0 θ0 (0 : Fin 4)).dJ'')
  let τ5 := τ4.next (T.ms 5 (sym T.κ fun j => if j < 13 then c5 j else c5' (j - 13)))
  let e5 := st [e4, e3, e2, e1, e0] τ5 0
  let x5 := Y.cK e5.ρ
  let τ6 := τ5.next (T.ms 6 (sym T.κ (ApprovalProof.pad (upL B T.A.1 (v r2 x1 x2 x4 x5)))))
  let e6 := st [e5, e4, e3, e2, e1, e0] τ6 0
  let θ := Y.c7 e6.ρ
  obtain ⟨c7, a7⟩ := graded (nov_deg B) (n := 3535 + 1) (lt_of' (dg r2 x1 x2 x4 x5 θ default (0 : Fin 4)) rfl rfl)
  let t7 := fun y => c7 (if y < 1600 then 2 * y else if y < 3392 then 2 * (y - 1600) + 1 else 2 * (y - 1792))
  let e7 := st [e6, e5, e4, e3, e2, e1, e0] (τ6.next (T.ms 7 t7)) 0
  let x : (bytes C).Rec := ⟨id, hd, fun i => [e0, e1, e2, e3, e4, e5, e6, e7].getD i e0, fun s => R.en ((Y.X hd).nv (sl s) (Γ (sl s)) r2.1 x1 x2 x4)⟩
  refine ⟨x, bd fun i => [0, sym T.κ' c1, sym T.κ (j4 316 c2 c2'), sym T.κ (j4 631 c3 c3'), sym T.κ (j4 487 c4 0), sym T.κ fun j =>
    if j < 13 then c5 j else c5' (j - 13), sym T.κ (ApprovalProof.pad (upL B T.A.1 (v r2 x1 x2 x4 x5))), t7].getD i 0, rfl, rfl, fun i l => ?_,
    fun i l => List.getD_eq_default _ _ l, fun _ => rfl, h.checks_flat _ _ rfl tr (fun i l => ?_) fun c => ?_⟩
  iterate 2 interval_cases i <;> rfl
  have k := fun i c (n : i ≠ 7) y l => T.tx_ms i (sym T.κ c) y l (absurd · n)
  have := ac r2 x1 x2 x4 x5 θ (Y.c8 e7.ρ) c
  dsimp only at a2 a2' a3 a3' a4 a5 a5'
  rw [← pb_sym T.κ' (L := 3976) (o := 0) (fun y l => T.tx_ms 1 _ y l nofun) le_rfl a1 fun i _ => congrArg c1 (zero_add i),
    ← pb_sym T.κ (L := 1328) (k 2 _ (by decide)) (by have : c.1 < 4 := c.2; omega) (a2 c) (ja 316 c2 c2' c),
    ← pb_sym T.κ (L := 1328) (k 2 _ (by decide)) le_rfl a2' fun i _ => jb 316 c2 c2' i,
    ← pb_sym T.κ (L := 2681) (k 3 _ (by decide)) (by have : c.1 < 4 := c.2; omega) (a3 c) (ja 631 c3 c3' c),
    ← pb_sym T.κ (L := 2681) (k 3 _ (by decide)) le_rfl a3' fun i _ => jb 631 c3 c3' i,
    ← pb_sym T.κ (L := 1948) (k 4 _ (by decide)) (by have : c.1 < 4 := c.2; omega) (a4 c) (ja 487 c4 0 c),
    ← pb_sym T.κ (L := 20) (o := 0) (k 5 (fun j => if j < 13 then c5 j else c5' (j - 13)) (by decide)) (by decide) a5 fun i l => by simp [l],
    ← pb_sym T.κ (L := 20) (o := 13) (k 5 (fun j => if j < 13 then c5 j else c5' (j - 13)) (by decide)) le_rfl a5' fun i l => by simp,
    ← pb_sym (Basis.singleton (Fin 1) B) (L := 3536) (o := 0) (c := c7) (a := T.tx 7 (T.ms 7 t7) ∘ zi) (fun y l => (T.tx_ms 7 _ _
      (show _ < 3560 by unfold zi; split_ifs <;> omega) fun _ => by unfold zi spot; split_ifs <;> omega).trans (by
        rw [sym, Basis.singleton_repr, Nat.div_one]; refine congrArg c7 ?_; unfold zi; split_ifs <;> omega)) le_rfl a7 fun i _ => congrArg c7 (zero_add i),
    show ⇑(Basis.singleton (Fin 1) B) = fun _ => 1 from funext (Basis.singleton_apply _ _), ← oc, ← ec (ω r2),
    ← Function.leftInverse_invFun en (Wide.nv ..), ← up_up (B := B) (v r2 x1 x2 x4 x5) T.A⁻¹, inv_inv,
    ← show LinearMap.pi (T.ent 0) (T.tx 6 (T.ms 6 (sym T.κ (ApprovalProof.pad (upL B T.A.1 (v r2 x1 x2 x4 x5)))))) = upL B T.A.1 (v r2 x1 x2 x4 x5) from
      funext fun n => (el_sym T.κ (L := 1640) (k 6 _ (by decide))
      (by have := n.2; omega)).trans ((congrArg _ (zero_add _)).trans (dif_pos n.2)), ← LinearMap.comp_apply, ← vL] at this
  conv at this => enter [5]; rw [← sc c]
  exact this
theorem IsFour.proves (sp : Splits T.β T.lo) (en : Function.Injective R.en) (cl : C.K → C.Cl) (ec : ∀ ω, ev (cl ω) = ω) (sc : ∀ c, sl (ls c) = c)
    (hd : C.Hd) (Γ : Fin 4 → T.N0.Gam) (W) (z : ∀ i j k, ¬ Used i → W ((i, j), k) = 0) (eq : ∀ c, (rebase (T.NN T.p1) T.A.1).Eqs W c (Γ c) 0)
    (G : List (bytes C).Step → (bytes C).Dig → C.Cl → C.Link × C.Chal) : ∃ (x : (bytes C).Rec) (b : _), x.id = id ∧ x.hd = hd ∧
    (∀ i ≤ 7, ((x.st i).lk, (x.st i).ρ) = G (x.past i) (x.st i).d (x.st i).cl) ∧ (∀ i, 7 < i → x.st i = x.st 0) ∧
    (∀ s, x.nv s = R.en ((T.node ch sl ev fun _ s _ => Γ (sl s)).nat hd s [] (x.past 7))) ∧
    (h.nf.lay h.h).Range x ∧ (framed R D.w).sys.Check x b ∧ ∃ u ys, (h.nf.lay h.h).Shows x u ys b := by
  obtain ⟨x, b, a1, a2, a3, a4, a5, a6, a7, u, s⟩ := h.proves_flat sp en cl ec sc hd Γ W z eq G
  exact ⟨x, b, a1, a2, a3, a4, a5, a6, a7, u, _, s⟩
end Rig
end LoggedLedger.NarrowNodeRig
