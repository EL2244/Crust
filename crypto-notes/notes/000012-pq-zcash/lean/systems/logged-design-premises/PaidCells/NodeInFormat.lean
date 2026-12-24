import MergedToy.NodePlays
import MergedToy.NodeGrinds
import PaidCells.CloserTable
/-! The node's strategy with its bodies in format, and the miner of a merged block whose table the reader returns. -/
open Finset Polynomial Classical Module
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option maxRecDepth 4000
namespace LoggedLedger
open TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car ClaimLayer.LayerProofs LoggedLedger.Frame TapeTheorems.NodeRounds.Sys
namespace NarrowNodeRig.Rig
variable {B K' K1 ι : Type} {C : Car} [Field B] [Field K'] [Algebra F2 B] [Algebra F2 C.K] [Algebra B C.K] [Algebra B K']
  [Algebra K' C.K] [IsScalarTower B K' C.K] [IsScalarTower F2 B C.K] [Fintype B] [Fintype K'] [Fintype ι] [Field K1] [Algebra B K1]
  [Algebra K1 C.K] [IsScalarTower B K1 C.K] [Fintype K1] {T : Rig B K' C.K ι} {κ1 : Basis (Fin 4) B K1} {ch ev c0 D} {R : Kit (bytes C)} {id}
  (h : T.IsOne κ1 ch ev c0 D R id)
/-- bd ρ is the body for the coins ρ; its value in round i reads only the coins before i, and its columns read none. -/
theorem IsOne.plays' (sp : Splits T.β T.lo1) (en : Function.Injective R.en) (hd : C.Hd) (Γ : T.N0.Gam) (W) (z : ∀ i j k, ¬ Used1 i → W ((i, j), k) = 0)
    (eq : (rebase (T.M1 T.co1) T.A.1).Eqs W (0 : Fin 1) Γ 0) : ∃ bd : (ℕ → C.Chal) → (bytes C).Body,
    (∀ ρ ρ' i, (∀ j < i, ρ j = ρ' j) → (bd ρ).τ i = (bd ρ').τ i) ∧ (∀ ρ ρ', (bd ρ).col = (bd ρ').col ∧ (bd ρ).salt = (bd ρ').salt ∧ (bd ρ).path = (bd ρ').path) ∧
    ∀ x : (bytes C).Rec, x.id = id → x.hd = hd → (∀ i ≤ 5, (x.st i).d = D.w.D R.h id ((bd fun i => (x.st i).ρ).τ i)) →
      ev (x.st 2).cl = ∑ a, ∑ t, (ch (x.st 1).ρ).2.1.2.1 a * (rebase (T.M1 T.co1) T.A.1).word W (0 : Fin 1) a t * (ch (x.st 1).ρ).2.1.2.2 t →
      x.nv c0 = R.en ((T.lone κ1 ch ev fun _ _ _ => Γ).nat hd c0 [] (x.past 5)) → (h.nf.lay h.h).Range x ∧
        (framed R D.w).sys.Check x (bd fun i => (x.st i).ρ) ∧ ∃ u ys, (h.nf.lay h.h).Shows x u ys (bd fun i => (x.st i).ρ) := by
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
  refine h.checks _ _ rfl tr d ?_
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
namespace LoggedLedger
open TapeTheorems TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car TapeTheorems.CompiledLine.Sys WitnessLedger Seal
variable {B K K' Yy J Bk : Type} [Field K] [Fintype K] [Algebra F2 K] [Field B] [Fintype B] [Algebra B K] [Field K'] [Fintype K']
  [Algebra F2 K'] [CharP K' 2] [Fintype Yy] [DecidableEq Yy] [Fintype J] {S : Sys} {F : Fmt S} {is : F.Is} {P : Par S.Hash}
  {Z : Reads (F.heads is) P}
/-- mine3, mining only what the reader of its own table returns in Gd. -/
theorem Types.mine3' (Θ : Types K B K' Yy J ℕ (List Bk) Z) (d0 : Data F) {G : Spec S} (hon : Θ.Pinned) (lk : 2 ^ 256 ≤ Fintype.card S.Link) (L L' : Lp G) (N : Np G) (ν : ℕ ↪ S.Cl)
    {j} (hj : L.nv = G.nvL j ∧ L'.nv = G.nvA j) (sh : S.Rec → S.Rec → S.Rec → Θ.Sh) (Gd : S.Rec → S.Rec → S.Rec → Θ.It → Data F → Prop)
    (met : ∀ g a k n, L.Gives g → L'.Gives a → N.Gives g a k n →
      Θ.Spelt (Gd g a n) (sh g a n))
    {O : Type} (out : S.Rec → S.Rec → S.Rec → O) (idle : O) : ∃ m, let c := Θ.closer' d0 G m; let W := Θ.wide' d0 G m
    ∃ p : Wp W.W W.A O, p.Costs (fun w => (W.flds w).length) (2 ^ 101) (2 ^ 102) ∧
      p.OutsT (fun tb o => o = idle ∨ ∃ g a k n, L.Gives g ∧ L'.Gives a ∧ N.Gives g a k n ∧ o = out g a n ∧
        Θ.Gives d0 (Gd g a n) G m (tb ∘ c.call)) (fun _ => none) ∧
      ∀ E : W.calls.Tab → O → Prop, (∀ tb g a k n, L.Gives g → L'.Gives a → N.Gives g a k n → W.Asked tb g → W.Asked tb a →
        W.Named (W.calls.gr tb) [g, a] k → W.Asked tb n → (∀ y z, Θ.At (sh g a n) y z → c.seals.V9 (tb ∘ c.call) y) → E tb (out g a n)) →
      1 - 1 / 2 ^ 7 ≤ p.val (fun _ => W.μ) (fun tb o => ind (E tb o)) fun _ => none := by
  let M := fun (L : Lp G) (c : Fin 2) => {r | Made L.id L.hd L.nv (fun l n => (L.dg l, ν (2 * n + c))) (2 ^ (32 + 1 + 13)) r ∧ L.Gives r}
  have f : ∀ L c, (M L c).Finite := fun L c => (Made.finite L.id L.hd L.nv (fun l n => (L.dg l, ν (2 * n + c))) (2 ^ (32 + 1 + 13))).subset fun _ h => h.1
  let up := fun g a (n : S.Rec) => ({n with nv := N.nv g a n.hd (n.past (S.last N.id + 1))} : S.Rec)
  have pa : ∀ g a n i, (up g a n).past i = n.past i := fun _ _ _ _ => Rec.past_eq fun _ _ => rfl
  let Mn := fun g a k => {n | Made N.id (N.hd k) L.nv (N.msg g a (N.hd k)) (2 ^ (32 + 1 + 13)) n}
  have gv : ∀ g a k, ∀ n ∈ Mn g a k, N.Gives g a k (up g a n) := fun g a k n h =>
    ⟨⟨h.1.1, h.1.2.1, by rw [pa]⟩, fun i l => (h.2.2 i l).imp fun _ e => by rw [pa]; exact e.2.trans (by rw [← h.1.2.1])⟩
  obtain ⟨m, h⟩ := ((Filter.eventually_all_finite (I := ⋃ g ∈ M L 0, ⋃ a ∈ M L' 1, ⋃ k, (fun n => (g, a, up g a n)) '' Mn g a k)
    ((f L 0).biUnion fun g _ => (f L' 1).biUnion fun a _ => Set.finite_iUnion fun k => (Made.finite ..).image _)).2 fun z u =>
      Θ.shut1' d0 (Gd z.1 z.2.1 z.2.2) G hon (sh z.1 z.2.1 z.2.2) (by
        simp only [Set.mem_iUnion] at u
        obtain ⟨g, x, a, y, k, n, z, rfl⟩ := u; exact met g a k _ x.2 y.2 (gv g a k n z))).exists
  refine ⟨m, ?_⟩
  intro c W
  let Q := fun (tb : W.calls.Tab) (z : S.Rec × S.Rec × S.Link × S.Rec) => L.Gives z.1 ∧ L'.Gives z.2.1 ∧ N.Gives z.1 z.2.1 z.2.2.1 z.2.2.2 ∧ W.Asked tb z.1 ∧
    W.Asked tb z.2.1 ∧ W.Named (W.calls.gr tb) [z.1, z.2.1] z.2.2.1 ∧ W.Asked tb z.2.2.2 ∧ ∀ y i, Θ.At (sh z.1 z.2.1 z.2.2.2) y i → c.seals.V9 (tb ∘ c.call) y
  obtain ⟨s1, s2, s3, s4⟩ := N.small
  have nd : ∀ {c' : Fin 2} {t t' : W.calls.Tab}, Wp.Ext (fun w => (W.flds w).length ≤ 2 ∧ (∀ l, w ≠ .other l) ∧ (∀ x i t h d cl, w ≠ .node x i t h d cl) ∧
      ∀ k i p d n (c'' : Fin 2), w = .leaf k i p d (ν (2 * n + c'')) → c'' = c') t t' → (∀ l, t' (.other l) = t (.other l)) ∧
      ∀ x i u h d cl, t' (.node x i u h d cl) = t (.node x i u h d cl) := fun e => ⟨fun l => e.2 _ fun x => x.2.1 l rfl, fun _ _ _ _ _ _ => e.2 _ fun x => x.2.2.1 _ _ _ _ _ _ rfl⟩
  have r : Wp.Reach (fun _ => W.μ) (fun w => (W.flds w).length ≤ 2) (fun _ => none) (2 ^ 101) (1 / 2 ^ 8) fun tb => ∃ z, Q tb z ∧
      (Θ.Clean d0 G m (tb ∘ c.call) → Θ.Gives d0 (Gd z.1 z.2.1 z.2.2.2) G m (tb ∘ c.call)) := by
    refine ((L.reach' ν 0 _ m _ fun _ _ _ _ _ => rfl).bind (fun _ => And.left) (by positivity) fun t1 g1 ⟨g, a1, a2, a3⟩ =>
      (L'.reach' ν 1 _ m t1 fun _ _ _ _ _ => g1.2 _ fun x => absurd (x.2.2.2 _ _ _ _ _ _ rfl) (by decide)).bind (fun _ => And.left) (by positivity)
        fun t2 g2 ⟨a, b1, b2, b3⟩ => Wp.Reach.ask (n := 2 ^ 60 + 2 ^ 100 + 1) (ε := 1 / 2 ^ 10 + 1 / 2 ^ 10) (.one (S.key g).1 j) one_le_two (by positivity) fun t3 x3 g3 y3 =>
          Wp.Reach.ask (.pair (W.lk x3) (S.key a).1 j) one_le_two (by positivity) fun t4 x4 g4 y4 => ?_).le (by norm_num) (by norm_num)
    refine ((W.node_reach N.node N.num (N.hd (W.lk x4)) L.nv (N.msg g a (N.hd (W.lk x4))) (j := 13) s4 (fun l _ _ _ _ e => N.inj _ _ _ l e) t4 fun x i u h d cl =>
      (g4.2 (.node x i u h d cl) nofun).trans ((g3.2 (.node x i u h d cl) nofun).trans (((nd g2).2 ..).trans ((nd g1).2 ..)))).mono
        (S' := fun w => (W.flds w).length ≤ 2 ∧ ∀ l, w ≠ .other l) ?_ ?_ ?_ fun _ _ => _root_.id).bind (fun _ => And.left) (by positivity)
      fun t5 g5 ⟨n, n1, n2⟩ => (h (g, a, up g a n) (by simp only [Set.mem_iUnion]; exact ⟨g, ⟨a1, a2⟩, a, ⟨b1, b2⟩, _, n, n1, rfl⟩) t5 fun l =>
        (g5.2 _ fun x => x.2 l rfl).trans ((g4.2 (.other l) nofun).trans ((g3.2 (.other l) nofun).trans (((nd g2).1 l).trans ((nd g1).1 l))))).mono
        (by rintro _ ⟨_, rfl⟩; exact Nat.zero_le _) le_rfl le_rfl fun t6 g6 v => ⟨(g, a, W.lk x4, up g a n), ⟨a2, b2, gv _ _ _ _ n1,
          ((((a3.grow g2).grow g3).grow g4).grow g5).grow g6, (((b3.grow g3).grow g4).grow g5).grow g6,
          .pair (a2.1.2.2.trans hj.1) (b2.1.2.2.trans hj.2) ⟨x3, g6.1 _ _ (g5.1 _ _ (g4.1 _ _ y3)), rfl⟩ ⟨x4, g6.1 _ _ (g5.1 _ _ y4), rfl⟩,
          (n2.grow g6).renv (n1.1.1 ▸ N.node) _, v.1⟩, v.2⟩
    · rintro _ (⟨_, _, l, rfl⟩ | ⟨_, _, _, _, _, _, -, rfl⟩)
      exacts [⟨l, nofun⟩, ⟨le_rfl, nofun⟩]
    · exact (Nat.add_le_add ((Tm.sz_map _ _).trans_le s3) (Nat.add_le_add ((Tm.sz_map _ _).trans_le s2)
        (Nat.mul_le_mul_right _ (Nat.succ_le_succ s1)))).trans (by norm_num)
    · have : ((S.last N.id + 1 : ℕ) : ℝ) ≤ 8 := by exact_mod_cast Nat.succ_le_succ s1
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have r' := (Wires.reach_inv (V := c.seals.V) (fun _ => W.μ) ⟨c.call, c.beside.inj⟩ (fun _ => rfl) (by positivity)
    ((Θ.lists d0).names_safe c.seals.V c.fmt c.grinds) r).le (ε' := 1 / 2 ^ 7) le_rfl (by
      have lk : (2 : ℝ) ^ 256 ≤ Fintype.card c.seals.V.Lab := by exact_mod_cast lk
      have : (2 * ((2 ^ 101 : ℕ) : ℝ) ^ 2 + (2 ^ 101 : ℕ)) / Fintype.card c.seals.V.Lab ≤ (2 * ((2 ^ 101 : ℕ) : ℝ) ^ 2 + (2 ^ 101 : ℕ)) / 2 ^ 256 := by gcongr
      refine (add_le_add le_rfl (add_le_add le_rfl this)).trans ?_
      norm_num)
  let Q' := fun tb z => Q tb z ∧ Θ.Gives d0 (Gd z.1 z.2.1 z.2.2.2) G m (tb ∘ c.call)
  obtain ⟨p, a, b, e⟩ := r'.run' (fun tb => (pick (Q' tb)).elim idle fun z => out z.1 z.2.1 z.2.2.2)
    (G := fun tb o => o = idle ∨ ∃ g a k n, L.Gives g ∧ L'.Gives a ∧ N.Gives g a k n ∧ o = out g a n ∧ Θ.Gives d0 (Gd g a n) G m (tb ∘ c.call)) fun tb => by
      cases x : pick (Q' tb) with
      | none => exact .inl rfl
      | some z => exact .inr ⟨_, _, _, _, (pick_mem x).1.1, (pick_mem x).1.2.1, (pick_mem x).1.2.2.1, rfl, (pick_mem x).2⟩
  refine ⟨p, a.costs (fun _ => _root_.id) (by norm_num), b, fun k hk => e k fun tb q => ?_⟩
  have q' : ∃ z, Q' tb z := q.1.imp fun _ y => ⟨y.1, y.2 q.2⟩
  rw [pick, dif_pos q']
  obtain ⟨⟨x1, x2, x3, x4, x5, x6, x7, x8⟩, -⟩ := q'.choose_spec
  exact hk _ _ _ _ _ x1 x2 x3 x4 x5 x6 x7 x8
end LoggedLedger
