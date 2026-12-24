import MergedToy.MergedPremises
import PayingToy.ChainLedgerSide
import Join.TiedBounds
/-! The closed statement. Case bundles the data and all premises of both_tied, with the reader of tables; Case.bound is that theorem; a case exists in which V accepts
a payment that a node carries. -/
open Finset Classical Module
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4000
namespace MergedToy
open LoggedLedger TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car LoggedLedger.Frame LoggedLedger.ApprovalProof LoggedLedger.ApprovalProof.Plan WitnessLedger WitnessLedger.Par WitnessLedger.Real LoggedLedger.NarrowNodeRig GroupKit PayingToy
variable {B K' K1 K ι E Gc Gs Cs Sp Tg : Type} [Field B] [Field K'] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [Algebra B K']
  [Algebra K' K] [IsScalarTower B K' K] [IsScalarTower F2 B K] [Fintype B] [Fintype K'] [Fintype K] [Fintype ι]
  [Field K1] [Algebra B K1] [Algebra K1 K] [IsScalarTower B K1 K] [Fintype K1] [Field E] [Algebra E B] [Algebra E K] [IsScalarTower E B K]
  [CharP B 2] [Fintype E] [Fintype Gc] [Nonempty Gc] [Fintype Gs] [Fintype Cs] [Fintype Sp] [AddCommGroup Tg] [Fintype Tg] [CharP K 2]
variable {T : Full B K' K1 K ι E Gc Gs Cs Sp Tg} {V : Side K} (r : NRow) (D : Led V) {ek} (dv : Dev T V ek)
  (hp : V.par.pb D.f.l = false)
theorem passes {g a n} (t : Trio r D dv hp g a n) : ∀ e ∈ ents T r D g a n (b0 T V), (Z r D dv).Passes (e.bare.fill (dc r D dv hp e.bare)) := by
  refine List.forall_mem_cons.2 ⟨?_, List.forall_mem_singleton.2 t.node.2.1⟩
  have c := (check_iff T V D.w r).1 (t.1.fine hp).1.2.1
  obtain ⟨_, _, _, _⟩ := g
  obtain ⟨⟨⟨⟨rfl, rfl, -⟩, -⟩, -⟩, -⟩ := t
  exact ⟨(F T D.w r).honest_head (framed_is _ _) c, (same0 D hp).tie (tie0 D)⟩
theorem ends {S : CompiledLine.Sys} {F : Fmt S} {is : F.Is} {P : Par S.Hash} (X : Bare is P) {ch tr mint f es mo} {o : Out F P} (h : o.moves = mv mint f es mo)
    (k : let C := fun b xs => decide (X.Covers tr b xs); C ⟨[], mint, [], true⟩ [] = true → C ⟨[], [], [], true⟩ [] = true →
      let c := trail X.δ (.apply [] mint (C ⟨[], mint, [], true⟩) :: List.replicate 100 (.apply [] [] (C ⟨[], [], [], true⟩)) ++
        [.apply [f] [] (C ⟨[f], [], es, mo⟩)]); (c.1.len, c.2) = ch) : Ends X ch tr o := by
  unfold Ends Bare.moves
  rw [mv_ops h fun b xs => decide (X.Covers tr b xs)]
  exact k (decide_eq_true ⟨rfl, nofun, nofun⟩) (decide_eq_true ⟨rfl, nofun, nofun⟩)
section
variable {G : Spec (S T r D)} (p : Wp G.W G.A (Out (F T D.w r) V.par)) {Q Fd : ℕ} (cs : p.Costs (fun w => (G.flds w).length) Q Fd)
  (Θ : Closer K' K K ι (Fin 128) (Z r D dv) G K)
/-- V ends on the chain with the payment. -/
theorem accepts {tb g a k n} (t : Pair r D dv g a) (u : (ln r D dv hp).Gives g a k n) (ag : G.Asked tb g) (aa : G.Asked tb a) (nm : G.Named (G.calls.gr tb) [g, a] k)
    (an : G.Asked tb n) (v : ∀ e ∈ ents T r D g a n (b0 T V), Θ.seals.V9 (tb ∘ Θ.call) e.bare) : let X := told r D dv p cs
    Ends X.bare (102, [(⟨101, D.f⟩, D.x)], minted 0 D.mint) tb (Θ.seals.v9 (tb ∘ Θ.call) id (out T r D (ents T r D g a n (b0 T V)) true)) := by
  intro X
  obtain ⟨_, _, st, _⟩ := g
  obtain ⟨_, _, sa, _⟩ := a
  obtain ⟨_, _, sn, _⟩ := n
  obtain ⟨⟨⟨rfl, rfl, rfl⟩, -⟩, ⟨rfl, rfl, rfl⟩, -⟩ := t
  obtain ⟨⟨rfl, rfl, nv⟩, -⟩ := u
  refine ends X.bare (mv_v9 X.bare Θ.seals rfl _ id) fun a b => (D.trail _ _ _ a b).trans (if_pos (decide_eq_true
    ⟨decide_eq_true v, List.forall_mem_singleton.2 ⟨⟨an, trivial, nofun, ?_⟩, fun c j => ?_⟩, List.forall_mem_singleton.2 fun i l =>
      .inr ⟨_, _, some ⟨.app, hd0 T D, sa, 0⟩, .head _, ⟨rfl, rfl, rfl, ?_, fun _ => ⟨_, rfl, rfl, rfl⟩⟩, _, _, (0 : Fin 1), .top (.head _), nofun, rfl⟩⟩))
  · rintro c _ ⟨⟩
    exact ⟨mem_singleton.2 (Subsingleton.elim (α := Fin 1) _ _), fun _ => ⟨rfl, nm, (congrFun nv c).trans (by rw [Subsingleton.elim (α := Fin 1) c 0]; rfl), rfl⟩⟩
  · dsimp only; split_ifs
    exacts [ag.v7 rfl (mem_singleton_self _) trivial, aa.v7 rfl (mem_singleton_self _) trivial]
  · rw [GroupKit.one] at l; exact (Nat.lt_one_iff.1 l).symm
end
structure Case where
  C : Car
  (B K' K1 ι E Gc Gs Cs Sp Tg Bs Ks Kt Yy J L Bk : Type)
  [i1 : Field B] [i2 : Field K'] [i3 : Algebra F2 B] [i4 : Algebra F2 C.K] [i5 : Algebra B C.K] [i6 : Algebra B K'] [i7 : Algebra K' C.K]
  [i8 : IsScalarTower B K' C.K] [i9 : IsScalarTower F2 B C.K] [i10 : Fintype B] [i11 : Fintype K'] [i12 : Fintype ι] [i13 : Field K1] [i14 : Algebra B K1]
  [i15 : Algebra K1 C.K] [i16 : IsScalarTower B K1 C.K] [i17 : Fintype K1] [i18 : Field E] [i19 : Algebra E B] [i20 : Algebra E C.K] [i21 : CharP B 2]
  [i22 : Fintype E] [i23 : Fintype Gc] [i24 : Nonempty Gc] [i25 : Fintype Gs] [i26 : Fintype Cs] [i27 : Fintype Sp] [i28 : AddCommGroup Tg] [i29 : Fintype Tg]
  [j1 : Field Ks] [j2 : Fintype Ks] [j3 : Algebra Seal.F2 Ks] [j4 : Field Bs] [j5 : Fintype Bs] [j6 : Algebra Bs Ks] [j7 : Field Kt]
  [j8 : Fintype Kt] [j9 : Algebra Seal.F2 Kt] [j10 : CharP Kt 2] [j11 : Fintype Yy] [j12 : DecidableEq Yy] [j13 : Fintype J] [j14 : Field L]
  T : WideNodeRig.Rig B K' C.K ι
  x : Fin (4 * 31 + 3) ↪ C.K
  D : Std C
  (R0 S : Kit (bytes C))
  hR : R0.h = hB T.sy T.P.p
  r0 : (bytes C).Rec
  p : Plan E B C.K Gc Gs Cs Sp Tg rowP
  k2 : C.Ty → ℕ
  kind : ∀ id, Lf (bytes C) ⊕ Nd (bytes C) 63 (k2 id)
  emb : ∀ id, (Fin (63 + 1) × Fin (k2 id + 1) → C.K) → C.Word
  r : NRow
  π : C.Ty → C.Hd → C.Sl → ℝ
  ap : C.Ty → Prop
  row : r ∈ srows
  both : WideNodeRig.Rig.Both K1 T x D hR r0 p (framed (WideNodeRig.Rig.sizes S k2 kind emb S.slice) D.w) k2 kind emb r π ap
  hn : ∀ id, D.node id = false ↔ (kind id).isLeft
  slice : C.Ty → C.Hd → C.Sl → List (bytes C).Rec → ℕ → C.Word → (bytes C).Body
  parsed : WideNodeRig.Rig.Parsed K1 T x D hR r0 p (framed (WideNodeRig.Rig.sizes S k2 kind emb S.slice) D.w) k2 kind emb slice
  V : Side L
  G : Spec (framed (WideNodeRig.Rig.sizes S k2 kind emb slice) D.w).sys
  X : Told (framed_is (WideNodeRig.Rig.sizes S k2 kind emb slice) D.w) V.par G
  Θ : Closer Bs Ks Kt Yy J X.toReads G Bk
  N : ℝ
  n : ℕ
  hT : (n : ℝ) ^ 10 ≤ 2 ^ r.bits
  hN : N ≤ 2 ^ 46
  fields : X.Fd ≤ 8 * n
  work : (X.bare.reading Θ.seals Θ.call).game.ledgerGame.use.Hyp X.Q n N (r.W (cutBytes V)) fun k => r.W (D.w.width k)
  names : (X.bare.reading Θ.seals Θ.call).game.M.law.P (X.bare.reading Θ.seals Θ.call).game.ledgerGame.ShortCol ≤ r.ch * n / 2 ^ 127
attribute [instance] Case.i1 Case.i2 Case.i3 Case.i4 Case.i5 Case.i6 Case.i7 Case.i8 Case.i9 Case.i10 Case.i11 Case.i12 Case.i13 Case.i14 Case.i15 Case.i16
  Case.i17 Case.i18 Case.i19 Case.i20 Case.i21 Case.i22 Case.i23 Case.i24 Case.i25 Case.i26 Case.i27 Case.i28 Case.i29 Case.j1 Case.j2 Case.j3 Case.j4
  Case.j5 Case.j6 Case.j7 Case.j8 Case.j9 Case.j10 Case.j11 Case.j12 Case.j13 Case.j14
/-- The chance of an event on the last table and on the output after V9. -/
noncomputable def Case.Pr (a : Case) (E : a.X.bare.X.Tab → Out (fm (WideNodeRig.Rig.sizes a.S a.k2 a.kind a.emb a.slice) a.D.w) a.V.par → Prop) : ℝ :=
  a.X.p.val (fun _ => a.G.μ) (fun tr o => ind (E tr (a.Θ.seals.v9 (tr ∘ a.Θ.call) id o))) fun _ => none
/-- The bound of both_tied for a case: the chance of a broken table plus 2^-69 is at most the row's level. -/
theorem Case.bound (a : Case) : a.Pr a.X.bare.Broken + 1 / 2 ^ 69 ≤ a.r.level :=
  WideNodeRig.Rig.both_tied a.row a.both a.hn a.parsed a.V a.G a.X a.Θ a.Θ.table a.N a.n a.hT a.hN a.fields a.work a.names
/-- Approvals are of the device's type; no block has a full item; V accepts, but for chance 2^-8, a mint, 100 blocks and a real payment with change. -/
def Case.Pays (a : Case) : Prop := (∀ id, a.X.appr id → a.ap id) ∧ a.X.G = a.V.fm ∧ ∃ D : Led a.V, D.Real ∧
  a.X.p.Outs (fun o => (o.lg = D.lg ∧ o.claims = D.claims ∧ o.named = D.named ∧ o.files = []) ∧ ∀ b, some b ∈ o.moves → ∀ z y, .full z y ∉ b.ents) ∧
  1 - 1 / 2 ^ 8 ≤ a.Pr (Ends a.X.bare (102, [(⟨101, D.f⟩, D.x)], minted 0 D.mint))
include dv hp in
theorem case_met (mk : Marks (hB T.sy T.P.p)) (rc : T.P.RC = 0) (re : D.Real) (row : r ∈ srows) (K0 : 403 ≤ r.K) (n : ℕ) (lo : 2 ^ 102 ≤ n)
    (hi : (n : ℝ) ^ 10 ≤ 2 ^ r.bits) : ∃ a : Case, a.r = r ∧ a.n = n ∧ a.V.H = V.H ∧ a.Pays := by
  have k := (srows_sealed r row).holds
  have bo := both T V D.w r (wide T) T.x2 rfl rfl k K0
  have pa := parsed T V D.w r (wide T) T.x2 rfl rfl
  have ok : (S T r D).OK := ((bo.built_of (Y0 T V D.w r) pa).ok k).sys
  obtain ⟨Θ, ⟨hon, ⟨ex⟩⟩, cv, hdec, cl⟩ := native_two (B := K') (Z r D dv) T.P.kp (dc r D dv hp) (b0 T V, b0 T V, eta T r D) T.cs.1 T.p.hL
    (Nat.card_eq_fintype_card.symm.trans T.cι)
  have : Nonempty Θ.Sh := ⟨(⟨[], nofun, by simp⟩, ex)⟩
  choose! sh h1 h2 h3 using fun g a n (t : Trio r D dv hp g a n) => cl _ _ (passes r D dv hp t _ (.head _)) (passes r D dv hp t _ (.tail _ (.head _)))
  obtain ⟨m, p, cs, ou, wn⟩ := Θ.mine3 (b0 T V, b0 T V, eta T r D) hon (lg T r D) (la r D dv) (ln r D dv hp) ⟨fun i => ((0 : K), i), fun _ _ e => (Prod.mk.inj e).2⟩
    (j := fun _ => (0 : K)) ⟨rfl, rfl⟩ sh (fun g a k n x y z => ⟨h1 g a n ⟨⟨x, y⟩, k, z⟩, by rw [GroupPlan.bits_nil _ cv]; exact Nat.zero_le _⟩)
    (fun g a n => out T r D (ents T r D g a n (b0 T V)) true) (out T r D [] false)
  have s := ou.imp (G' := fun o => o = out T r D [] false ∨ ∃ g a n, Trio r D dv hp g a n ∧ o = out T r D (ents T r D g a n (b0 T V)) true)
    fun o => .imp_right fun ⟨g, a, k, n, u, y, z, e⟩ => ⟨g, a, n, ⟨⟨u, y⟩, k, z⟩, e⟩
  refine ⟨{ C := car T V, B := B, K' := K', K1 := K1, ι := ι, E := E, Gc := Gc, Gs := Gs, Cs := Cs, Sp := Sp, Tg := Tg, Bs := K', Ks := K, Kt := K, Yy := ι
            J := _, L := K, Bk := K, T := wide T, x := T.x2, D := std T V, R0 := R0 T V D.w r, S := S0 T V D.w r, hR := rfl, r0 := r0 T V D.w, p := T.p
            k2 := _, kind := _, emb := _, r := r, π := _, ap := _, row := row, both := bo, hn := by rintro (_ | _ | _) <;> simp [std, Full.std, Mt.ty, Ty.node]
            slice := _, parsed := pa, V := V, G := _, X := told r D dv p cs, Θ := Θ.closer' _ _ m, N := 3, n := n, hT := hi, hN := by norm_num
            fields := le_trans lo (by omega)
            work := hyp r D dv hp mk rc ok p cs _ hdec s (le_trans (by norm_num) lo) (by
              have := k.wb.1; exact_mod_cast (by positivity : (0 : ℝ) < 1 + r.a * 2 ^ 14).trans_le k.wb.2.2.2.2.2.2.1) (k.W0 _)
              fun _ => k.W0 _
            names := ((Law.P_mono _ (no_short r D dv hp p cs _ hdec s)).trans (Law.P_false _).le).trans (by positivity) },
    rfl, rfl, rfl, fun _ => id, rfl, D, re, s.imp ?_, wn _ fun tb g a k n x y z ag aa nm an v => accepts r D dv hp p cs _ ⟨x, y⟩ z ag aa nm an
      (List.forall_mem_cons.2 ⟨(h2 g a n ⟨⟨x, y⟩, k, z⟩).elim (v _), List.forall_mem_singleton.2 ((h3 g a n ⟨⟨x, y⟩, k, z⟩).elim (v _))⟩)⟩
  rintro _ (rfl | ⟨g, a, n, -, rfl⟩) <;> refine ⟨⟨rfl, rfl, rfl, rfl⟩, fun b m z y => ?_⟩ <;>
    simp only [out, mv, List.cons_append, List.mem_cons, List.mem_append, List.mem_replicate, Option.some.injEq, List.not_mem_nil, or_false] at m <;>
    rcases m with rfl | ⟨-, rfl⟩ | rfl <;> simp [ents]
/-- **Non-vacuity at a toy.** At every row with merging and K ≥ 403, and every work n from 2^102 to the row's bound. -/
theorem merged_met (r : NRow) (row : r ∈ srows) (K0 : 403 ≤ r.K) (n : ℕ) (lo : 2 ^ 102 ≤ n) (hi : (n : ℝ) ^ 10 ≤ 2 ^ r.bits) :
    ∃ a : Case, a.r = r ∧ a.n = n ∧ a.V.H = toyH ∧ a.Pays := by
  obtain ⟨B, K', K1, K, E, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, F, -, -, dj, -, mk, rc⟩ := full_marked 1
  have : CharP K 2 := charP_of_injective_algebraMap (algebraMap B K).injective 2
  obtain ⟨-, ⟨ek⟩, ⟨rd⟩⟩ := ser_exists F.p 12
  obtain ⟨D, re, hp⟩ : ∃ D : Led (side toyH (L := K) ⟨fun k => F.Pk.fn (ek k), fun z => rd.symm (F.Fk.fn (ek z)), rd, 0, k0, k0⟩), D.Real ∧ D.f.l = 101 :=
    ⟨_, led_real (PayingToy.good _) 0, rfl⟩
  exact case_met r D (ek := ek) ⟨fun _ => rfl, fun _ => rd.apply_symm_apply _, dj⟩ (by rw [hp]; exact decide_eq_false (by
    show ¬ (101 - 512) / 2 ^ 15 < (101 + 4096 - 1) / 2 ^ 15; norm_num)) mk rc re row K0 n lo hi
/-- The toy at the figure of 111 bits: work n = 2^111, probability 1/2. -/
theorem paid_111 : ∃ a : Case, a.n = 2 ^ 111 ∧ a.r.level = 1 / 2 ∧ a.Pays := by
  obtain ⟨a, e, t, -, s⟩ := merged_met s35_60_1a (.head _) (by decide) (2 ^ 111) (by norm_num) (by
    rw [Nat.cast_pow, ← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by decide))
  exact ⟨a, t, e ▸ pow_one (2 : ℝ) ▸ rfl, s⟩
end MergedToy
#print axioms MergedToy.merged_met
#print axioms MergedToy.paid_111
#print axioms MergedToy.Case.bound
