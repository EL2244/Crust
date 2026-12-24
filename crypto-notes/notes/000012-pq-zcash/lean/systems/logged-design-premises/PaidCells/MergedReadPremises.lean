import PaidCells.MergedFinders
import PaidCells.PaidReadPremises
import MergedToy.MergedClosedCase
/-! All premises of both_read, from a ledger on a marked sponge: the program mints, merges, pays and is accepted, with the reader that spells items from cells. -/
open Finset Classical Module
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4000
namespace MergedToy.OnCells
open LoggedLedger TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car LoggedLedger.Frame LoggedLedger.ApprovalProof
  LoggedLedger.ApprovalProof.Plan WitnessLedger WitnessLedger.Par WitnessLedger.Real LoggedLedger.NarrowNodeRig
open GroupKit
variable {B K' K1 K ι E Gc Gs Cs Sp Tg : Type} [Field B] [Field K'] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [Algebra B K']
  [Algebra K' K] [IsScalarTower B K' K] [IsScalarTower F2 B K] [Fintype B] [Fintype K'] [Fintype K] [Fintype ι]
  [Field K1] [Algebra B K1] [Algebra K1 K] [IsScalarTower B K1 K] [Fintype K1] [Field E] [Algebra E B] [Algebra E K] [IsScalarTower E B K]
  [CharP B 2] [Fintype E] [Fintype Gc] [Nonempty Gc] [Fintype Gs] [Fintype Cs] [Fintype Sp] [AddCommGroup Tg] [Fintype Tg] [CharP K 2]
open PayingToy
variable {T : Full B K' K1 K ι E Gc Gs Cs Sp Tg} {V : Side K} (r : NRow) (D : Led V) {ek} (dv : Dev T V ek)
  (hp : V.par.pb D.f.l = false)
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
/-- The programs of the block proof are those of the types; approvals are of the device's type; no block has a full item; V accepts, but for chance 2^-7,
a mint, 100 blocks and a real payment with change. -/
def Pays2 (a : Read.Both) : Prop := (∃ deg κ hκ bat, a.t.Named deg (κ := κ) hκ bat) ∧ (∀ id, a.X.appr id → a.ap id) ∧ a.X.G = a.V.fm ∧ ∃ D : Led a.V, D.Real ∧
  a.X.p.Outs (fun o => (o.lg = D.lg ∧ o.claims = D.claims ∧ o.named = D.named ∧ o.files = []) ∧ ∀ b, some b ∈ o.moves → ∀ z y, .full z y ∉ b.ents) ∧
  1 - 1 / 2 ^ 7 ≤ a.X.p.val (fun _ => a.G.μ) (fun tr o => ind (Ends a.X.bare (102, [(⟨101, D.f⟩, D.x)], minted 0 D.mint) tr
    (a.u.closer.seals.v9 (tr ∘ a.u.closer.call) id o))) fun _ => none
variable (T) in
theorem iG : T.IsLeaf (C := car T V) (std T V) (SK T V D.w r) .grp (tp T V D.w r).lf 1024 128 512 Rig.ntG := isG T V D.w r _ _
variable (T) in
noncomputable def hN : LeafFmt T.sy (std T V) (SK T V D.w r) .grp :=
  (iG T r D).lf ⊥ (fun ρ => T.dL.en ρ.1.2.1.2.2.2.2) (fun _ => T.dL.en_inj _) fun ρ p => mem_image.trans
    ⟨fun ⟨_, m, e⟩ => by obtain ⟨q, rfl⟩ := (T.dL.all _ _).mp m; exact ⟨q, (T.tip_ix (C := car T V) (·.1.2.1) 0 (fun _ => (D.w, 0)) r.e _).symm.trans e⟩,
      fun ⟨q, e⟩ => ⟨_, (T.dL.all _ _).mpr ⟨q, rfl⟩, (T.tip_ix (C := car T V) (·.1.2.1) 0 (fun _ => (D.w, 0)) r.e _).trans e⟩⟩
variable (T) in
theorem hN_shows (st nv) : ∃ u ys, ((hN T r D).lay rfl).Shows ⟨.grp, hd0 T D, st, nv⟩ u ys (bg T D.w r (hd0 T D)) :=
  (hN T r D).shows rfl (fun i _ => shape T D.w r _ i) ⟨rfl, fun _ _ => rfl⟩ (fun _ _ _ x => x.2.2.elim) fun q => ⟨zs_len _, nofun⟩
variable (hf : V.fill = T.std.fill) {π : B →ₗ[F2] K} (lo : Low T.sy π)
noncomputable def base := Rig.base (C := car T V) (T := T.toRig) (D := std T V) (Z := Z r D dv) rfl ⟨hf, dv.hH⟩ lo rfl
/-- The type of heads with four names: the prover's inputs spell the group's head. -/
theorem head_cut : ∃ i : Cut (base r D dv hf lo) (T.NN T.p1), let l := i.prog (M := T.NN T.p1) T.N0ok.deg T.κ.linearIndependent false
    (l.g.s ≤ 20 ∧ l.g.nr ≤ 2 ^ 19) ∧ ∀ g a n, Trio r D dv hp g a n → i.kind (.inr (.inl g)) ∧ ∃ v, l.Meets [g] v ∧ (l.dec [g] v).2.2 = eta T r D := by
  obtain ⟨h1, h2, -, h3⟩ := lows_named (a := base r D dv hf lo) (M := T.NN T.p1) T.N0ok.deg T.κ.linearIndependent false (hN T r D) rfl (r0 T V D.w)
  have f : ((std T V).fl (64 + (hN T r D).nO) - 1) / 68 + 1 + (std T V).dep .grp + 4 ≤ 20 := by
    rw [fl]; show (68 * ((64 + 128 + 71) / 68) - 1) / 68 + 1 + 3 + 4 ≤ 20; decide
  refine ⟨.low (hN T r D) rfl (r0 T V D.w), ⟨h1.trans_le f, h2.trans_le ((Nat.add_le_add_right (Nat.mul_le_mul_right _ (h1.trans_le f)) _).trans (by decide))⟩,
    fun g a n t => ?_⟩
  have ig : g.id = .grp := t.1.1.1.1
  have ck := (check_iff T V D.w r).1 (t.1.fine hp).1.2.1
  have hd : g.hd = hd0 T D := t.1.1.1.2.1
  have p0 : V.par.pb ((Z r D dv).stm g.hd).f.l = false :=
    (congrArg V.par.pb ((congrArg (fun x => ((Z r D dv).stm x).f.l) hd).trans (congrArg (·.l) D.xf))).trans hp
  refine ⟨⟨g, rfl, ig, p0⟩, ?_⟩
  replace h3 := h3 g ig p0
  obtain ⟨_, _, _, _⟩ := g
  cases ig; cases hd
  obtain ⟨w, ys, sh⟩ := hN_shows T r D _ _
  exact h3.2 _ w ys sh ck ((same0 D hp).tie (tie0 D))
/-- The type of tops: the prover's inputs spell the node's body wherever Check reads. -/
theorem top_cut : ∃ i : Cut (base r D dv hf lo) (T.NN T.p1), let l := i.prog (M := T.NN T.p1) T.N0ok.deg T.κ.linearIndependent false
    (l.g.s ≤ 1984 ∧ l.g.nr ≤ 2 ^ 19) ∧ ∀ g a n, Trio r D dv hp g a n → i.kind (.inr (.inr (nodeOcc n g a))) ∧
      ∃ v, l.Meets [n] v ∧ Agree n (l.dec [n] v).1 (nb r D dv hp [g, a] n.hd fun i => (n.st i).ρ) := by
  obtain ⟨_, s, u, x⟩ := (i1 T r D).tabled (r0 T V D.w) 0 0 0 (b0 T V)
  obtain ⟨t1, t2, t3⟩ := tops_named (a := base r D dv hf lo) (M := T.NN T.p1) T.N0ok.deg T.κ.linearIndependent false _ ⟨(i1 T r D).nf, 8, le_rfl, by rw [u]; rfl⟩ s.has
  have c : Nat.card (Cell 31) ≤ 1984 ∧ Nat.card (Cell 31) * 141 + Nat.card Sc ≤ 2 ^ 19 := by simp
  refine ⟨.top _ ⟨(i1 T r D).nf, 8, le_rfl, by rw [u]; rfl⟩ s.has, ⟨t1.trans_le c.1, t2.trans_le c.2⟩, fun g a n t => ⟨⟨_, rfl, t.node.1⟩, ?_⟩⟩
  obtain ⟨rg, ck, w, ys, sh⟩ : (s.toKin.lay ⟨0, one_pos⟩).Range n ∧ (S T r D).Check n (nb r D dv hp [g, a] n.hd fun i => (n.st i).ρ) ∧
    ∃ w ys, (s.toKin.lay ⟨0, one_pos⟩).Shows n w ys (nb r D dv hp [g, a] n.hd fun i => (n.st i).ρ) := by rw [u]; exact t.node.2.1
  exact (t3 n t.node.1).2 x (fun _ _ => trivial) _ w ys rg sh ck
theorem cuts : ∃ i : Bool → Cut (base r D dv hf lo) (T.NN T.p1), let l := fun τ => (i τ).prog (M := T.NN T.p1) T.N0ok.deg T.κ.linearIndependent false
    (((l false).g.s + (l true).g.s ≤ 2048) ∧ ∀ τ, (l τ).g.nr ≤ 2 ^ 19) ∧ ∀ g a n, Trio r D dv hp g a n →
      ∀ τ, let y : Shown (S T r D) := bif τ then .inr (.inr (nodeOcc n g a)) else .inr (.inl g)
        (i τ).kind y ∧ ∃ v, (l τ).Meets (recs y) v ∧ Gd r D dv hp g a n (recs y) ((l τ).dec (recs y) v) := by
  obtain ⟨i, ⟨a1, a2⟩, a3⟩ := head_cut r D dv hp hf lo
  obtain ⟨j, ⟨b1, b2⟩, b3⟩ := top_cut r D dv hp hf lo
  refine ⟨fun τ => bif τ then j else i, ⟨(Nat.add_le_add a1 b1).trans (by decide), Bool.rec a2 b2⟩, fun g a n t => ?_⟩
  have ig : g.id = .grp := t.1.1.1.1
  have ne : g ≠ n := fun e => by rw [e, t.node.1] at ig; cases ig
  rintro (_ | _)
  · obtain ⟨k, v, m, e⟩ := a3 g a n t
    exact ⟨k, v, m, fun _ => e, fun e => absurd (List.cons.inj e).1 ne⟩
  · obtain ⟨k, v, m, e⟩ := b3 g a n t
    exact ⟨k, v, m, fun e => absurd (List.cons.inj e).1 ne.symm, fun _ => e⟩
include dv hp hf lo in
theorem case_met (mk : Marks (hB T.sy T.P.p)) (rc : T.P.RC = 0) (re : D.Real) {s} (hw : witAt s V = D.w)
    (hs : ∀ qs : ℕ → Ports (Wd 64), (∀ u ∈ [(qs 0).B, (qs 0).B', (qs 0).y0 0, (qs 0).y0 1, (qs 0).y1 0, (qs 0).y1 1], u ∈ [D.q.B, D.q.B', D.q.y0 0, D.q.y0 1, z64]) →
      NoColl (fun c => V.par.bits (V.par.h c)) (V.fm.only (View.short ⟨102, [(⟨101, D.f⟩, qs)], minted 0 D.mint, D.lg, D.claims ++ D.named, []⟩)))
    (row : r ∈ srows) (K0 : 403 ≤ r.K) (n : ℕ) (lo' : 2 ^ 102 ≤ n) (hi : (n : ℝ) ^ 10 ≤ 2 ^ r.bits) : ∃ a : Read.Both, a.r = r ∧ a.n = n ∧ Pays2 a := by
  have k := (srows_sealed r row).holds
  have bo := both T V D.w r (wide T) T.x2 rfl rfl k K0
  have pa := parsed T V D.w r (wide T) T.x2 rfl rfl
  have bt := bo.built_of (Y0 T V D.w r) pa
  have ok : (S T r D).OK := (bt.ok k).sys
  obtain ⟨i, sz, cl⟩ := cuts r D dv hp hf lo
  obtain ⟨t, nm, hon, _, sp⟩ := cells_two _ _ i sz T.cs.1 T.p.hL (Nat.card_eq_fintype_card.symm.trans T.cι)
  choose! sh h1 h2 using fun g a n (x : Trio r D dv hp g a n) => sp _ _ (cl g a n x)
  obtain ⟨m, p, cs, ou, wn⟩ := t.types.mine3' (blank _ _) hon bt.lk (lg T r D) (la r D dv) (ln r D dv hp) ⟨fun i => ((0 : K), i), fun _ _ e => (Prod.mk.inj e).2⟩
    (j := fun _ => (0 : K)) ⟨rfl, rfl⟩ sh (Gd r D dv hp) (fun g a k n x y z => h1 g a n ⟨⟨x, y⟩, k, z⟩)
    (fun g a n => out T r D (ents T r D g a n (b0 T V)) true) (out T r D [] false)
  let Θ := t.types.closer' (blank _ _) (spec T r D) m
  have ou' : p.OutsT (fun tb o => o = out T r D [] false ∨ ∃ g a n, Trio r D dv hp g a n ∧ o = out T r D (ents T r D g a n (b0 T V)) true ∧
      ∀ e : Ent (F T D.w r), Θ.seals.V9 (tb ∘ Θ.call) e.bare → ∃ β, Gd r D dv hp g a n (recs e.bare) β ∧ Θ.seals.read (tb ∘ Θ.call) e = e.bare.fill β) fun _ => none :=
    Wp.OutsT.imp (fun _ _ => .imp_right fun ⟨g, a, k, n, u, y, z, e⟩ => ⟨g, a, n, ⟨⟨u, y⟩, k, z⟩, e⟩) _ _ ou
  have os : p.Outs fun o => (o.lg = D.lg ∧ o.claims = D.claims ∧ o.named = D.named ∧ o.files = []) ∧ ∀ b, some b ∈ o.moves → ∀ z y, .full z y ∉ b.ents := by
    refine Wp.OutsT.outs ?_ _ _ ou'
    rintro _ _ (rfl | ⟨g, a, n, -, rfl, -⟩) <;> refine ⟨⟨rfl, rfl, rfl, rfl⟩, fun b m z y => ?_⟩ <;>
      simp only [out, MergedToy.mv, List.cons_append, List.mem_cons, List.mem_append, List.mem_replicate, Option.some.injEq, List.not_mem_nil, or_false] at m <;>
      rcases m with rfl | ⟨-, rfl⟩ | rfl <;> simp [ents]
  have wk := hyp r D dv hp mk rc ok p cs Θ ou' (n := n) (le_trans (by norm_num) lo') (by
    have := k.wb.1; exact_mod_cast (by positivity : (0 : ℝ) < 1 + r.a * 2 ^ 14).trans_le k.wb.2.2.2.2.2.2.1) (k.W0 r.cm)
    (Wk := fun c : Bool => bif c then r.W 64 else r.W r.dg) fun c => by cases c <;> exact k.W0 _
  exact ⟨{ C := car T V, B := B, K4 := K', K1 := K1, Bs := K', Kt := K, Yy := ι, Jb := Fin 128, Bk := K, L := K, J := _, I := _, A1 := _, A2 := _, T2 := _
           Eq := _, σ := _, Q := _, M := T.NN T.p1, D := std T V, V := V, r := r, π := _, ap := _, n := n
           E := E, Gc := Gc, Gs := Gs, Cs := Cs, Sp := Sp, Tg := Tg, T := wide T, x := T.x2, R0 := R0 T V D.w r, S := S0 T V D.w r, hR := rfl
           r0 := r0 T V D.w, p := T.p, k2 := _, kind := _, emb := _, row := row, both := bo
           hn := by rintro (_ | _ | _) <;> simp [std, Full.std, Mt.ty, Ty.node]
           slice := _, parsed := pa, G := _, X := told r D dv p cs, a := base r D dv hf lo, t := t, u := {Θ with}
           wits := ⟨by
             rintro _ _ _ ⟨⟩
             exact ⟨tp T V D.w r, fun w => Rig.wn w, PaidCells.cst s, rfl, fun _ _ => rfl, fun _ _ =>
               hw.symm.trans (congrArg (witAt · V) (PaidCells.cst_bytes s _).symm)⟩, rfl, rfl⟩
           N := 3, hT := hi, hN := by norm_num, fields := le_trans lo' (by omega), work := wk
           names := ((Law.P_mono _ (no_short r D dv hp p cs Θ ou' hs)).trans (Law.P_false _).le).trans (by positivity) }, rfl, rfl,
    ⟨_, _, _, _, nm⟩, fun _ => id, rfl, D, re, os, wn _ fun tb g a k n x y z ag aa nm an v => accepts r D dv hp p cs Θ ⟨x, y⟩ z ag aa nm an
      (List.forall_mem_cons.2 ⟨(h2 g a n ⟨⟨x, y⟩, k, z⟩ false).elim (v _), List.forall_mem_singleton.2 ((h2 g a n ⟨⟨x, y⟩, k, z⟩ true).elim (v _))⟩)⟩
end MergedToy.OnCells
