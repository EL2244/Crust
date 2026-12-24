import PayingToy.PaidPremises
import PayingToy.ChainLedgerSide
/-! The finders never win, V accepts, the join. -/
open Finset Classical Module
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace GroupKit
open PayingToy (Led)
open LoggedLedger TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car LoggedLedger.Frame LoggedLedger.ApprovalProof LoggedLedger.ApprovalProof.Plan WitnessLedger WitnessLedger.Par WitnessLedger.Real LoggedLedger.NarrowNodeRig
variable {B K' K1 K ι E Gc Gs Cs Sp Tg : Type} [Field B] [Field K'] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [Algebra B K']
  [Algebra K' K] [IsScalarTower B K' K] [IsScalarTower F2 B K] [Fintype B] [Fintype K'] [Fintype K] [Fintype ι]
  [Field K1] [Algebra B K1] [Algebra K1 K] [IsScalarTower B K1 K] [Fintype K1] [Field E] [Algebra E B] [Algebra E K] [IsScalarTower E B K]
  [CharP B 2] [Fintype E] [Fintype Gc] [Nonempty Gc] [Fintype Gs] [Fintype Cs] [Fintype Sp] [AddCommGroup Tg] [Fintype Tg] [CharP K 2]
theorem _root_.LoggedLedger.Wp.Outs.imp {W A O : Type} {G G' : O → Prop} {p : Wp W A O} (h : p.Outs G) (k : ∀ o, G o → G' o) : p.Outs G' := by
  induction p with
  | done o => exact k o h
  | coin _ _ _ ih => exact fun i => ih i (h i)
  | ask _ _ ih => exact fun i => ih i (h i)
theorem fwd {S : CompiledLine.Sys} {Bd : Heads S} {P : Par S.Hash} (Y : Reads Bd P) {C : Type} (g : S.Hash → C) {l : List P.Cl}
    (h : NoColl (fun c => g (P.h c)) (Y.G.only l)) : ¬ Found (fun a => g (S.h a)) ((Y.G.only l).map Y.enc) := fun f => found_iff.mp f <|
  List.forall_mem_map.2 fun a x => List.forall_mem_map.2 fun b y e => congrArg _ (h a x b y (by
    dsimp only at e ⊢; rwa [← Y.h_eq _ (Y.G.mem_only.1 x).2, ← Y.h_eq _ (Y.G.mem_only.1 y).2] at e))
/-- The chain that V holds at the end of the run, as stage1_spec computes it, is the mint and the payment. -/
def Ends {S : CompiledLine.Sys} {F : Fmt S} {is : F.Is} {P : Par S.Hash} (X : Bare is P) (ch : ℕ × Trail P) (tr : X.X.Tab) (o : Out F P) : Prop :=
  let c := trail X.δ (X.moves tr o); (c.1.len, c.2) = ch
theorem ends {S : CompiledLine.Sys} {F : Fmt S} {is : F.Is} {P : Par S.Hash} (X : Bare is P) {ch tr n mint f e mo} {o : Out F P} (h : o.moves = mv n mint f e mo)
    (k : let C := fun b xs => decide (X.Covers tr b xs); C ⟨[], mint, [], true⟩ [] = true → C ⟨[], [], [], true⟩ [] = true →
      let c := trail X.δ (.apply [] mint (C ⟨[], mint, [], true⟩) :: List.replicate n (.apply [] [] (C ⟨[], [], [], true⟩)) ++
        [.apply [f] [] (C ⟨[f], [], [e], mo⟩)]); (c.1.len, c.2) = ch) : Ends X ch tr o := by
  unfold Ends Bare.moves
  rw [mv_ops h fun b xs => decide (X.Covers tr b xs)]
  exact k (decide_eq_true ⟨rfl, nofun, nofun⟩) (decide_eq_true ⟨rfl, nofun, nofun⟩)
theorem brk_fwd {S : CompiledLine.Sys} {F : Fmt S} {is : F.Is} {P : Par S.Hash} {Γ : Game is P} {k} (s : Γ.Stage1 k) (H w)
    (h : NoColl (fun c => P.cut (P.h c)) (Γ.G.only ((Γ.view1 H).all (Γ.rings1 H w)))) : ¬ Found (fun a => s.flat.cut (S.h a)) (s.flat.brk H w) :=
  fwd Γ.toReads P.cut h
variable {T : Full B K' K1 K ι E Gc Gs Cs Sp Tg} {V : Side K} (m : ℕ) (r : NRow) (D : Led V) {ek} (dv : Dev T V ek)
theorem short_eq : View.short ⟨102, [(⟨101, D.f⟩, fun _ => q' D)], minted 0 D.mint, D.lg, D.claims ++ D.named, []⟩ =
    View.short (P := V.par) ⟨102, [(⟨101, D.f⟩, fun _ => D.q)], minted 0 D.mint, D.lg, D.claims ++ D.named, []⟩ := by
  obtain ⟨a, b, c⟩ := same D.rel (tie0 D)
  simp only [View.short, List.flatMap_singleton, tieCalls, b, c, (a 0 two_pos).1, (a 0 two_pos).2, (a 1 one_lt_two).1, (a 1 one_lt_two).2]
section
variable {G : Spec (sys T m r D)} (p : Wp G.W G.A (Out (fm (kit T V m (q' D) D.w r) (std T V m).w) V.par)) {Q Fd : ℕ}
  (cs : p.Costs (fun w => (G.flds w).length) Q Fd)
  (Θ : Closer K' K K ι (Fin 128) (Z m r D dv) G K) (hdec : ∀ τ y v, Θ.dec τ (Θ.key y) v = dc T m r D y) (m7 : m ≤ 7)
  (sh : p.Outs fun o => ∃ g a, g.hd = hd0 m D ∧ g.nv = nv0 T m ∧ o = out T m r D g a)
include hdec m7 sh
theorem no_shortCol (H) : ¬ (gm m r D dv p cs Θ).ShortCol H := by
  rw [Game.ShortCol]
  rcases gm_view m r D dv p cs Θ hdec m7 sh H with e | e <;> rw [e]
  · exact fwd (Z m r D dv) V.par.bits D.short0
  · exact fwd (Z m r D dv) V.par.bits (short_eq D ▸ D.short1)
theorem no_brk (H) {k} (s : (gm m r D dv p cs Θ).Stage1 k) (tp) : ¬ Found (fun a => s.flat.cut ((sys T m r D).h a)) (s.flat.brk H (s.flat.wit H tp)) := by
  let Γ := gm m r D dv p cs Θ
  have w : ∀ y g, Γ.wit ((LoggedLedger.pick (Γ.Has H y g)).elim Γ.w0 fun u => s.flat.wit H tp u.1 u.2) = D.w := fun y g => by
    cases u : LoggedLedger.pick (Γ.Has H y g) with
    | none => rfl
    | some z =>
      obtain ⟨i, j, -⟩ := gm_sel m r D dv p cs Θ hdec m7 sh (pick_mem u).1
      obtain ⟨⟨⟨_, _, _, _⟩, _, _⟩, _⟩ := z
      cases i; cases j; rfl
  refine brk_fwd (Γ := Γ) s H _ ?_
  simp only [Game.rings1, w]
  rcases gm_view m r D dv p cs Θ hdec m7 sh H with e | e <;> rw [show Γ.view1 H = _ from e]
  exacts [D.wide0, D.wide1]
/-- Both finders of stage 1 never win. -/
theorem hyp (lf cls) {n : ℕ} (hn : 2 * Q ≤ n) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ((told m r D dv p cs).bare.stage1 Θ.seals Θ.call (k := false) lf cls).flat.Hyp Q n a b := by
  have u := fun H π => gm_sel m r D dv p cs Θ hdec m7 sh (H := H) (π := π)
  obtain ⟨x, y⟩ := (told m r D dv p cs).budgets lf Θ.seals Θ.call
  refine ⟨x, by omega, fun s => (y s).trans hn, ha, hb, never _ (Flat.no_dev _ u) _, never _ (fun H tp ⟨_, z⟩ => z.elim ?_ fun z =>
    no_brk m r D dv p cs Θ hdec m7 sh H _ tp z.2) _⟩
  rintro ⟨π, s, π', c, i, f, t, g, z⟩
  obtain ⟨_, o⟩ := Flat.of_table _ t
  rw [Flat.same_bd _ u f.1.2.1 o g.1, clash_same] at z
  exact z.1 rfl
omit hdec sh
/-- V ends on the chain with the payment. -/
theorem accepts {tb g a} (g1 : g.id = true ∧ g.hd = hd0 m D ∧ g.nv = nv0 T m) (a1 : a.id = false ∧ a.hd = hd0 m D) (ag : G.Asked tb g) (aa : G.Asked tb a)
    (v : Θ.seals.V9 (tb ∘ Θ.call) (ent T m r D g a).bare) : let X := told m r D dv p cs
    Ends X.bare (102, [(⟨101, D.f⟩, D.x)], minted 0 D.mint) tb (Θ.seals.v9 (tb ∘ Θ.call) id (X.toReads.whole (out T m r D g a))) := by
  intro X
  obtain ⟨_, _, st, _⟩ := g
  obtain ⟨_, _, sa, na⟩ := a
  obtain ⟨rfl, rfl, rfl⟩ := g1
  obtain ⟨rfl, rfl⟩ := a1
  refine ends X.bare (mv_v9 X.bare Θ.seals rfl _ id) fun a b => (D.trail _ _ _ a b).trans (if_pos (decide_eq_true
    ⟨Bool.and_eq_true_iff.2 ⟨decide_eq_true ?_, decide_eq_true v⟩, List.forall_mem_cons.2 ⟨ag.v7 rfl (mem_univ _) trivial,
      List.forall_mem_singleton.2 (aa.v7 rfl (mem_singleton_self _) trivial)⟩, List.forall_mem_singleton.2 fun i l =>
      .inl ⟨_, _, .head _, rfl, rfl, rfl, ?_, fun _ => ⟨_, rfl, rfl, rfl⟩⟩⟩))
  · intro z y u c k
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj (List.mem_singleton.1 u))
    exact ⟨_, _, nv0 T m, u, rfl, (pick0 m r D m7).trans ((gs0 m r D dv).1 k).symm⟩
  · rw [one] at l
    refine (congrArg (no V m _) ((if_pos rfl).trans (congrArg some (pick0 m r D m7)))).trans ?_
    show (m + 1) * 0 + (0 : Fin (m + 1)).1 = i
    rw [Fin.val_zero]; omega
end
theorem past_len {C : Car} (x : C.Rec) : ∀ i, (x.past i).length = i
  | 0 => rfl
  | i + 1 => congrArg (· + 1) (past_len x i)
/-- The honest pair passes the tests that the seal proves. -/
theorem passes (m7 : m ≤ 7) {st sa na b} (c1 : (sys T m r D).Check ⟨true, hd0 m D, st, nv0 T m⟩ (b0 T m r D))
    (c2 : (sys T m r D).Check ⟨false, hd0 m D, sa, na⟩ b) (c3 : b.y.2.1 = (T.σ.pcw (V.par.Lk D.k (V.Fk D.z))).1) :
    let y := (ent T m r D ⟨true, hd0 m D, st, nv0 T m⟩ ⟨false, hd0 m D, sa, na⟩).bare; (Z m r D dv).Passes (y.fill (dc T m r D y)) := by
  intro y
  have e : (dc T m r D y).1 = b0 T m r D := congrArg (bd T V m (q' D) D.w r (hd0 m D)) (pick0 m r D m7)
  have n : (Z m r D dv).no (hd0 m D) (grp (S := sys T m r D) ⟨true, hd0 m D, st, nv0 T m⟩) = 0 :=
    congrArg (no V m _) ((if_pos rfl).trans (congrArg some (pick0 m r D m7)))
  refine ⟨(congrArg ((sys T m r D).Check _) e).mpr c1, (congrArg₂ (Tie D.x.f) n ((congrArg (fun b : (sys T m r D).Body => port (q' D) b.y.1) e).trans
    (port0 m r D))).mpr ((same D.rel (tie0 D)).tie (tie0 D)), fun a h => ?_⟩
  obtain rfl := Option.some.inj h
  refine epsilon_spec (p := fun b' => ∀ a ∈ some (leafOcc (S := sys T m r D) ⟨false, hd0 m D, sa, na⟩), (sys T m r D).Check a.rc b' ∧
    T.σ.pc (C := car T V m) (dc T m r D y).1.y = T.σ.pc (C := car T V m) b'.y) ⟨b, fun a h => ?_⟩ _ rfl
  obtain rfl := Option.some.inj h
  rw [e, pc0]
  exact ⟨c2, ((congrArg (parse T.σ.pcw) c3).trans (parse_eq _ _)).symm⟩
variable (T) in
noncomputable def spec : Spec (sys T m r D) := @Spec.std _ (inferInstanceAs (Fintype Bool)) (.plain _) Unit none
variable (T) in
noncomputable def lp : Lp (spec T m r D) := ⟨true, hd0 m D, nv0 T m, fun l => (std T V m).w.D (kit T V m (q' D) D.w r).h true ((b0 T m r D).τ l.length),
  fun l => good T l.length, rfl, ⟨(by decide : 6 ≤ 7), (by decide : 2 ≤ 8), fun i _ => (by unfold bL; split <;> decide : bL i ≤ 32)⟩,
  ⟨trivial, rfl, rfl⟩, fun l _ => good_half T _⟩
noncomputable def la : Lp (spec T m r D) := ⟨false, hd0 m D, 0, (check_app m (q' D) D.w r dv (hd0 m D) D.k D.z).choose, fun _ _ => ¬ False, rfl,
  ⟨(by decide : 2 ≤ 7), (by decide : 2 ≤ 8), fun _ _ => Nat.zero_le _⟩, ⟨trivial, rfl, rfl⟩, fun l _ => by rw [Law.P_not, Law.P_false]; norm_num⟩
theorem gives (m7 : m ≤ 7) {g a} (u : (lp T m r D).Gives g) (v : (la m r D dv).Gives a) :
    (Z m r D dv).Passes ((ent T m r D g a).bare.fill (dc T m r D (ent T m r D g a).bare)) := by
  obtain ⟨_, _, st, _⟩ := g
  obtain ⟨_, _, sa, _⟩ := a
  obtain ⟨⟨rfl, rfl, rfl⟩, -, u⟩ := u
  obtain ⟨⟨rfl, rfl, rfl⟩, -, v⟩ := v
  obtain ⟨b, b1, b2⟩ := (check_app m (q' D) D.w r dv (hd0 m D) D.k D.z).choose_spec sa 0 fun i l => (v i l).1
  exact passes m r D dv m7 (check_grp T V m _ _ r (pick0 m r D m7) (pays m r D) (fun i l => (u i l).1.trans (congrArg
    (fun n => (std T V m).w.D (kit T V m (q' D) D.w r).h true ((b0 T m r D).τ n)) (past_len _ i))) (u 0 (Nat.zero_le _)).2) b1 b2
/-- **All premises of stage1_spec**, for a program whose payment V accepts but for chance 2^-8. -/
theorem met (m7 : m ≤ 7) (lf) :
    ∃ (G : _) (X : Told (framed_is (kit T V m (q' D) D.w r) (std T V m).w) V.par G) (Θ : Closer K' K K ι (Fin 128) X.toReads G K) (cls : _),
    X.toReads = Z m r D dv ∧ X.p.Outs (fun o => o.lg = D.lg ∧ o.claims = D.claims ∧ o.named = D.named ∧ o.files = []) ∧
    (∀ c ∈ crows, ∀ n : ℕ, 2 ^ 102 ≤ n → X.Fd ≤ 8 * n ∧ let Γ := (X.bare.whole.reading Θ.seals Θ.call).game
      (X.bare.stage1 Θ.seals Θ.call (k := false) lf cls).flat.Hyp X.Q n (c.W 60) (c.W 62) ∧ Γ.M.law.P Γ.ShortCol ≤ 0) ∧
    1 - 1 / 2 ^ 8 ≤ X.p.val (fun _ => G.μ) (fun tr o => ind (Ends X.bare (102, [(⟨101, D.f⟩, D.x)], minted 0 D.mint) tr
      (Θ.seals.v9 (tr ∘ Θ.call) id (X.toReads.whole o)))) fun _ => none := by
  obtain ⟨Θ, ⟨hon, ⟨ex⟩⟩, cv, hdec, cl⟩ := native_types (B := K') (Z m r D dv) T.P.kp (dc T m r D) (d0 T m r D) T.cs.1 T.p.hL
    (Nat.card_eq_fintype_card.symm.trans T.cι)
  have : Nonempty Θ.Sh := ⟨(⟨[], nofun, by simp⟩, ex)⟩
  choose! sh h1 h2 using fun g a u v => cl _ (gives m r D dv m7 (g := g) (a := a) u v)
  obtain ⟨n, p, cs, ou, wn⟩ := Θ.mine (d0 T m r D) hon (lp T m r D) (la m r D dv) (.refl _) sh
    (fun g a x y => ⟨h1 g a x y, by rw [GroupPlan.bits_nil _ cv]; exact Nat.zero_le _⟩) (out T m r D) (out T m r D (g0 T m r D) (g0 T m r D))
  have s : p.Outs fun o => ∃ g a, g.hd = hd0 m D ∧ g.nv = nv0 T m ∧ o = out T m r D g a := ou.imp fun o h =>
    h.elim (fun e => ⟨_, _, rfl, rfl, e⟩) fun ⟨g, a, x, _, e⟩ => ⟨g, a, x.1.2.1, x.1.2.2, e⟩
  refine ⟨_, told m r D dv p cs, Θ.closer' _ _ n, fun _ _ _ _ => rfl, rfl, s.imp (by rintro _ ⟨_, _, -, -, rfl⟩; exact ⟨rfl, rfl, rfl, rfl⟩),
    fun c row t ht => ?_, wn _ fun tb g a x y ag aa v => accepts m r D dv p cs _ m7 x.1 ⟨y.1.1, y.1.2.1⟩ ag aa ((h2 g a x y).elim (v _))⟩
  have w : ∀ m, 0 < c.W m := fun m => div_pos (wf0 _) (Nat.cast_pos.2 (crows_hold.2 c row).1.1)
  exact ⟨le_trans ht (by omega), hyp m r D dv p cs _ hdec m7 s lf (fun _ _ _ _ => rfl) (le_trans (by norm_num) ht) (w _) (w _),
    (Law.P_mono _ fun H h => no_shortCol m r D dv p cs _ hdec m7 s H h).trans (Law.P_false _).le⟩
end GroupKit
