import Join.SealFullKit
import Join.FourTypeKitWorks
/-! A seal that the seal test accepts, over a merged top, a head and a pair that pass. -/
open Finset Classical Module
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option maxRecDepth 4000
namespace LoggedLedger
open TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car LoggedLedger.Frame ApprovalProof ApprovalProof.Plan WitnessLedger WitnessLedger.Par WitnessLedger.Real
/-- A form with p = 0 that ties given ports. -/
theorem tie_low_exists {L : Type} [Field L] (V : Side L) (q : Ports (Wd 64)) (z : ∀ j, q.y1 j = z64) (g : Fin 8) :
    ∃ f : V.par.Form, V.par.pb f.l = false ∧ f.fee = 0 ∧ Tie f g q :=
  ⟨⟨⟨0, 16, 0, 0, (0, []), List.ofFn fun i => V.par.name (if i = g then q.B else q.B'), [], []⟩, 0, 0, ⟨zero 62, zero_len _⟩,
    fun i => V.par.name (q.y0 (i % 2)), 0, []⟩, decide_eq_false (by decide : ¬ (0 - 512) / 2 ^ 15 < (0 + 4096 - 1) / 2 ^ 15), rfl, fun j l => (if_pos (show 2 * g.1 + j < 16 by omega)).trans
      (congrArg (V.par.name ∘ q.y0) (by omega : (2 * g.1 + j) % 2 = j)), fun h => absurd (of_decide_eq_true h)
      (by decide : ¬ (0 - 512) / 2 ^ 15 < (0 + 4096 - 1) / 2 ^ 15), by fin_cases g <;> rfl, by fin_cases g <;> simp [Par.prev, groups], fun _ j _ => z j⟩
theorem tie_exists {L : Type} [Field L] (V : Side L) (q : Ports (Wd 64)) (z : ∀ j, q.y1 j = z64) (g : Fin 8) : ∃ f : V.par.Form, f.fee = 0 ∧ Tie f g q :=
  (tie_low_exists V q z g).imp fun _ => And.right
namespace NarrowNodeRig
variable {B K' K1 K ι E Gc Gs Cs Sp Tg : Type} [Field B] [Field K'] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [Algebra B K']
  [Algebra K' K] [IsScalarTower B K' K] [IsScalarTower F2 B K] [Fintype B] [Fintype K'] [Fintype K] [Fintype ι]
  [Field K1] [Algebra B K1] [Algebra K1 K] [IsScalarTower B K1 K] [Fintype K1] [Field E] [Algebra E B] [Algebra E K] [IsScalarTower E B K]
  [CharP B 2] [Fintype E] [Fintype Gc] [Nonempty Gc] [Fintype Gs] [Fintype Cs] [Fintype Sp] [AddCommGroup Tg] [Fintype Tg] [CharP K 2]
namespace Full
variable (T : Full B K' K1 K ι E Gc Gs Cs Sp Tg) (r : NRow)
open Polynomial in
/-- Full.pair, on any of the kits. -/
theorem pair' (Γ sl) : let F := fun id x b => (T.lays r Γ sl id).Range x ∧ (framed (T.kit r Γ sl) T.std.w).sys.Check x b ∧
      ∃ u ys, (T.lays r Γ sl id).Shows x u ys b;
    ∃ x y b c, x.id = .grp ∧ y.id = .app ∧ b.y.2.1 = c.y.2.1 ∧ F .grp x b ∧ F .app y c := by
  intro F
  let ρ0 : T.Cg' := (default : T.Cg)
  let s : (bytes T.car).Step := ⟨default, 0, default, (ρ0.1, ((Pi.single 0 (-T.τ), 0), ρ0.2.1.2), ρ0.2.2.1, 0, ρ0.2.2.2.2)⟩
  have tp : ∀ (w : ℕ) (o : Fin 32), (32 * w + o) % 32 = o := fun _ _ => by omega
  obtain ⟨x, b, d, ys, x1, x2, x3, x4, x5, x6, x7⟩ := (Rig.grp (T.isG r Γ sl)).zero rfl (fun _ => tp _) T.r0.hd 0 s
  obtain ⟨y, c, f, zs, y1, -, y3, y4, y5, y6, y7⟩ := (T.ap r Γ sl).zero rfl (fun _ => tp _) T.r0.hd 0 s
  refine ⟨x, y, b, c, x1, y1, ?_,
    ⟨x5, x7 (((Rig.grp (T.isG r Γ sl)).ver.acc _ _ _ _ x1 x5 x6).mp ?_), _, _, x6⟩,
    ⟨y5, y7 (((T.ap r Γ sl).ver.acc _ _ _ _ y1 y5 y6).mp ?_), _, _, y6⟩⟩
  · have k : ∀ {z} {g : Dat 56 z → B}, g = 0 → byts T.sy (seg 0 g) = byts T.sy (List.ofFn fun _ : Fin 56 => 0) := fun e =>
      (byts_rd T.sy (n := 56) (by simp)).symm.trans (congrArg _ (congrArg _ (funext fun _ => congrFun ((rd_seg _ _ id).trans (segL_nil _ e)) _)))
    exact ((congrArg (·.2.1) x6.y).trans (k (x4 0 3 (by decide)))).trans ((congrArg (·.2.1) y6.y).trans (k (y4 0 3 (by decide)))).symm
  · have g : ∀ i, Rig.gx (T.isG r Γ sl) (i + 1) (opt _ (Sum.elim d 0)) = 0 := fun i => segL_nil _ (x4 _ _ (by simp))
    refine (Rig.grp (T.isG r Γ sl)).e.pass_zero (fun q => free_of fun e => T.τ_out (algebraMap B K' ((Rig.grp (T.isG r Γ sl)).e.at x q ^ 640)) ?_) ((comp_eq (g 0).symm).symm.trans (map_zero _))
      ((comp_eq (g 4).symm).symm.trans (map_zero _)) ((comp_eq (g 4).symm).symm.trans (map_zero _))
      (fun i => (comp_eq (g (i + 1)).symm).symm.trans (map_zero _)) ((comp_eq (g 5).symm).symm.trans (map_zero _)) (fun _ _ => rfl)
      (fun _ => (zero_add _).trans (congrArg (·.2.2.2) x2)) fun _ _ => mul_zero _
    rw [x3] at e
    change eval _ (ClaimLayer.Mod (Pi.single (0 : Fin 640) (-T.τ))) = 0 at e
    rw [ClaimLayer.Mod, ClaimLayer.pol, Fintype.sum_eq_single (0 : Fin 640) fun _ n => by rw [Pi.single_eq_of_ne n, C_0, zero_mul]] at e
    rw [← IsScalarTower.algebraMap_apply, map_pow]
    simpa [add_neg_eq_zero] using e
  · have g : ∀ i k, (i, k) ≠ (0, 0) → segL (fun m => Sum.inl ((T.ap r Γ sl).ex i k m)) (Sum.elim f (0 : Fin 37 × (Fin 16 ⊕ Dat 177 ⊥) → B)) = 0 :=
      fun i k n => segL_nil _ (y4 _ _ n)
    exact (T.ap r Γ sl).e.pass_zero ((congrArg _ (y3 1)).trans (congrFun (Prod.mk.inj (Prod.mk.inj T.exQ.choose_spec.2.2.1).2).1 _))
      ((comp_eq (g 1 0 (by decide)).symm).symm.trans (map_zero _)) ((comp_eq (g 2 0 (by decide)).symm).symm.trans (map_zero _)) fun q =>
      (comp_eq ((comp_eq (segL_nil (u := Sum.elim f (0 : Fin 37 × (Fin 16 ⊕ Dat 177 ⊥) → B)) (fun x => .inr (q, .inr x)) rfl).symm).symm.trans (map_zero _)).symm).symm.trans (map_zero _)
variable (V : Side K) (ek : Wd 32 ≃ (Fin 32 → E)) (rd : Wd 48 ≃ (Fin 3 → K)) (dj : Disjoint T.Pk.A T.Fk.A) {π : B →ₗ[F2] K} (lo : Low T.sy π)
include dj lo
/-- y is a one over a four over four pairs l, against any answers G. From some length m of answers on, one seal holds y as a thin top,
a group p as a batched head and p with its approval a as a full item. -/
theorem nest (k : r.Holds) (K0 : r.K ≠ 0) (δ δ') (hd : T.car.Hd) (G) : ∃ sl U, ∃ (X : Setup U (T.sd V ek rd) Unit rd) (Θ : Types K K' K ι _ ℕ _ X.toReads)
    (l p a x y : _), T.Met r (Γ := T.gam r δ δ') (sl := sl) X Θ ∧ T.Good r .pair l ∧ T.Over r δ δ' sl (fun _ => (default, 8, .pair), hd.2) G (fun _ => l) x ∧
    T.Over r δ δ' sl (fun _ => (default, 33, .four), hd.2) G (fun _ => [x]) y ∧ ∀ (d0 G0) (op oa oy : (bytes T.car).Occ), op.rc = p → oa.rc = a →
      oy.rc = y → ∀ᶠ m in .atTop, ∃ H, ∀ i ∈ [.inr (.inr oy), .inr (.inl p), .inl (op, some oa)], (Θ.closer d0 G0 m).seals.V9 (some ∘ H) i := by
  obtain ⟨sl, m⟩ := T.met1 r V ek rd dj lo k K0 δ δ'
  obtain ⟨l, x, -, g, u, -, c, -⟩ := T.nested r δ δ' sl hd G
  obtain ⟨-, -, -, -, c1⟩ := T.slots r δ δ'
  obtain ⟨W, z, e⟩ := c1 _ _ c
  obtain ⟨⟨_, _, st, nv⟩, d, rfl, rfl, a1, a2, a3, w⟩ := (T.is1 r (T.gam r δ δ') sl).proves T.sp.2 (fun _ _ => id) id (fun _ => rfl)
    (fun _ => (default, 33, .four), hd.2) _ W z e G
  obtain ⟨⟨_, ph, ps, pn⟩, ⟨_, ah, as, an⟩, b, b', rfl, rfl, φ, fp, fa⟩ := T.pair' r (T.gam r δ δ') sl
  obtain ⟨F, fee, t⟩ := tie_exists (T.sd V ek rd) (port4 T.sy b.y.1) (fun _ => (hshB T.sy).symm_apply_eq.2 (funext fun o => by
    obtain ⟨-, -, u, ys, s⟩ := fp
    refine (congrArg (fun y : (bytes T.car).Port => rdS T.sy y.1 (128 + o)) s.y).trans (((Rig.grp (T.isG r _ sl)).pt_eq _ _).trans ?_)
    rw [LeafFmt.pt, dif_neg fun x => (Nat.le_add_right 128 o).not_gt x.1]
    exact T.s0.symm.trans (by fin_cases o <;> rfl))) ((T.kit r (T.gam r δ δ') sl).pick .grp pn)
  obtain ⟨U, X, Θ, ⟨e, m⟩, e1, e2⟩ := m (fun _ => ⟨F, z64, []⟩) fun _ => fee
  refine ⟨sl, U, X, Θ, l, ⟨.grp, ph, ps, pn⟩, ⟨.app, ah, as, an⟩, x, ⟨.one, _, st, nv⟩, m, g, u, ⟨rfl, a1, a2, fun c m => mem_singleton.mp m ▸ a3 0⟩, ?_⟩
  rintro d0 G0 ⟨_, p1, p2⟩ ⟨_, q1, q2⟩ ⟨_, y1, y2⟩ ⟨⟩ ⟨⟩ ⟨⟩
  obtain ⟨-, -, -, hon, s, n, z, m⟩ := m
  have tp : X.Ties ⟨.grp, ph, ps, pn⟩ ((fm _ _).hd .grp b.y b.rt) := by
    rw [Reads.Ties, e, e1, e2, grp, if_pos (by rfl)]; exact t
  obtain ⟨ζ, met, h⟩ := m [((.inl false, false), [.inr (.inr (.mk ⟨.one, (fun _ => (default, 33, .four), hd.2), st, nv⟩ y1 y2))]), ((.inr none, true), [.inr (.inl ⟨.grp, ph, ps, pn⟩)]), ((.inr (some true), false),
    [.inl (.mk ⟨.grp, ph, ps, pn⟩ p1 p2, some (.mk ⟨.app, ah, as, an⟩ q1 q2))])] ⟨fun a h => by
      have := (Nat.clog_le_iff_le_pow one_lt_two).2 (z a.1).2
      have : Nat.clog 2 a.2.length = 0 := by fin_cases h <;> exact Nat.clog_one_right 2
      have : Nat.clog 2 3 ≤ 2 := (Nat.clog_le_iff_le_pow one_lt_two).2 (by decide)
      show _ + Nat.clog 2 3 + _ ≤ _; omega,
    by have := (z (.inl false, false)).1; have := (z (.inr none, true)).1; have := (z (.inr (some true), false)).1; simp; omega⟩ (List.forall_mem_cons.2
      ⟨List.forall_mem_singleton.2 ⟨⟨_, rfl, rfl⟩, d, w⟩, List.forall_mem_cons.2 ⟨List.forall_mem_singleton.2 ⟨⟨_, rfl, rfl⟩, b, fp, tp⟩,
        List.forall_mem_singleton.2 (List.forall_mem_singleton.2 ⟨⟨rfl, rfl⟩, b, fp, tp, by rintro _ ⟨⟩; exact ⟨b', fa, φ⟩⟩)⟩⟩)
  refine (Θ.closer_closes d0 G0 ζ hon met).mono fun m c => ?_
  obtain ⟨H, u⟩ := lucky (Θ.wide d0 G0 m).μ
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at h ⊢
  exact ⟨H, h.imp (·.elim ((c H u).2 _)) (.imp (·.elim ((c H u).2 _)) (·.elim ((c H u).2 _)))⟩
end Full
end NarrowNodeRig
end LoggedLedger
