import Join.ExactTables
import Join.SealNest
import Join.WeightsToBounds
import Join.CellTypesExist
import Join.ShortTops
/-! One fixed rig at the format's sizes, and on it merge proofs of both sizes, their byte formats and tables, groups, block proofs and short headers.
The group's relation is a toy: its witness is one bit, equal to the header's statement. -/
open Finset Classical Module
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option maxRecDepth 4000
namespace LoggedLedger.NodeInstances
open TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car LoggedLedger.Frame ApprovalProof ApprovalProof.Plan
  WitnessLedger WitnessLedger.Par WitnessLedger.Real
/-- Fields of 2^16, 2^32, 2^64 and 2^128 elements, and the data of the kit of four types; the permutation is Keccak-p[1600, 12]. -/
structure Ground where
  (B K' K1 K ι E Gc Gs Cs Sp Tg : Type)
  [i1 : Field B] [i2 : Field K'] [i3 : Field K] [i4 : Algebra F2 B] [i5 : Algebra F2 K] [i6 : Algebra B K] [i7 : Algebra B K'] [i8 : Algebra K' K]
  [i9 : IsScalarTower B K' K] [i10 : IsScalarTower F2 B K] [i11 : Fintype B] [i12 : Fintype K'] [i13 : Fintype K] [i14 : Field K1] [i15 : Algebra B K1]
  [i16 : Algebra K1 K] [i17 : IsScalarTower B K1 K] [i18 : Fintype K1] [i19 : Field E] [i20 : Algebra E B] [i21 : Algebra E K]
  [i22 : IsScalarTower E B K] [i23 : CharP B 2] [i24 : Fintype E] [i25 : CharP K 2] [i26 : Fintype ι] [i27 : Fintype Gc]
  [i28 : Nonempty Gc] [i29 : Fintype Gs] [i30 : Fintype Cs] [i31 : Fintype Sp] [i32 : AddCommGroup Tg] [i33 : Fintype Tg]
  T : NarrowNodeRig.Full B K' K1 K ι E Gc Gs Cs Sp Tg
  π : B →ₗ[F2] K
  ek : Wd 32 ≃ (Fin 32 → E)
  rd : Wd 48 ≃ (Fin 3 → K)
  dj : Disjoint T.Pk.A T.Fk.A
  lo : Low T.sy π
  kec : ∃ sg : FlatLedger.Gate.KS ≃+ NodeRounds.St B K (Fin 68) (Fin 4), ∀ s, T.P.p (sg s) = sg (FlatLedger.Gate.perm 3 s)
attribute [instance] Ground.i1 Ground.i2 Ground.i3 Ground.i4 Ground.i5 Ground.i6 Ground.i7 Ground.i8 Ground.i9 Ground.i10 Ground.i11 Ground.i12 Ground.i13
  Ground.i14 Ground.i15 Ground.i16 Ground.i17 Ground.i18 Ground.i19 Ground.i20 Ground.i21 Ground.i22 Ground.i23 Ground.i24 Ground.i25
  Ground.i26 Ground.i27 Ground.i28 Ground.i29 Ground.i30 Ground.i31 Ground.i32 Ground.i33
theorem ground_exists : Nonempty Ground := by
  obtain ⟨B, K', K1, K, E, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, T, ρ, sg, π, kc, -, dj, lo⟩ := NarrowNodeRig.full_low 1
  have : CharP K 2 := charP_of_injective_algebraMap (algebraMap B K).injective 2
  obtain ⟨-, ⟨ek⟩, ⟨rd⟩⟩ := ser_exists T.p 12
  exact ⟨{B := B, K' := K', K1 := K1, K := K, E := E, T := T, π := π, ek := ek, rd := rd, dj := dj, lo := lo,
          kec := ⟨sg, fun s => by rw [kc]; exact keccak_p ρ sg s⟩, ..}⟩
noncomputable def g : Ground := ground_exists.some
/-- The rig at j = 31, the same rig at j = 35, the row of 111.1 bits, and the ledger's parameters. -/
noncomputable abbrev T := g.T
noncomputable def W : WideNodeRig.Full g.B g.K' g.K1 g.K g.ι g.E g.Gc g.Gs g.Cs g.Sp g.Tg :=
  {T with toRig := {T.toRig with x2 := T.pts _}}
noncomputable abbrev r := s35_60_1a
theorem row : r ∈ srows := .head _
theorem holds : r.Holds := (srows_sealed r row).holds
noncomputable def V : Side g.K :=
  ⟨⟨zero 31, zero_len _⟩, 2, 0, fun _ => z64, 0, fun _ => g.rd.symm 0, 0, 0, fun _ => [], by simp, fun _ _ => none, fun _ _ _ _ _ => true⟩

/-- The byte formats of the four-slot and one-slot merge proofs, at j = 31 and j = 35. -/
noncomputable def fmt4 : NodeFmt T.sy T.std (T.R0 r) .four := (T.is4 r _ _).nf
noncomputable def fmt1 : NodeFmt T.sy T.std (T.R0 r) .one := (T.is1 r _ _).nf
noncomputable def fmt4W : NodeFmt W.sy W.std (W.R0 r) .four := (W.is4 r _ _).nf
noncomputable def fmt1W : NodeFmt W.sy W.std (W.R0 r) .one := (W.is1 r _ _).nf

/-- The premises of node_one, in a built kit, at j = 31 and j = 35. -/
theorem one_ok : ∃ sl, let R := framed (T.kit r (T.gam r 0 0) sl) T.std.w
    R.Built g.K' g.K1 (T.Y0 r) r T.wt (· = .app) ∧ ∃ N : One (bytes T.car) g.B g.K1 63 402, N.Sizes 1 194 23 1 ∧ OneOK R .one (T.Y0 r) N := by
  obtain ⟨sl, b, -⟩ := T.works r holds (by decide) 0 0 (T.Y0 r)
  refine ⟨sl, b, ?_⟩
  rcases b.types .one with ⟨-, _, _, p⟩ | ⟨⟨⟩, -⟩ | ⟨_, p⟩ | ⟨N, p⟩
  exacts [(nomatch congrArg Sum.isLeft p.kind), (nomatch congrArg (Sum.elim (fun _ => 0) (·.last)) p.kind), ⟨N, p.sizes, b.one p⟩]
theorem one_okW : ∃ sl, let R := framed (W.kit r (W.gam r 0 0) sl) W.std.w
    R.Built g.K' g.K1 (W.Y0 r) r W.wt (· = .app) ∧ ∃ N : One (bytes W.car) g.B g.K1 63 454, N.Sizes 1 194 23 1 ∧ OneOK R .one (W.Y0 r) N := by
  obtain ⟨sl, b, -⟩ := W.works r holds (by decide) 0 0 (W.Y0 r)
  refine ⟨sl, b, ?_⟩
  rcases b.types .one with ⟨-, _, _, p⟩ | ⟨⟨⟩, -⟩ | ⟨_, p⟩ | ⟨N, p⟩
  exacts [(nomatch congrArg Sum.isLeft p.kind), (nomatch congrArg (Sum.elim (fun _ => 0) (·.last)) p.kind), ⟨N, p.sizes, b.one p⟩]

/-- The group type runs the seven-round protocol at the first certified row. -/
theorem seven_leaf : ∃ sl, Seven.Leaf (S := (framed (T.kit r (T.gam r 0 0) sl) T.std.w).sys) (T.tp r).toSeven .grp (T.tp r).wit := by
  obtain ⟨sl, b, -⟩ := T.works r holds (by decide) 0 0 (T.Y0 r)
  exact ⟨sl, (b.pay holds (T.pay r _ sl holds)).1.seven⟩

/-- A slot of j = 35 takes each of its own five lists. -/
theorem mix_own (li : WideNodeRig.Li) : ∃ lay, W.Mix (C := W.car) g.K1 T.x2 W.std (R0 := W.R0 r) rfl W.r0 W.p li.ts (W.gam r 0 0 li) lay :=
  let ⟨k, δ, δ', e⟩ := W.lists r 0 0 li; ⟨_, by rw [e]; exact .own k δ δ'⟩
/-- It also takes the four-slot and the one-slot merge proof of j = 31. -/
theorem mix_low : (∃ Γ lay, W.Mix (C := T.car) g.K1 T.x2 T.std (R0 := T.R0 r) rfl T.r0 T.p [.four] Γ lay) ∧
    ∃ Γ lay, W.Mix (C := T.car) g.K1 T.x2 T.std (R0 := T.R0 r) rfl T.r0 T.p [.one] Γ lay :=
  ⟨⟨_, _, .four (T.is4 r _ _) 0 0⟩, _, _, .one (T.is1 r _ _) 0 0⟩

/-- Four double stages that compute the twelve rounds of the permutation, over the field of 2^128 elements. -/
noncomputable def stages : Stages g.K T.P.kp :=
  .of (NarrowNodeRig.emb (by simp [Nat.card_eq_fintype_card.symm.trans T.cι])) _ _ (fun _ => rfl) fun _ => rfl
/-- A block proof with types for tops, heads, groups and pairs; a list of its types holds a one-slot top and meets all rows. -/
theorem types_met : ∃ sl U, ∃ (X : Setup U (T.sd V g.ek g.rd) Unit g.rd) (Θ : Types g.K g.K' g.K g.ι (Fin 128) ℕ (List g.K) X.toReads),
    T.Met r (Γ := T.gam r 0 0) (sl := sl) X Θ ∧ ∃ z o, o.rc.id = .one ∧ Θ.Met z ∧ ∀ d0, (Θ.lists d0).has z (.inr (.inr o)) := by
  obtain ⟨sl, m⟩ := T.met1 r V g.ek g.rd g.dj g.lo holds (by decide) 0 0
  obtain ⟨U, X, Θ, ⟨-, m⟩, -⟩ := m (fun _ => ⟨⟨⟨0, 0, 0, 0, (0, []), [], [], []⟩, 0, 0, ⟨zero 62, zero_len _⟩, 0, 0, []⟩, z64, []⟩) fun _ => rfl
  obtain ⟨-, x, -, -, -, -, c, -⟩ := T.nested r 0 0 sl T.r0.hd fun _ _ _ => default
  obtain ⟨-, -, -, -, c1⟩ := T.slots r 0 0
  obtain ⟨w, z, e⟩ := c1 _ _ c
  obtain ⟨⟨_, hd, st, nv⟩, d, ⟨⟩, -, -, -, -, f⟩ := (T.is1 r (T.gam r 0 0) sl).proves T.sp.2 (fun _ _ => id) id (fun _ => rfl) T.r0.hd _ w z e fun _ _ _ => default
  let o : (bytes T.car).Occ := .mk ⟨.one, hd, st, nv⟩ (fun _ => none) fun _ j => j.elim0
  have ⟨_, _, _, _, s, n, b, k⟩ := m
  obtain ⟨ζ, a, h⟩ := k [((.inl false, false), [.inr (.inr o)])] ⟨fun a h => by
      have := (Nat.clog_le_iff_le_pow one_lt_two).2 (b a.1).2
      obtain rfl := List.mem_singleton.1 h
      show _ + Nat.clog 2 1 + Nat.clog 2 1 ≤ _
      rw [Nat.clog_one_right]; omega, by have := (b (.inl false, false)).1; simp; omega⟩
    (List.forall_mem_singleton.2 (List.forall_mem_singleton.2 ⟨⟨_, rfl, rfl⟩, d, f⟩))
  exact ⟨sl, U, X, Θ, m, ζ, o, rfl, a, fun _ => h _ (.head _) _ (.head _)⟩
/-- The lists of that block proof. -/
theorem lists_met : ∃ sl, ∃ (U : Press (C := T.car) T.σ T.Q (T.kit r (T.gam r 0 0) sl) T.std.w T.Pk T.Fk fun k z => (0, k, z)) (X : Setup U (T.sd V g.ek g.rd) Unit g.rd)
    (Λ : Lists g.K' g.K g.K (Fin 5 × g.ι) (Fin 128) ℕ (List g.K) X.toReads), ∃ z o, o.rc.id = .one ∧ Λ.has z (.inr (.inr o)) :=
  let ⟨sl, U, X, Θ, _, z, o, a, _, h⟩ := types_met; ⟨sl, U, X, Θ.lists (blank _ _), z, o, a, h _⟩

section
variable {S : CompiledLine.Sys} {Rc : Type} (l0 : S.Link) (cR : Rc → S.Sl → S.NV) (cF : ℕ → S.Sl → S.NV)
/-- Every digest of a chain of records is reached from its newest digest. -/
theorem chain_reach (t : List (Rc × S.Link × S.Link)) : ∀ nr, ∀ z ∈ Short.chain l0 cR cF nr t, Reach [nr] (Short.chain l0 cR cF nr t) z.2 := by
  have k : ∀ (t : List (Rc × S.Link × S.Link)) nr ro ne, Short.chain l0 cR cF nr t ⊆ ne → Reach ro ne nr → ∀ z ∈ Short.chain l0 cR cF nr t, Reach ro ne z.2 := by
    intro t
    induction t with
    | nil => intro _ _ _ _ h z m; obtain rfl := List.mem_singleton.1 m; exact h
    | cons y t ih =>
      intro nr ro ne s h z m
      rcases m with _ | ⟨_, _ | ⟨_, m⟩⟩
      exacts [h, .down (s (.head _)) h (.tail _ (.head _)),
        ih _ _ _ (fun _ m => s (.tail _ (.tail _ m))) (.down (s (.head _)) h (.head _)) z m]
  exact fun nr => k t nr _ _ (List.Subset.refl _) (.root (.head _))
end
/-- Short headers for the kit at j = 31 that drop the statement and the names of slots 5 and 6; a chain of one record leads to them from the name of slot 7. -/
noncomputable def short : Short (T.R0 r).sys where
  sh hd := (fun c => if c = 5 ∨ c = 6 then (default, (hd.1 c).2) else hd.1 c, hd.2.1, hd.2.2.1, 0)
  full _ := True
  roots hd := [(hd.1 7).1]
  need hd := Short.chain (S := (T.R0 r).sys) default (fun x _ => x) 0 (hd.1 7).1 [(hd.2.2.2, (hd.1 5).1, (hd.1 6).1)]
  reach hd _ := chain_reach _ _ _ _ _
  uniq := by
    rintro ⟨f, a, b, x⟩ ⟨f', a', b', x'⟩ - - e h
    obtain ⟨e, y⟩ := Prod.mk.inj e
    obtain ⟨rfl, y⟩ := Prod.mk.inj y
    obtain ⟨rfl, -⟩ := Prod.mk.inj y
    have e7 : f 7 = f' 7 := (if_neg (by decide)).symm.trans ((congrFun e 7).trans (if_neg (by decide)))
    have y := h _ (.head _) _ (.head _) (congrArg (·.1) e7)
    have y6 : (f 6).1 = (f' 6).1 := congrArg (·.1) (List.cons.inj y).1
    have y5 : (f 5).1 = (f' 5).1 := congrArg (·.1) (List.cons.inj (List.cons.inj y).2).1
    obtain rfl : x = x' := congrFun (Prod.mk.inj (List.cons.inj (h _ (.tail _ (.head _)) _ (.tail _ (.head _)) y5)).1).2 0
    refine congrArg (·, _) (funext fun c => ?_)
    have := congrFun e c
    split_ifs at this with n
    · exact Prod.ext (by rcases n with rfl | rfl <;> assumption) (Prod.mk.inj this).2
    · exact this
theorem short_reach (hd : T.car.Hd) : short.need hd ≠ [] ∧ Reach (short.roots (short.sh hd)) (short.need hd) (hd.1 5).1 :=
  ⟨nofun, short.reach hd trivial _ (.tail _ (.head _))⟩

/-- If every last challenge is accepted, the opened columns hold a list that determines the decoder. -/
theorem sure_of {F B K : Type} [Field F] [Field B] [Field K] [Algebra F B] [Algebra F K] [Algebra B K] [Fintype B] [Fintype K] {S : CompiledLine.Sys}
    {Z : Seven S.toCar F B K} {wit} {x : S.Rec} (h : Z.Leaf x.id wit) (e : S.ε x.id (S.last x.id) < 1) {τ f}
    (a : ∀ ρ, ∃ nv, S.V (x.pre τ f (S.last x.id)) nv ρ) : ∃ ps, Sure x τ ps := by
  obtain ⟨A, s, c⟩ := exists_subset_card_eq (s := univ.biUnion (S.pos x.id)) (n := S.v x.id) (not_lt.1 fun l => (Seven.cov h _ l).not_gt
    (e.trans_eq ((Law.E_congr _ fun ρ => ind_pos (subset_biUnion_of_mem _ (mem_univ ρ))).trans (Law.E_const _ 1)).symm))
  refine ⟨A.toList.map fun p => (p, f p), by simpa [Function.comp_def] using A.nodup_toList, by simpa using c, f,
    (List.countP_eq_zero.2 fun y m => ?_).trans_le (Nat.zero_le _)⟩
  obtain ⟨p, m', rfl⟩ := List.mem_map.1 m
  obtain ⟨ρ, -, o⟩ := mem_biUnion.1 (s (mem_toList.1 m'))
  obtain ⟨nv, v⟩ := a ρ
  exact fun n => of_decide_eq_true n ⟨rfl, nv, ρ, v, o⟩
open Polynomial in
/-- **The premises of Seven.sure**: a group of the kit at j = 31 whose zero body is accepted at every last challenge, and its columns. -/
theorem seven_sure : ∃ sl, let S := (framed (T.kit r (T.gam r 0 0) sl) T.std.w).sys
    ∃ (x : S.Rec) (b : S.Body) (ps : _), x.id = .grp ∧ Seven.Leaf (S := S) (T.tp r).toSeven x.id (T.tp r).wit ∧ Sure x (b.τ (S.last x.id)) ps := by
  obtain ⟨sl, h⟩ := seven_leaf
  refine ⟨sl, ?_⟩
  let G := NarrowNodeRig.Rig.grp (T.isG r (T.gam r 0 0) sl)
  have tp : ∀ (w : ℕ) (o : Fin 32), (32 * w + o) % 32 = o := fun _ _ => by omega
  let ρ0 : T.Cg' := (default : T.Cg)
  let s : (bytes T.car).Step := ⟨default, 0, default, (ρ0.1, ((Pi.single 0 (-T.τ), 0), ρ0.2.1.2), ρ0.2.2)⟩
  obtain ⟨⟨_, hd, st, nv⟩, b, d, ys, rfl, rfl, x3, x4, -, x6, -⟩ := G.zero rfl (fun _ => tp _) T.r0.hd 0 s
  let x : T.Cg → (bytes T.car).Rec := fun ρ => ⟨.grp, T.r0.hd, fun i => {st i with ρ := bif i == 6 then ρ else s.ρ}, nv⟩
  let c : (bytes T.car).Body := {b with col := fun _ => ((G.lay rfl).leaf 0).2, salt := fun _ => ((G.lay rfl).leaf 0).1}
  refine (sure_of (x := x s.ρ) (τ := c.τ 6) (f := c.col) h (show εL 6 < 1 by norm_num [εL]) fun ρ => ⟨nv, ?_⟩).elim fun ps p => ⟨x s.ρ, c, ps, rfl, h, p⟩
  obtain ⟨rd, ac⟩ := G.acc (x ρ) (Sum.elim d 0) ys c rfl ⟨x6.len, x6.y, x6.rt, x6.m, fun _ => rfl⟩
  refine ac.2 ((G.e.k5_iff G.τ1 rd).1 ?_)
  have g : ∀ i, NarrowNodeRig.Rig.gx (T.isG r _ sl) (i + 1) (opt _ (Sum.elim d 0)) = 0 := fun i => segL_nil _ (x4 _ _ (by simp))
  refine G.e.pass_zero (fun q => free_of fun e => T.τ_out (algebraMap _ _ (G.e.at (x ρ) q ^ 640)) ?_) ((comp_eq (g 0).symm).symm.trans (map_zero _))
    ((comp_eq (g 4).symm).symm.trans (map_zero _)) ((comp_eq (g 4).symm).symm.trans (map_zero _))
    (fun i => (comp_eq (g (i + 1)).symm).symm.trans (map_zero _)) ((comp_eq (g 5).symm).symm.trans (map_zero _)) (fun _ _ => rfl)
    (fun _ => zero_add _) fun _ _ => mul_zero _
  change eval _ (ClaimLayer.Mod (Pi.single (0 : Fin 640) (-T.τ))) = 0 at e
  rw [ClaimLayer.Mod, ClaimLayer.pol, Fintype.sum_eq_single (0 : Fin 640) fun _ n => by rw [Pi.single_eq_of_ne n, C_0, zero_mul]] at e
  rw [← IsScalarTower.algebraMap_apply, map_pow]
  simpa [add_neg_eq_zero] using e

/-- **The premises of seal_tops**, at the four-slot format with cl steps a climb: an exact table of 1,901 + 8 cl calls, and a merge proof in format
that passes Check, with roots of depth 0. -/
theorem tops_met {cl : ℕ} (l : cl ≤ 8) : ∃ (sl : _) (U : Press (C := T.car) T.σ T.Q (T.kit r (T.gam r 0 0) sl) T.std.w T.Pk T.Fk fun k z => (0, k, z))
    (X : Setup U (T.sd V g.ek g.rd) Unit g.rd) (a : Base g.ι T.P.p T.sy X.toReads)
    (c : Kin (bytesB T.sy T.P.p T.std _ a.hR) (T.NN T.p1) [.four] fun _ _ => True) (t : Tab g.B g.K _ _ _ (Fin (1901 + 8 * cl)) Sc) (ub : _)
    (m : t.Has ub c.all),
    (∀ j, ((T.NN T.p1).gate j).totalDegree ≤ 4) ∧ LinearIndependent g.B T.κ ∧
    (∃ N : NodeFmt T.sy T.std _ .four, c.lay ⟨0, one_pos⟩ = N.upto a.hR cl) ∧ m.Exact ∧ ∃ x b u ys, x.id = .four ∧ (c.lay ⟨0, one_pos⟩).Range x ∧
      (c.lay ⟨0, one_pos⟩).Shows x u ys b ∧ (framed (T.kit r (T.gam r 0 0) sl) T.std.w).sys.Check x b := by
  obtain ⟨sl, m⟩ := T.met1 r V g.ek g.rd g.dj g.lo holds (by decide) 0 0
  obtain ⟨U, X, -, -, e, -⟩ := m (fun _ => ⟨⟨⟨0, 0, 0, 0, (0, []), [], [], []⟩, 0, 0, ⟨zero 62, zero_len _⟩, 0, 0, []⟩, z64, []⟩) fun _ => rfl
  obtain ⟨s, t, h, u, ex⟩ := (T.is4 r (T.gam r 0 0) sl).top T.r0 l
  obtain ⟨p, -, -, q, -⟩ := T.nested r 0 0 sl T.r0.hd fun _ _ _ => default
  obtain ⟨-, -, -, c4, -⟩ := T.slots r 0 0
  obtain ⟨w, z, y⟩ := c4 (fun _ => .pair) (fun _ => p) fun _ => q
  obtain ⟨x, b, i, -, -, -, -, n, k, v, o⟩ := (T.is4 r (T.gam r 0 0) sl).proves_flat T.sp.1 (fun _ _ => id) id (fun _ => rfl) (by decide) T.r0.hd _ w z y
    fun _ _ _ => default
  refine ⟨sl, U, X, NarrowNodeRig.Rig.base (C := T.car) (T := T.toRig) (D := T.std) rfl ⟨rfl, fun _ => rfl⟩ g.lo e, s, t, _, h,
    (T.NNok _).deg, T.κ.linearIndependent, ⟨(T.is4 r _ sl).nf, u⟩, ex, x, b, ?_⟩
  rw [u]
  exact ⟨v, _, i, (NodeFmt.flat _ _ n o cl).1, (NodeFmt.flat _ _ n o cl).2, k⟩
#print axioms one_ok
#print axioms one_okW
#print axioms seven_sure
#print axioms mix_own
#print axioms mix_low
#print axioms stages
#print axioms types_met
#print axioms lists_met
#print axioms short_reach
#print axioms tops_met
end LoggedLedger.NodeInstances
