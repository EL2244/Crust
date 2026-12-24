import Join.GroupPairTables
import Join.GroupPairScalars
/-! Slots over a group and over a pair, with their scalars. -/
open Finset Polynomial Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace LoggedLedger
open TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car LoggedLedger.Frame ApprovalProof
section
variable {B K J I A1 A2 T2 E σ Q : Type} [Field B] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K]
  [IsScalarTower F2 B K] [Fintype B] [Fintype K] [Fintype J] [Fintype I] [Fintype A1] [Fintype A2] [Fintype T2]
  [Fintype E] {S : CompiledLine.Sys} {p : St B K (Fin 68) (Fin 4) → St B K (Fin 68) (Fin 4)} {Y : Bytes S (blocks p)}
  {N : NodeRounds.Sys F2 B K J I A1 A2 T2 E σ Q} {ts : List S.Ty} {Φ : List S.Rec → (Fin ts.length → S.Port) → Prop}
  {Ca Sc H Rr Ep JK Hn : Type} [Fintype Ca] [Fintype Sc] [Fintype H] [Fintype Rr] [Fintype Ep] [Fintype JK] {hw : H → Fin 68 → K}
  {h : TapeTheorems.NodeRounds.Holds N p hw Rr Ep} {c : Fin N.cb} (L : Grid Ca (Fin 2) ((Ca × Fam) ⊕ Sc) h c JK) {κ : Fin 8 → K} (hκ : LinearIndependent B κ)
/-- Kin.tabled with hints. -/
theorem Kin.hinted (k : Kin Y N ts Φ) (n : ∀ j, (k.lay j).Neat) (t : Tests B K (Fin N.k) (Fin N.m) (List S.Rec) (k.all.X ⊕ Hn) Sc)
    (ht : ∀ l d, (∃ f, t.Hold (gates N) (L.ub ∘ .inr) l (Sum.elim d f)) ↔ (k.wires n).A l d) (δ δ') (b0 : S.Body)
    (ι : (k.wires n).Ca ↪ Ca) (hl : Hn ↪ Ca × Fin 68) (out : ∀ x y, ι y ≠ (hl x).1) :
    ∃ sl, ∃ s : Tabled Y ts Φ L hκ ((((k.wires n).tabH t ι hl).keep δ δ').Γ L hκ) sl, s.toKin = k ∧ s.has.Exact :=
  let m := ((k.wires n).hasH t ι hl fun l d _ x => (ht l _).mp ⟨d ∘ .inr, (Sum.elim_comp_inl_inr d).symm ▸ x⟩).keep δ δ'
  ⟨fun l j Ω => if x : j < ts.length then m.slice L l Ω ⟨j, x⟩ else b0, ⟨k, _, m, fun _ => rfl, fun _ j _ => dif_pos j.2⟩, rfl,
    Tab.Has.keep_exact _ _ _ (HL.Wires.exactH _ t ι hl out fun l d _ => (ht l d).mpr)⟩
noncomputable def opt (V : Type) : (V → B) →ₗ[B] Option V → B := LinearMap.pi fun o => o.elim 0 fun v => LinearMap.proj v
end
namespace NarrowNodeRig.Rig
variable {B K' ι : Type} {C : Car} [Field B] [Field K'] [Algebra F2 B] [Algebra F2 C.K] [Algebra B C.K] [Algebra B K']
  [Algebra K' C.K] [IsScalarTower B K' C.K] [IsScalarTower F2 B C.K] [Fintype B] [Fintype K'] [Fintype ι]
  (T : Rig B K' C.K ι) (D : Std C) {R : Kit (bytes C)} (hR : R.h = hB T.sy T.P.p)
/-- A group: the seven-round protocol in the format, one vector on the node's gates that leaves the entries 1,622 and 1,623 alone. -/
structure Grp (id : C.Ty) extends LeafFmt T.sy D R id where
  Z : Seven (bytes C) F2 B C.K
  e : Z.Enc (gates T.N0) (Option (toLeafFmt.X ⊕ Q × (Fin 16 ⊕ Dat nS zc))) Q Unit
  τ1 : Z.τ 1 = 1
  kb : Fin 7 → C.K
  ker : ∀ x, Z.τ x = 0 ↔ ∃ h : Fin 7 → B, x = ∑ i, h i • kb i
  qn : Q ↪ Fin 40
  pc : nI = 56
  acc : ∀ r u ys b, r.id = id → (toLeafFmt.lay hR).Shows r u ys b → e.Reads r (opt _ u) b ∧
    ((framed R D.w).sys.Accepts r b b.col ↔ Z.acc r.hd b.col (b.τ 6) (r.past 6) (r.st 6).ρ)
  own : ∀ hd l r j, (e.gt hd).g l r () j ≠ 0 → ∀ v v', (∀ n, ¬ (n = 1622 ∨ n = 1623) → v n = v' n) → gates T.N0 j v = gates T.N0 j v'
variable {E Gc Gs Cs Sp A : Type} [Field E] [Algebra E B] [Algebra E C.K] [CharP B 2] [Fintype E] [Fintype Gc] [Nonempty Gc]
  [Fintype Gs] [Fintype Cs] [Fintype Sp] [AddCommGroup A] [Fintype A] {p : Plan E B C.K Gc Gs Cs Sp A rowP}
  (W : p.Reading 4096 7 C.Hd (bytes C).Port (bytes C).Msg Str C.Chal)
/-- An approval: its four tests in the format. -/
structure App (id : C.Ty) extends LeafFmt T.sy D R id where
  e : AEnc (C := bytes C) (toLeafFmt.X ⊕ Q × (Fin 16 ⊕ Dat nS zc)) W
  pc : nI = 56
  prod : ∀ v, gates T.N0 (233 : Fin 243) v = v (1622 : Fin 1640) * v (1623 : Fin 1640)
  acc : ∀ r u ys b, r.id = id → (toLeafFmt.lay hR).Shows r u ys b → e.Reads r u b ∧
    ((framed R D.w).sys.Accepts r b b.col ↔ W.Acc r.hd b.y (r.st 0).ρ (r.st 1).ρ (r.st 2).ρ b.col (b.m 1) (b.m 2))
variable {T D hR W} {id id' : C.Ty} (G : T.Grp D hR id) (P : T.App D hR W id') (r0 : (bytes C).Rec)
noncomputable def App.ver : (P.lay hR).Ver (gates T.N0) :=
  ⟨_, P.e.hlin _ _ _ _ (by decide : (1623 : Fin 1640) ≠ 1622) P.prod, fun r u ys b e _ s => (P.e.acc (P.acc r u ys b e s).1).trans (P.acc r u ys b e s).2.symm⟩
namespace Grp
noncomputable def ver : (G.lay hR).Ver (gates T.N0) :=
  ⟨_, ((HLin.pure _ G.e.Free).and (G.e.four.and (HLin.linB _ (fun r q => G.Z.τ ∘ₗ G.e.k5 r q) 0))).lmap (opt _),
    fun r u ys b e _ s => (G.e.k5_iff G.τ1 (G.acc r u ys b e s).1).trans (G.acc r u ys b e s).2.symm⟩
variable {X : Type} (f : _ → X)
/-- Checks one to four, and the check at the opened points with seven hints a column. -/
noncomputable def hint := ((G.e.four.lmap (opt _)).comap (fun l : List _ => l.getD 0 r0) fun _ x => Sum.inl (f x)).and
  (HLin.lin (gates T.N0) fun (l : List _) q => (G.e.k5 (l.getD 0 r0) q ∘ₗ opt _ ∘ₗ LinearMap.funLeft B B (fun x => Sum.inl (f x)) -
    ∑ i, (LinearMap.proj (Sum.inr (q, i) : X ⊕ G.Q × Fin 7) : _ →ₗ[B] B).smulRight (G.kb i), 0))
theorem hints (r) (d : X → B) : (∃ h, ∀ q, Af.ev (G.e.k5 r q ∘ₗ opt _ ∘ₗ LinearMap.funLeft B B (fun x => Sum.inl (f x)) -
    ∑ i, (LinearMap.proj (Sum.inr (q, i) : X ⊕ G.Q × Fin 7) : _ →ₗ[B] B).smulRight (G.kb i), 0) (Sum.elim d h) = 0) ↔
    ∀ q, G.Z.τ (G.e.k5 r q (opt _ (d ∘ f))) = 0 := by
  simp only [Af.ev, add_zero, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smulRight_apply, sub_eq_zero, G.ker, skolem]
  exact ⟨fun ⟨h, x⟩ => ⟨fun q i => h (q, i), x⟩, fun ⟨h, x⟩ => ⟨fun z => h z.1 z.2, x⟩⟩
theorem owns {l e j} (n : (G.hint r0 f).g l e (.inl ()) j ≠ 0) (v v') (x : ∀ n, ¬ (n = 1622 ∨ n = 1623) → v n = v' n) :
    gates T.N0 j v = gates T.N0 j v' := by
  rcases e with e | e
  · revert n; refine (Fin.forall_fin_succ (P := fun e => (G.hint r0 f).g l (.inl e) (.inl ()) j ≠ 0 → _)).mpr ?_ e
    simp only [Fin.forall_fin_succ]
    exact ⟨(absurd rfl ·), (absurd rfl ·), (absurd rfl ·), (G.own _ _ _ _ · v v' x), (absurd rfl ·), nofun⟩
  · exact absurd rfl n
def sc : Unit ⊕ (Fin 5 ⊕ G.Q) ⊕ (Fin 3 ⊕ (Fin 37 × Fin 4) ⊕ Fin 37) ⊕ Fin 7 ↪ Sc :=
  ((Function.Embedding.refl _).sumMap (((Function.Embedding.refl _).sumMap G.qn).sumMap (.refl _))).trans scP
theorem ub_sc (e φ) : ub2 (K := C.K) (G.sc e) φ = if e = ![.inr (.inl (.inl 4)), .inr (.inr (.inl (.inl 0)))] φ then 1 else 0 :=
  if_congr (by rw [← G.sc.injective.eq_iff]; fin_cases φ <;> rfl) rfl rfl
noncomputable def one : Kin (bytesB T.sy T.P.p D R hR) (T.NN T.p1) [id] fun _ _ => True where
  lay | ⟨0, _⟩ => G.lay hR
  ver | ⟨0, _⟩ => G.ver
  r0 := r0
  Cφ := Empty
  aφ _ := Empty.elim
  hφ := by simp
noncomputable def neat1 : ∀ j, ((G.one r0).lay j).Neat | ⟨0, _⟩ => G.neat hR
noncomputable def tests1 : Tests B C.K (Fin 1640) (Fin 243) (List (bytes C).Rec) ((G.one r0).all.X ⊕ G.Q × Fin 7) Sc :=
  ((HLin.pure _ fun l => (G.lay hR).Range (l.getD 0 r0) ∧ G.e.Free (l.getD 0 r0)).and (G.hint r0 fun x => ⟨0, .inl x⟩)).tests
    (((Function.Embedding.refl _).sumMap .inl).trans G.sc) 0 fun n => if n = 1622 ∨ n = 1623 then none else some (.inr (.inl ()))
/-- The list 'group'. -/
theorem tabled (c δ δ') (b0 : (bytes C).Body) (ι : _ ↪ _) (hl : _ ↪ Cell 31 × Fin 68) (out : ∀ x y, ι y ≠ (hl x).1) : ∃ sl, ∃ s : Tabled (bytesB T.sy T.P.p D R hR) [id] (fun _ _ => True)
    (T.grid T.p1 c) T.κ.linearIndependent (((((G.one r0).wires (G.neat1 r0)).tabH (G.tests1 r0) ι hl).keep δ δ').Γ (T.grid T.p1 c)
      T.κ.linearIndependent) sl, s.toKin = G.one r0 ∧ s.has.Exact := by
  refine (G.one r0).hinted _ _ _ _ (fun l d => (exists_congr fun h => HLin.tests_iff _ _ _ _ (ub := ub2) ?_ ?_ ?_ l _).trans ?_) δ δ' b0 ι hl out
  · rintro e (φ | φ | φ)
    exacts [φ.elim, (G.ub_sc _ 0).trans (by
      rcases e with _ | e | _; exacts [if_neg nofun, by fin_cases e <;> first | exact if_pos rfl | exact if_neg nofun, if_neg nofun]), φ.elim]
  · exact fun e _ n => ⟨.inr (.inl (4 : Fin 5)), by_contra fun x => n (if_neg (Ne.symm x))⟩
  · rintro _ (e | e) (w | w | w) _ n _ _ x
    exacts [w.elim, absurd rfl n, w.elim, w.elim, G.owns r0 _ n _ _ fun n y => x n (if_neg y), w.elim]
  · exact ⟨fun ⟨h, a, b, c⟩ => ⟨fun | ⟨0, _⟩ => ⟨a.1, a.2, b, (G.hints _ _ d).mp ⟨h, c⟩⟩, nofun⟩, fun a =>
      let ⟨a, b, c, x⟩ := a.1 0; ((G.hints _ _ d).mpr x).imp fun _ y => ⟨⟨a, b⟩, c, y⟩⟩
noncomputable def lay2 : ∀ j : Fin 2, Lay (bytesB T.sy T.P.p D R hR) [id, id'][j] | ⟨0, _⟩ => G.lay hR | ⟨1, _⟩ => P.lay hR
noncomputable def phi (k : Fin 7) (u : Fin 8) : ((Σ j, (G.lay2 P j).Xs) → B) →ₗ[B] B := LinearMap.proj (8 * k.1 + u.1) ∘ₗ
  (segL (fun m => ⟨0, .inl (.inl (G.ex 0 3 m))⟩) - segL fun m => ⟨1, .inl (.inl (P.ex 0 3 m))⟩)
noncomputable def two : Kin (bytesB T.sy T.P.p D R hR) (T.NN T.p1) [id, id'] fun _ y => (y (0 : Fin 2)).2.1 = (y (1 : Fin 2)).2.1 where
  lay := G.lay2 P
  ver | ⟨0, _⟩ => G.ver | ⟨1, _⟩ => P.ver
  r0 := r0
  Cφ := Fin 7
  aφ := (HLin.packB (gates T.N0) T.κ.linearIndependent fun _ => G.phi P).a
  hφ l d := by
    refine Iff.trans (b := ∀ k u, G.phi P k u d = 0) (Iff.trans (forall_congr' fun e => ?_)
      ((HLin.packB (gates T.N0) T.κ.linearIndependent fun _ => G.phi P).iff l d)) ?_
    · exact Eq.congr_left ((add_zero _).trans (add_zero _)).symm
    simp only [phi, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.proj_apply, Pi.sub_apply, sub_eq_zero, ← rd_seg T.sy]
    refine ⟨fun h => (byts_rd T.sy (n := 56) ((G.by_len _ 0 3).trans (congrArg _ G.pc))).symm.trans (Eq.trans (congrArg _ (congrArg _
      (funext fun m => ?_))) (byts_rd T.sy (n := 56) ((P.by_len _ 0 3).trans (congrArg _ P.pc)))), fun h k u => congrArg (rdS T.sy · _) h⟩
    have := h ⟨m / 8, by omega⟩ ⟨m % 8, by omega⟩
    simp only [Nat.div_add_mod] at this
    exact this
noncomputable def neat2 : ∀ j, ((G.two P r0).lay j).Neat | ⟨0, _⟩ => G.neat hR | ⟨1, _⟩ => P.neat hR
noncomputable def tests2 : Tests B C.K (Fin 1640) (Fin 243) (List (bytes C).Rec) ((G.two P r0).all.X ⊕ G.Q × Fin 7) Sc :=
  ((HLin.pure _ fun l => ((G.lay hR).Range (l.getD 0 r0) ∧ G.e.Free (l.getD 0 r0)) ∧ (P.lay hR).Range (l.getD 1 r0)).and
    ((G.hint r0 fun x => ⟨(0 : Fin 2), .inl x⟩).and ((P.ver.t.comap (·.getD 1 r0) fun _ x => .inl ⟨(1 : Fin 2), .inl x⟩).and
      ((HLin.lin _ (G.two P r0).aφ).comap _root_.id fun _ => .inl)))).tests G.sc (Sum.elim 0 (Sum.elim 0 1))
    fun n => some (.inr (if n = 1622 ∨ n = 1623 then .inr (.inl (.inl ())) else .inl (.inl ())))
/-- The list 'pair'. -/
theorem paired (c δ δ') (b0 : (bytes C).Body) (ι : _ ↪ _) (hl : _ ↪ Cell 31 × Fin 68) (out : ∀ x y, ι y ≠ (hl x).1) : ∃ sl, ∃ s : Tabled (bytesB T.sy T.P.p D R hR) [id, id'] _
    (T.grid T.p1 c) T.κ.linearIndependent (((((G.two P r0).wires (G.neat2 P r0)).tabH (G.tests2 P r0) ι hl).keep δ δ').Γ (T.grid T.p1 c)
      T.κ.linearIndependent) sl, s.toKin = G.two P r0 ∧ s.has.Exact := by
  refine (G.two P r0).hinted _ _ _ _ (fun l d => (exists_congr fun h => HLin.tests_iff _ _ _ _ (ub := ub2) ?_ ?_ ?_ l _).trans ?_)
    δ δ' b0 ι hl out
  · rintro e (φ | (φ | φ) | (φ | φ | φ) | φ) <;> first | exact Empty.elim φ | refine (G.ub_sc _ _).trans ?_
    all_goals rcases e with _ | (e | _) | (e | _) | _ <;> first | exact if_neg nofun | (fin_cases e <;> first | exact if_pos rfl | exact if_neg nofun)
  · rintro e (φ | φ | φ) n
    exacts [φ.elim, ⟨.inr (.inl (.inl (4 : Fin 5))), by_contra fun x => n (if_neg (Ne.symm x))⟩,
      ⟨.inr (.inr (.inl (.inl (0 : Fin 3)))), by_contra fun x => n (if_neg (Ne.symm x))⟩]
  · rintro _ e (w | (w | w) | (w | w | w) | w) j n v v' x <;> first | exact Empty.elim w | skip
    · rcases e with _ | e | _
      exacts [absurd rfl n, G.owns r0 _ n _ _ fun n y => x n (congrArg (some ∘ Sum.inr) (if_neg y)), absurd rfl n]
    · obtain rfl : j = (233 : Fin 243) := by
        rcases e with _ | _ | (e | _) | _ <;> first | exact absurd rfl n | skip
        fin_cases e
        exacts [absurd rfl n, by_contra fun y => n (if_neg y), absurd rfl n]
      exact (P.prod _).trans ((congrArg₂ _ (x _ (congrArg (some ∘ Sum.inr) (if_pos (.inl rfl)))) (x _ (congrArg (some ∘ Sum.inr) (if_pos (.inr rfl))))).trans (P.prod _).symm)
  · exact ⟨fun ⟨h, a, ⟨b, c⟩, x, y⟩ => ⟨fun | ⟨0, _⟩ => ⟨a.1.1, a.1.2, b, (G.hints _ _ d).mp ⟨h, c⟩⟩ | ⟨1, _⟩ => ⟨a.2, x⟩, y⟩, fun ⟨z, y⟩ =>
      let ⟨a, b, c, x⟩ := z (0 : Fin 2); ((G.hints _ _ d).mpr x).imp fun _ w => ⟨⟨⟨a, b⟩, (z (1 : Fin 2)).1⟩, ⟨c, w⟩, (z (1 : Fin 2)).2, y⟩⟩
end Grp
end NarrowNodeRig.Rig
end LoggedLedger
