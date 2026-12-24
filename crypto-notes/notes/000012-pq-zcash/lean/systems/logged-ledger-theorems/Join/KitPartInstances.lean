import Join.SealFullKit
import Join.NamedSlices
import Join.CellTypesExist
import Join.PairContents
/-! A toy kit of four types and its parts, over fields of 2^8, 2^16, 2^32, 2^64 and 2^128 elements, on Keccak, at the row of 111.1 bits.
The group proves one bit, and the approval's circuit is some circuit of 2,112 gates. -/
open Classical
set_option maxRecDepth 4000
namespace LoggedLedger.KitParts
open TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car WitnessLedger.Real Frame ApprovalProof NarrowNodeRig
/-- Fields and a kit over them, on Keccak, whose approval circuit has disjoint blocks. -/
structure Ground where
  (B K' K1 K E : Type)
  [i1 : Field B] [i2 : Field K'] [i3 : Field K] [i4 : Algebra F2 B] [i5 : Algebra F2 K] [i6 : Algebra B K] [i7 : Algebra B K']
  [i8 : Algebra K' K] [i9 : IsScalarTower B K' K] [i10 : IsScalarTower F2 B K] [i11 : Fintype B] [i12 : Fintype K'] [i13 : Fintype K]
  [i14 : Field K1] [i15 : Algebra B K1] [i16 : Algebra K1 K] [i17 : IsScalarTower B K1 K] [i18 : Fintype K1] [i19 : Field E]
  [i20 : Algebra E B] [i21 : Algebra E K] [i22 : IsScalarTower E B K] [i23 : CharP B 2] [i24 : Fintype E]
  T : Full B K' K1 K FlatLedger.Gate.KI E (Fin 2112) Empty (Fin 1088) Empty (Fin 3 → ZMod 2)
  kec : ∃ ρ sg, T.P = keccak ρ sg
  dj : Disjoint T.Pk.A T.Fk.A
attribute [instance] Ground.i1 Ground.i2 Ground.i3 Ground.i4 Ground.i5 Ground.i6 Ground.i7 Ground.i8 Ground.i9 Ground.i10 Ground.i11 Ground.i12
  Ground.i13 Ground.i14 Ground.i15 Ground.i16 Ground.i17 Ground.i18 Ground.i19 Ground.i20 Ground.i21 Ground.i22 Ground.i23 Ground.i24
theorem ground_exists : Nonempty Ground := by
  obtain ⟨B, K', K1, K, E, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, T, ρ, sg, -, k, -, dj, -⟩ := full_low 1
  exact ⟨{B := B, K' := K', K1 := K1, K := K, E := E, T := T, kec := ⟨ρ, sg, k⟩, dj := dj}⟩
noncomputable def ground : Ground := ground_exists.some
noncomputable abbrev T := ground.T
noncomputable abbrev r := s35_60_1a
instance : CharP ground.K 2 := charP_of_injective_algebraMap (algebraMap ground.B ground.K).injective 2

/-- The group and the approval, in the byte format. -/
noncomputable def grp : T.Grp (C := T.car) T.std (R := T.R0 r) rfl .grp := T.G r
noncomputable def app : T.App (C := T.car) T.std (R := T.R0 r) rfl T.W .app := T.Ap r
/-- The layout of the group is neat, and a group with its approval is wired as one circuit. -/
noncomputable def neat : (grp.lay rfl).Neat := grp.neat rfl
noncomputable def wires : (grp.two app T.r0).all.Wires := (grp.two app T.r0).wires (grp.neat2 app T.r0)
/-- The grid of each slot of the four-slot node, and the places of that node's messages. -/
noncomputable def grid (c : Fin 4) : Grid (Cell 31) (Fin 2) ((Cell 31 × Fam) ⊕ Sc) (T.holds T.p1) c (Fin 128) := T.grid T.p1 c
noncomputable def enc : (T.n4 fun _ _ => 0).Enc (Option (T.is4 r (fun _ _ => 0) fun _ _ _ _ _ _ => T.b0).V) := (T.is4 r _ _).enc
/-- The approval proof as a protocol of three coins and as a kind. -/
noncomputable def ap : Ap (bytes T.car) ground.B ground.K :=
  T.p.ap T.Pk T.Fk T.Q.Yf T.W.col T.Q.w1 T.Q.w2 T.Q.w3 T.W.mR T.W.my T.W.mT T.W.mW fun k z => (0, k, z)
noncomputable def three : Three T.car.Hd (bytes T.car).Port (bytes T.car).Msg Str T.Cg ground.B ground.K := ap.toThree
theorem three_sound : three.Sound epsP := T.p.sound 4096 _ _ _ _ _ _ _ _ _ (by decide) T.p.errs_P
/-- One kit has this approval as a kind and its four-slot node as an eight-round type. -/
theorem kinds_ok : ∃ sl, let R := framed (T.kit r (T.gam r 0 0) sl) T.std.w
    R.ApprOK .app ap ∧ ∃ N : Eight (bytes T.car) F2 ground.B ground.K' _ _, EightOK R .four (T.Y0 r) N := by
  obtain ⟨sl, b, -⟩ := T.works r s35_60_1a_ok (by decide) 0 0 (T.Y0 r)
  obtain ⟨a, -, w, -⟩ := T.exQ.choose_spec
  obtain ⟨w1, w⟩ := Prod.mk.inj w
  have s := halves (halves (halves T.onto).2).2
  have u : Unif (T.law .app 0) T.exQ.choose.w1 ∧ Unif (T.law .app 1) T.exQ.choose.w2 ∧ Unif (T.law .app 2) T.exQ.choose.w3 :=
    ⟨w1.symm ▸ unif_of s.1, (Prod.mk.inj w).1.symm ▸ unif_of (halves s.2).1, (Prod.mk.inj w).2.symm ▸ unif_of (halves s.2).2⟩
  refine ⟨sl, b.appr s35_60_1a_ok (A := ⟨_, _, _, _, _, _, _, _, _, 7, T.p, T.Z, T.Pk, T.Fk, T.Q.Yf, T.W.col, T.Q.w1, T.Q.w2, T.Q.w3, T.W.mR, T.W.my, T.W.mT, T.W.mW,
    fun k z => (0, k, z), mu T.hm, T.σ.pc (C := T.car)⟩)
    ⟨rfl, ⟨by decide, T.ord⟩, u, ⟨rfl, rfl, le_rfl⟩, a, fun _ _ _ _ => id⟩, ?_⟩
  rcases b.types .four with ⟨-, _, _, q⟩ | ⟨q, -⟩ | ⟨N, q⟩ | ⟨_, q⟩
  exacts [(nomatch q.kind), (nomatch q), ⟨N, b.four q⟩, absurd q.par.2.2.2 (by decide : ¬ Ty.four.slots.card ≤ 1)]
/-- The same for the named node, whose equations over four pairs have a solution. -/
theorem four_solved : ∃ sl, let Γ := T.gam r 0 0
    EightOK (framed (T.kit r Γ sl) T.std.w) .four (T.Y0 r) (T.n4 Γ) ∧ ∃ (hd : T.car.Hd) (l : List (bytes T.car).Rec) (W : _),
      l.map (·.id) = [Ty.grp, .app] ∧ (∀ c, (hd.1 c).2.2 = .pair) ∧ ∀ c : Fin 4, ((T.n4 Γ).N hd).Eqs W c ((T.n4 Γ).Γ hd (c.castAdd 4) l) 0 := by
  obtain ⟨sl, a4, -, c4, -⟩ := T.slots r 0 0
  obtain ⟨l, g⟩ := T.pair r
  obtain ⟨W, -, e⟩ := c4 (fun _ => .pair) (fun _ => l) fun _ => g
  refine ⟨sl, ?_, (fun _ => (default, 8, .pair), T.r0.hd.2), l, W, g.1, fun _ => rfl, e⟩
  have z : (T.n4 (T.gam r 0 0)).Sizes 2 696 32 4 :=
    ⟨T.packok, ⟨rfl, rfl, rfl, rfl⟩, ⟨le_rfl, (by decide : 243 + 1 ≤ 245), le_rfl, le_rfl, by simp, by simp, by simp, T.th⟩, le_rfl⟩
  obtain ⟨a, dv, b, c, d⟩ := z.errs T.p.hB T.p.hL (f := 2 ^ 31) T.cs.1 (by norm_num) (by norm_num) big4
  obtain ⟨-, u1, u2, u3, -⟩ := z.le
  refine ⟨rfl, fun _ _ => id, fun _ _ => id, ⟨⟨z.pack, z.eq.2.2.1.ge.trans' (by norm_num)⟩, T.z.injective, T.pk0,
    (T.coins _).1, ?_, fun i => ?_⟩, rfl, fun _ _ => rfl, fun _ => Fin.is_lt _, fun hd c _ => .inl (a4 hd c)⟩
  · exact ⟨a, dv le_rfl, b, c, dv (b := 488) (by omega), dv (b := 12) (Nat.mul_le_mul (show _ ≤ 4 by omega) (show _ ≤ 3 by omega)),
      d.trans (by norm_num [four]), z.e8.trans (by rw [z.eq.2.2.2]; norm_num [four])⟩
  · show 0 ≤ four.ε i
    simp only [four]; split <;> positivity
/-- The four-slot node over itself, on lists of symbols. -/
theorem closes : ∃ Γ sl, EightOK (T.toTow.kit T.toTow.p1 Γ sl) () (T.toTow.bytes T.toTow.p1) (T.toTow.node T.toTow.p1 Γ) := T.toTow.closes
section
noncomputable local instance : DecidableEq FlatLedger.Gate.KI := fun a b => propDecidable (a = b)
/-- All premises of `drawn_named`, up to 2^111 queries: an idle program, statements of fee 0, a seal with no type. -/
theorem drawn (sl) : let R := T.kit r (T.gam r 0 0) sl
    r ∈ srows ∧ (((2 ^ 111 : ℕ) : ℝ) ^ 10 ≤ 2 ^ r.bits ∧ r.level = 1 / 2) ∧ T.Drawn (C := T.car) ground.K1 T.std (R0 := T.R0 r) rfl T.r0 T.p (framed (Rig.sized (C := T.car) R R.kind R.emb R.slice) T.std.w)
      R.kind R.emb r T.wt (· = .app) ∧ (∀ id, T.std.node id = false ↔ (R.kind id).isLeft) ∧ ∀ slice (n : ℕ), ∃ (V : Side ground.K) (G : _)
      (X : Told (framed_is (Rig.sized (C := T.car) R R.kind R.emb slice) T.std.w) V.par G)
      (Θ : Closer ground.K' ground.K ground.K FlatLedger.Gate.KI (Fin 128) X.toReads G ground.K),
      let Γ := (X.bare.reading Θ.seals Θ.call).game; (∀ b l, X.typed .grp b l) ∧ X.Fd ≤ 8 * n ∧
      (Γ.ledgerGame.use.Hyp X.Q n 1 (r.W r.cm) fun k : Bool => bif k then r.W 64 else r.W r.dg) ∧ Γ.M.law.P Γ.ledgerGame.ShortCol ≤ 0 := by
  obtain ⟨-, ⟨ek⟩, ⟨rd⟩⟩ := ser_exists T.p 12
  exact ⟨.head _, ⟨by rw [Nat.cast_pow, ← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by decide), pow_one (2 : ℝ) ▸ rfl⟩, T.named_met r (.head _) (by decide)
    ⟨⟨zero 31, zero_len _⟩, 2, 0, fun _ => z64, 0, fun _ => rd.symm 0, 0, 0, fun _ => [], by simp, fun _ _ => none, fun _ _ _ _ _ => true⟩ ek rd 0 0 sl⟩
end

/-- The approval's circuits, for a matrix μ and a commitment c, and their layouts. -/
noncomputable abbrev circ := Circ.link T.Pk T.Fk (Hd := Fin 7 → Fin 3 → ground.K) (Port := Fin 7 → ground.K) id id
theorem lays : T.p.Lays (T.p.pick circ) circ := fun μ c => (T.p.ex (circ μ c)).choose_spec
theorem holds (μ k z) : ∃ v, (circ μ (T.Pk.fn k + full μ (T.Fk.fn z))).Holds v ∧ v ∘ T.Pk.key = k ∧ v ∘ T.Fk.key = z :=
  (Circ.link_iff T.ord.choose_spec T.Pk T.Fk id id μ _).2 ground.dj k z rfl
/-- The honest filling for keys k, z. -/
noncomputable def fill (μ k z) : (T.p.lay (T.p.pick circ) μ (T.Pk.fn k + full μ (T.Fk.fn z))).inner.Fill
    (Cl (Fin 2) (Fr ground.B) × Fin (8 * rowP.s) → ground.B) :=
  Lay.fill (T.p.ok _ _ _) (T.p.laid lays (holds μ k z).choose_spec.1 0)
/-- It has honest tapes: `Plan.hides` applies. -/
theorem fill_tapes (μ k z) : (Tapes (H := Fin rowP.η) (U := Fin 8) _ T.p.x (nov ground.B (2 ^ T.p.ka)) rowP.d (fill μ k z)).Nonempty :=
  (T.p.hides 4096 lays (holds μ k z).choose_spec.1 (by decide) (Law.uniform _) 0 0 (T.Q.rs default) 0 Classical.ofNonempty 0).choose 0

/-- The calls of a group with its approval, and their program. -/
noncomputable def net := (grp.two app T.r0).all.net fun _ b => b
noncomputable def laid (bat : Bool) : net.Laid T.P.p (Kec.flip.trans T.P.sg) T.P.kp :=
  Net.prog (q := (T.NN T.p1).gate) T.N0ok.deg T.P.kp_eq ((grp.two app T.r0).all.netTest fun _ b => b) bat
/-- The program has calls, and a pair of zero words meets its rows. -/
theorem laid_met (bat) : Nonempty net.Ca ∧ ∃ l v, l.map (·.id) = [Ty.grp, .app] ∧ (laid bat).Meets l v := by
  refine ⟨⟨⟨⟨(0 : Fin 2), .inr (.inl ⟨0, 0⟩)⟩, 0⟩⟩, ?_⟩
  obtain ⟨l, e, b, φ, g⟩ := T.pair r
  let c := grp.two app T.r0
  have dm := ids c.r0 e
  have s := fun j : Fin 2 => g j (l.getD j c.r0) (by
    have : j.1 < l.length := j.2.trans_eq ((congrArg List.length e).symm.trans (List.length_map _))
    rw [List.getD_eq_getElem _ _ this, List.getElem?_eq_getElem this])
  have : ∀ j : Fin 2, (c.lay j).Range (l.getD j c.r0) ∧ ∃ d, (framed (T.R0 r) T.std.w).sys.Check (l.getD j c.r0) ((c.lay j).body (l.getD j c.r0) d) ∧
      Agree (l.getD j c.r0) ((c.lay j).body (l.getD j c.r0) d) (b j) := fun
    | ⟨0, _⟩ => ⟨(s 0).1, (s 0).2.2.elim fun _ q => q.elim fun _ q => (c.ver (0 : Fin 2)).spells (dm _) (s 0).1 q (s 0).2.1⟩
    | ⟨1, _⟩ => ⟨(s 1).1, (s 1).2.2.elim fun _ q => q.elim fun _ q => (c.ver (1 : Fin 2)).spells (dm _) (s 1).1 q (s 1).2.1⟩
  choose n d u w using this
  obtain ⟨v, m, -⟩ := (HL.prog (q := (T.NN T.p1).gate) T.N0ok.deg T.P.kp_eq c.all (fun _ b => b) bat).2.2 l (fun x => d x.1 x.2) dm
    ⟨fun j => ⟨n j, u j⟩, (congrArg (·.2.1) (w 0).1).trans (φ.trans (congrArg (·.2.1) (w 1).1).symm)⟩
  exact ⟨l, v, e, m⟩
end LoggedLedger.KitParts
#print axioms LoggedLedger.KitParts.three_sound
#print axioms LoggedLedger.KitParts.kinds_ok
#print axioms LoggedLedger.KitParts.four_solved
#print axioms LoggedLedger.KitParts.closes
#print axioms LoggedLedger.KitParts.drawn
#print axioms LoggedLedger.KitParts.fill_tapes
#print axioms LoggedLedger.KitParts.laid_met
#print axioms LoggedLedger.KitParts.wires
#print axioms LoggedLedger.KitParts.grid
#print axioms LoggedLedger.KitParts.enc
