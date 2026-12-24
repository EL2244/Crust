import Join.WideNamedSlices
import Join.TiedBounds
import Join.CellTypesExist
import Join.ShortTops
import Join.WideNodesProve
/-! The kit of four types on bytes, at fixed fields and at the row of 111 bits: its types, circuits, tables and calls. -/
open Finset Classical
set_option maxRecDepth 4000
namespace LoggedLedger.WideNodeRig
open LoggedLedger.NarrowNodeRig TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car WitnessLedger WitnessLedger.Real
  LoggedLedger.Frame ApprovalProof
/-- A tower of fields with a rig on the Keccak permutation, whose symbols have a map to their low bits. -/
structure Tower where
  (B K' K1 K E : Type)
  [i1 : Field B] [i2 : Field K'] [i3 : Field K] [i4 : Algebra F2 B] [i5 : Algebra F2 K] [i6 : Algebra B K] [i7 : Algebra B K'] [i8 : Algebra K' K]
  [i9 : IsScalarTower B K' K] [i10 : IsScalarTower F2 B K] [i11 : Fintype B] [i12 : Fintype K'] [i13 : Fintype K] [i14 : Field K1] [i15 : Algebra B K1]
  [i16 : Algebra K1 K] [i17 : IsScalarTower B K1 K] [i18 : Fintype K1] [i19 : Field E] [i20 : Algebra E B] [i21 : Algebra E K]
  [i22 : IsScalarTower E B K] [i23 : CharP B 2] [i24 : Fintype E]
  T : Full B K' K1 K FlatLedger.Gate.KI E (Fin 2112) Empty (Fin 1088) Empty (Fin 3 → ZMod 2)
  perm : ∃ ρ sg, T.P = keccak ρ sg
  π : B →ₗ[F2] K
  lo : Low T.sy π
attribute [instance] Tower.i1 Tower.i2 Tower.i3 Tower.i4 Tower.i5 Tower.i6 Tower.i7 Tower.i8 Tower.i9 Tower.i10 Tower.i11 Tower.i12 Tower.i13 Tower.i14
  Tower.i15 Tower.i16 Tower.i17 Tower.i18 Tower.i19 Tower.i20 Tower.i21 Tower.i22 Tower.i23 Tower.i24
theorem tower_exists : Nonempty Tower := by
  obtain ⟨B, K', K1, K, E, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, T, ρ, sg, h, -⟩ := full_exists 1
  obtain ⟨sy, π, lo, s0⟩ := low_exists (K := K) T.β
  exact ⟨{ B := B, K' := K', K1 := K1, K := K, E := E, T := {T with sy := sy, s0 := s0}, perm := ⟨ρ, sg, h⟩, π := π, lo := lo }⟩
/-- A kit whose nodes all have size j = 35 is a kit with nodes of both sizes. -/
theorem Rig.both_wide {B K' K1 ι E Gc Gs Cs Sp Tg : Type} {C : Car} [Field B] [Field K'] [Algebra F2 B] [Algebra F2 C.K] [Algebra B C.K] [Algebra B K']
    [Algebra K' C.K] [IsScalarTower B K' C.K] [IsScalarTower F2 B C.K] [Fintype B] [Fintype K'] [Fintype ι] [Field K1] [Algebra B K1]
    [Algebra K1 C.K] [IsScalarTower B K1 C.K] [Fintype K1] [Field E] [Algebra E B] [Algebra E C.K] [CharP B 2] [Fintype E] [Fintype Gc]
    [Nonempty Gc] [Fintype Gs] [Fintype Cs] [Fintype Sp] [AddCommGroup Tg] [Fintype Tg] {T : Rig B K' C.K ι} (x : Fin (4 * 31 + 3) ↪ C.K)
    {D : Std C} {R0 S : Kit (bytes C)} {hR : R0.h = hB T.sy T.P.p} {r0} {p : Plan E B C.K Gc Gs Cs Sp Tg rowP} {kind emb r π ap}
    (h : T.Drawn K1 D hR r0 p S kind emb r π ap) : Rig.Both K1 T x D hR r0 p S (fun _ => 454) kind emb r π ap :=
  ⟨h.fields, h.same, fun id => (h.types id).imp_right (.imp_right fun ⟨l, ev, Γ, e, t, n⟩ => ⟨l, by
    rcases n with ⟨ch, sl, k, a, b, c, u⟩ | ⟨κ1, ch, k, a, b, c, u⟩ <;> rw [k]
    exacts [.f35 _ ev Γ ch sl e ⟨a, b, c⟩ u fun hd c m => let ⟨k, δ, δ', g⟩ := t hd c m; ⟨k.lay, by rw [g]; exact .own k δ δ', False.elim⟩,
      .o35 _ ev Γ κ1 ch e ⟨a, b, c⟩ u fun hd c m => let ⟨k, δ, δ', g⟩ := t hd c m; ⟨k.lay, by rw [g]; exact .own k δ δ', False.elim⟩]⟩),
    h.inj, h.lk, h.pi, h.heads, h.read, fun _ => h.wd, h.wb⟩
namespace Fixed
noncomputable def tw : Tower := tower_exists.some
instance : CharP tw.K 2 := charP_of_injective_algebraMap (algebraMap tw.B tw.K).injective 2
noncomputable abbrev T := tw.T
noncomputable abbrev r := s35_60_1a
theorem row : r ∈ srows := .head _
/-- The merge proofs with four slots and with one. -/
theorem four : T.IsFour (C := T.car) (·.1.1) (Fin.ofNat 4 ·) id (Fin.castAdd 4) T.std (T.R0 r) .four := T.is4 r _ _
theorem one : T.IsOne (C := T.car) T.κ1 (·.1.2) id 0 T.std (T.R0 r) .one := T.is1 r _ _
/-- The group and the approval proof. -/
noncomputable def grp : T.Grp (C := T.car) T.std (R := T.R0 r) rfl .grp := T.G r
noncomputable def app : T.App (C := T.car) T.std (R := T.R0 r) rfl T.W .app := T.Ap r
/-- Check of the four-slot merge proof, as a circuit of sponge calls. -/
noncomputable def circuit : HL (gates (T.NN T.p1)) (blocks T.P.p) (fun x : (bytes T.car).Rec => x.id = .four)
    fun x b => (T.lay r .four).Range x ∧ (framed (T.R0 r) T.std.w).sys.Check x b := four.ver.hl
/-- Every type accepts a body in format: a pair (bodies of zeros, at chosen challenges), a four over four such pairs, a one over that four. -/
theorem passes : ∃ x y p, T.Good r .four [x] ∧ T.Good r .one [y] ∧ T.Good r .pair p ∧
    (∀ c : Fin 8, (x.hd.1 c).2.2 = .pair ∧ x.nv c = (T.n4 (T.gam r 0 0)).nat x.hd c p (x.past 7)) ∧
    (y.hd.1 0).2.2 = .four ∧ y.nv (0 : Fin 8) = (T.n1 (T.gam r 0 0)).nat y.hd (0 : Fin 8) [x] (y.past 5) := by
  obtain ⟨-, -, -, c4, c1⟩ := T.slots r 0 0
  obtain ⟨p, q⟩ := T.pair r
  obtain ⟨W, z, e⟩ := c4 (fun _ => .pair) (fun _ => p) fun _ => q
  obtain ⟨⟨_, _, st, nv⟩, b, rfl, rfl, -, -, u, k⟩ := four.proves T.sp.1 (fun _ _ => id) id (fun _ => rfl) (by decide)
    (fun _ => (default, 8, .pair), T.r0.hd.2) _ W z e fun _ _ _ => default
  have g : T.Good r .four [⟨.four, (fun _ => (default, 8, .pair), T.r0.hd.2), st, nv⟩] := ⟨rfl, fun _ => b, trivial, fun | ⟨0, _⟩, _, rfl => k⟩
  obtain ⟨W, z, e⟩ := c1 _ _ g
  obtain ⟨⟨_, _, st, nv⟩, b, rfl, rfl, -, -, v, k⟩ := one.proves T.sp.2 (fun _ _ => id) id (fun _ => rfl)
    (fun _ => (default, 33, .four), T.r0.hd.2) _ W z e fun _ _ _ => default
  exact ⟨_, ⟨.one, _, st, nv⟩, p, g, ⟨rfl, fun _ => b, trivial, fun | ⟨0, _⟩, _, rfl => k⟩, q, fun _ => ⟨rfl, u _⟩, rfl, v _⟩
/-- Each of the five lists has an exact table in every slot. -/
theorem tabled (c) (li : Li) : ∃ sl, ∃ s : Tabled (T.Y0 r) li.ts li.Φ (T.grid T.p1 c) T.κ.linearIndependent (T.gam r 0 0 li) sl,
    (∀ j, s.lay j = T.lay r li.ts[j]) ∧ s.has.Exact := T.tabled r 0 0 c li
/-- A table that holds the circuit of a four-slot merge proof and asks no more. -/
theorem has : ∃ (t : Tab tw.B tw.K _ _ _ (Cell 35) Sc) (ub : _) (m : t.Has ub (four.kin T.r0).all), m.Exact := by
  obtain ⟨_, ⟨k, t, m, _, _⟩, rfl, x⟩ := four.tabled T.r0 0 0 0 T.b0
  exact ⟨t, _, m, x⟩
/-- The kit is built, so its system meets the conditions of the main theorem. -/
theorem ok : ∃ sl, (framed (T.kit r (T.gam r 0 0) sl) T.std.w).sys.OK :=
  (T.works r s35_60_1a_ok le_rfl 0 0 (T.Y0 r)).imp fun _ h => (h.1.ok s35_60_1a_ok).sys
noncomputable abbrev R := T.kit r (T.gam r 0 0) fun _ _ _ _ _ _ => T.b0
theorem drawn : T.Drawn (C := T.car) tw.K1 T.std (R0 := T.R0 r) rfl T.r0 T.p (framed R T.std.w) (framed R T.std.w).kind (framed R T.std.w).emb r T.wt
    (· = .app) := T.drawn r 0 0 s35_60_1a_ok le_rfl _
noncomputable local instance : DecidableEq FlatLedger.Gate.KI := fun _ _ => propDecidable _
noncomputable def side0 (rd : Wd 48 ≃ (Fin 3 → tw.K)) : Side tw.K :=
  ⟨⟨zero 31, zero_len _⟩, 2, 0, fun _ => z64, 0, fun _ => rd.symm 0, 0, 0, fun _ => [], by simp, fun _ _ => none, fun _ _ _ _ _ => true⟩
/-- All premises of drawn_named at work 2^111, with an idle program; the block proof has a reader. -/
theorem named_met : r ∈ srows ∧ T.Drawn (C := T.car) tw.K1 T.std (R0 := T.R0 r) rfl T.r0 T.p
      (framed (Rig.sized (C := T.car) R R.kind R.emb R.slice) T.std.w) R.kind R.emb r T.wt (· = .app) ∧
    (∀ id, T.std.node id = false ↔ (R.kind id).isLeft) ∧ ∀ slice, ∃ (V : Side tw.K) (G : _)
      (X : Told (framed_is (Rig.sized (C := T.car) R R.kind R.emb slice) T.std.w) V.par G)
      (Θ : Closer tw.K' tw.K tw.K FlatLedger.Gate.KI (Fin 128) X.toReads G tw.K) (_ : Θ.Reader), let Γ := (X.bare.reading Θ.seals Θ.call).game
      ((2 ^ 111 : ℕ) : ℝ) ^ 10 ≤ 2 ^ r.bits ∧ X.Fd ≤ 8 * 2 ^ 111 ∧
      (Γ.ledgerGame.use.Hyp X.Q (2 ^ 111) 1 (r.W r.cm) fun k : Bool => bif k then r.W 64 else r.W r.dg) ∧
      Γ.M.law.P Γ.ledgerGame.ShortCol ≤ r.ch * (2 ^ 111 : ℕ) / 2 ^ 127 := by
  obtain ⟨-, ⟨ek⟩, ⟨rd⟩⟩ := ser_exists T.p 12
  obtain ⟨a, b, c⟩ := T.named_met r row le_rfl (side0 rd) ek rd 0 0 fun _ _ _ _ _ _ => T.b0
  refine ⟨row, a, b, fun slice => ?_⟩
  obtain ⟨V, G, X, Θ, -, f, h, s⟩ := c slice (2 ^ 111)
  exact ⟨V, G, X, Θ, Θ.table, by rw [Nat.cast_pow, ← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by decide), f, h, s.trans (by
    rw [show r.ch = 1 from rfl]; positivity)⟩
/-- All premises of both_tied at work 2^111, with merge proofs of size j = 35 and an idle program. -/
theorem tied_met : ∃ x slice, let S := framed (Rig.sizes (C := T.car) R (fun _ => 454) R.kind R.emb R.slice) T.std.w
    r ∈ srows ∧ Rig.Both (C := T.car) tw.K1 T.toRig x T.std (R0 := T.R0 r) rfl T.r0 T.p S (fun _ => 454) R.kind R.emb r T.wt (· = .app) ∧
    (∀ id, T.std.node id = false ↔ (R.kind id).isLeft) ∧
    Rig.Parsed (C := T.car) tw.K1 T.toRig x T.std (R0 := T.R0 r) rfl T.r0 T.p S (fun _ => 454) R.kind R.emb slice ∧ ∃ (V : Side tw.K) (G : _)
      (X : Told (framed_is (Rig.sizes (C := T.car) R (fun _ => 454) R.kind R.emb slice) T.std.w) V.par G)
      (Θ : Closer tw.K' tw.K tw.K FlatLedger.Gate.KI (Fin 128) X.toReads G tw.K) (ρ : Θ.Reader), let Γ := (X.bare.reading ρ.seals Θ.call).game
      ((2 ^ 111 : ℕ) : ℝ) ^ 10 ≤ 2 ^ r.bits ∧ X.Fd ≤ 8 * 2 ^ 111 ∧
      (Γ.ledgerGame.use.Hyp X.Q (2 ^ 111) 1 (r.W (cutBytes V)) fun k => r.W (T.std.w.width k)) ∧
      Γ.M.law.P Γ.ledgerGame.ShortCol ≤ r.ch * (2 ^ 111 : ℕ) / 2 ^ 127 := by
  obtain ⟨-, a, b, c⟩ := named_met
  have h := Rig.both_wide ((Fin.castLEEmb (by decide)).trans T.x2) a
  obtain ⟨sl, u⟩ := h.parsed
  obtain ⟨V, G, X, Θ, -, n, f, w, s⟩ := c sl
  have t := Rig.tied (D := T.std) V row
  exact ⟨_, sl, row, h, b, fun id => (u id).imp_left And.right, V, G, X, Θ, Θ.table, n, f, (congrArg₂ _ t.1 t.2).mpr w, s⟩
/-- All premises of tops_named, for the four-slot merge proof with cl steps a climb, on an exact table of 2,005 + 8 cl calls, with a body in format
that passes and has roots of depth 0. -/
theorem tops_met {cl : ℕ} (l : cl ≤ 8) : ∃ (V : Side tw.K) (Z : Reads ((fm (T.R0 r) T.std.w).heads (framed_is _ _)) V.par) (a : Base FlatLedger.Gate.KI T.P.p T.sy Z)
    (c : Kin (bytesB T.sy T.P.p T.std (T.R0 r) a.hR) (T.NN T.p1) [.four] fun _ _ => True)
    (t : Tab tw.B tw.K _ _ _ (Fin (2005 + 8 * cl)) Sc) (ub : _) (m : t.Has ub c.all),
    (∃ N : NodeFmt T.sy T.std (T.R0 r) .four, c.lay ⟨0, one_pos⟩ = N.upto a.hR cl) ∧
      (∀ j, ((T.NN T.p1).gate j).totalDegree ≤ 4) ∧ LinearIndependent tw.B T.κ ∧ m.Exact ∧ ∃ x b u ys, x.id = .four ∧
      (c.lay ⟨0, one_pos⟩).Range x ∧ (c.lay ⟨0, one_pos⟩).Shows x u ys b ∧ (framed (T.R0 r) T.std.w).sys.Check x b := by
  obtain ⟨-, ⟨ek⟩, ⟨rd⟩⟩ := ser_exists T.p 12
  obtain ⟨c, t, m, e, x⟩ := four.top T.r0 l
  obtain ⟨-, -, -, c4, -⟩ := T.slots r 0 0
  obtain ⟨p, q⟩ := T.pair r
  obtain ⟨W, z, eq⟩ := c4 (fun _ => .pair) (fun _ => p) fun _ => q
  obtain ⟨y, b, i, -, -, -, -, n, k, u, s⟩ := four.proves_flat T.sp.1 (fun _ _ => id) id (fun _ => rfl) (by decide) T.r0.hd _ W z eq fun _ _ _ => default
  let V := side T.Pk T.Fk {side0 rd with fill := T.std.fill, hm := T.hm} (hB T.sy T.P.p) ek rd
  let Z := reads4 T.sy (T.R0 r) T.std.w V (fun _ => rfl)
    (fun _ => ⟨⟨⟨0, 0, 0, 0, (0, []), [], [], []⟩, 0, 0, ⟨zero 62, zero_len _⟩, 0, 0, []⟩, z64, []⟩) (fun _ => rfl) (fun _ c => c.elim 0 (·.1))
    (T.σ.pc (C := T.car)) .grp .app (·.2.1) rfl
    (fun _ _ w e => (Side.arows _ ek ek (fun _ => rfl) (fun _ => rd.apply_symm_apply _) _).2 ⟨w.2.1, w.2.2, e⟩) fun _ _ _ _ _ _ _ _ => rfl
  exact ⟨V, Z, ⟨rfl, ⟨rfl, fun _ => rfl⟩, tw.π, tw.lo, Kec.flip.trans T.P.sg, T.P.kp, T.P.kp_eq, 128, _, fun s _ => port4_eq T.sy s⟩,
    c, t, _, m, ⟨four.nf, e⟩, T.N0ok.deg, T.κ.linearIndependent, x, y, b, by
      rw [e]; exact ⟨u, _, i, (NodeFmt.flat _ _ n s cl).1, (NodeFmt.flat _ _ n s cl).2, k⟩⟩
/-- The specified calls of the kit. -/
noncomputable abbrev G : Spec (framed (T.R0 r) T.std.w).sys := @Spec.std _ (inferInstanceAs (Fintype Ty)) (.plain _) Unit none
/-- On a table of four calls with distinct answers, the answer to the first call of a four-slot merge proof lies on the chain of its type, past
the id of the type, and on no other chain. -/
theorem chain : ∃ g k, Bij g ∧ G.At g .four k ∧ ¬ G.Ev g (G.tid .four) k ∧ ∀ id, G.At g id k → id = .four := by
  let k : ℕ → Fin 256 → Bool := fun n i => i.1 = n
  have ki : ∀ a < 4, ∀ b < 4, k a = k b → a = b := fun a x b _ e => by simpa [k] using congrFun e ⟨a, by omega⟩
  let w : Fin 4 → G.W := ![.con none [], .con (some .four) [k 0], .con none [k 0, k 1], .node (k 2) 0 (.inl (k 1)) (some T.r0.hd) default 0]
  have wi : Function.Injective w := fun a b e => by fin_cases a <;> fin_cases b <;> first | rfl | cases e
  let g := fun x y => ∃ i, x = w i ∧ y = k i
  have b : Bij g := ⟨by rintro _ _ _ ⟨i, rfl, rfl⟩ ⟨j, e, rfl⟩; rw [wi e], by
    rintro _ _ _ ⟨i, rfl, rfl⟩ ⟨j, rfl, e⟩; rw [Fin.ext (ki _ i.2 _ j.2 e)]⟩
  have s : g (w 3) (k 3) := ⟨3, rfl, rfl⟩
  have a : G.At g .four (k 3) := .step (.zero (.c2 (.c0 ⟨0, rfl, rfl⟩) (.c1 (.c0 ⟨0, rfl, rfl⟩) ⟨1, rfl, rfl⟩) ⟨2, rfl, rfl⟩)) s
  exact ⟨g, k 3, b, a, fun e => e.con.elim fun _ x => x.elim fun _ x => (nomatch b.2 _ _ _ x s), fun _ e => e.inj b a⟩
end Fixed
end LoggedLedger.WideNodeRig
#print axioms LoggedLedger.WideNodeRig.Fixed.passes
#print axioms LoggedLedger.WideNodeRig.Fixed.tabled
#print axioms LoggedLedger.WideNodeRig.Fixed.has
#print axioms LoggedLedger.WideNodeRig.Fixed.ok
#print axioms LoggedLedger.WideNodeRig.Fixed.named_met
#print axioms LoggedLedger.WideNodeRig.Fixed.tied_met
#print axioms LoggedLedger.WideNodeRig.Fixed.tops_met
#print axioms LoggedLedger.WideNodeRig.Fixed.chain
