import PaidCells.CloserTable
import Join.CellTypesExist
/-! A block proof on cells for one group with its approval: the prover's inputs spell the group's body wherever Check reads. -/
open Finset Classical Module
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option maxRecDepth 4000
namespace LoggedLedger
open TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car WitnessLedger WitnessLedger.Par WitnessLedger.Real Frame
  ApprovalProof ApprovalProof.Plan
theorem small_entry {n E} (l : n ≤ 2048) (h : Seal.ents.find? (n ≤ ·.J) = some E) : E.ins = [] := by
  have a : ∀ E ∈ Seal.ents.take 25, E.ins.isEmpty = true := by decide +kernel
  have b : ∃ E ∈ Seal.ents.take 25, 2048 ≤ E.J := by decide +kernel
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome (p := (n ≤ ·.J))).2 (b.imp fun _ y => ⟨y.1, decide_eq_true (l.trans y.2)⟩))
  rw [← List.take_append_drop 25 Seal.ents, List.find?_append, hx] at h
  cases h
  exact List.isEmpty_iff.1 (a _ (List.mem_of_find?_eq_some hx))
theorem GroupPlan.bits_thin {K N It Ty : Type} [Field K] [Fintype K] [Algebra F2 K] [Fintype N] [Inhabited It] {pr : Ty → Prg K N It} {x}
    (h : ∀ τ, (pr τ).bat = false) : ∀ d, (GroupPlan.bits (default : GroupPlan.Ord pr x) d).length ≤ d
  | 0 => le_rfl
  | d + 1 => by
    have := bits_thin (x := x) h d
    rw [GroupPlan.bits, List.flatMap_eq_nil_iff.2 fun u _ => by simp [GroupPlan.nU, h], List.length_append, List.nil_append]
    split_ifs
    · exact (Nat.add_comm _ _).trans_le (Nat.succ_le_succ this)
    · exact (Nat.zero_add _).trans_le (this.trans (Nat.le_succ _))
variable {B K' ι E Gc Gs Cs Sp Tg : Type} [Field B] [Field K'] [Algebra F2 B] [Algebra B K'] [Fintype B] [Fintype K'] [Fintype ι]
  [Field E] [Algebra E B] [CharP B 2] [Fintype E] [Fintype Gc] [Nonempty Gc] [Fintype Gs] [Fintype Cs] [Fintype Sp] [AddCommGroup Tg] [Fintype Tg]
  {C : Car} [Algebra F2 C.K] [Algebra B C.K] [Algebra K' C.K] [IsScalarTower B K' C.K] [IsScalarTower F2 B C.K] [Algebra E C.K] [CharP C.K 2]
  {T : NarrowNodeRig.Rig B K' C.K ι} {D : Std C} {R : Kit (bytes C)} {V : Side C.K} {Z : Reads ((fm R D.w).heads (framed_is R D.w)) V.par}
namespace NarrowNodeRig.Rig
theorem pair_cut {a : Base ι T.P.p T.sy Z} (nO : a.nO = 128) {g ap} (G : T.Grp D a.hR g) {p : Plan E B C.K Gc Gs Cs Sp Tg rowP} {W}
    (A : T.App (p := p) D a.hR W ap) (lay : ∀ id, Lay (bytesB T.sy T.P.p D R a.hR) id) (lg : lay g = G.lay a.hR) (la : lay ap = A.lay a.hR)
    (pc : ∀ y y', y.2.1 = y'.2.1 → Z.pc y = Z.pc y') (r0 : (bytes C).Rec)
    (fl : ∀ m, D.fl m = 68 * ((m + 71) / 68)) (nt : G.nt = Nat.rec 2048 (fun i _ => ntG i) ∧ A.nt = Nat.rec 2048 fun i _ => ntA i)
    (h : R.sys.last g = 6 ∧ R.sys.last ap = 2 ∧ G.nO = 128 ∧ A.nO = 0 ∧ G.nS = 512 ∧ A.nS = 177 ∧ D.dep g = 3 ∧ D.dep ap = 0 ∧ R.depth g = 10 ∧
      R.depth ap = 4 ∧ Nat.card G.Q = 40 ∧ Nat.card A.Q = 37) :
    ∃ i : Cut a (T.NN T.p1), let l := i.prog (M := T.NN T.p1) T.N0ok.deg T.κ.linearIndependent false
      (l.g.s ≤ 1704 ∧ l.g.nr ≤ 2 ^ 17) ∧ i.kind = leafKind g ap (some true) ∧ ∀ (o o' : (framed R D.w).sys.Occ) b b', o.rc.id = g → o'.rc.id = ap →
        Fine lay o.rc b → Z.Ties o.rc ((fm R D.w).hd o.rc.id b.y b.rt) → Fine lay o'.rc b' → b.y.2.1 = b'.y.2.1 →
        ∃ v, l.Meets [o.rc, o'.rc] v ∧ Agree o.rc (l.dec [o.rc, o'.rc] v).1 b := by
  have f : D.fl 64 = 68 := fl _
  have z : Nat.card G.ver.hl.Ca + Nat.card A.ver.hl.Ca ≤ 1698 ∧ Nat.card G.ver.hl.t.Cn + Nat.card A.ver.hl.t.Cn ≤ 4000 := by
    rw [(G.sizes a.hR _).1, (G.sizes a.hR _).2, (A.sizes a.hR _).1, (A.sizes a.hR _).2, h.1, h.2.1,
      show Nat.card G.ver.t.Cn = Nat.card (Unit ⊕ Fin 5 ⊕ G.Q) from rfl, show Nat.card A.ver.t.Cn = Nat.card (Fin 3 ⊕ Fin 37 × Fin 4 ⊕ Fin 37) from rfl]
    simp only [fl, nt, h, G.pc, A.pc, Nat.card_sum, Nat.card_prod, Nat.card_fin, Nat.card_unique]
    decide
  have hN : G.nO = a.nO := h.2.2.1.trans nO.symm
  obtain ⟨x, y, k⟩ := full_named (a := a) (M := T.NN T.p1) T.N0ok.deg T.κ.linearIndependent false (o := some ap) (G.two A r0)
    (fun | ⟨0, _⟩ => ⟨_, rfl⟩ | ⟨1, _⟩ => ⟨_, rfl⟩) G.pt (fun _ _ => ⟨hN ▸ G.by_len _ 0 2, G.pt_eq _⟩) fun _ _ e => fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => pc _ _ e
  refine ⟨.full (G.two A r0) (fun | ⟨0, _⟩ => ⟨_, rfl⟩ | ⟨1, _⟩ => ⟨_, rfl⟩) G.pt (fun _ _ => ⟨hN ▸ G.by_len _ 0 2, G.pt_eq _⟩)
    fun _ _ e => fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => pc _ _ e, ?_, rfl, fun o o' b b' e e' u t u' c => ?_⟩
  rotate_left
  · subst e e'
    rw [Fine, lg] at u
    rw [Fine, la] at u'
    exact ((k (o, some o') rfl).2 ![b, b'] c t fun | ⟨0, _⟩ => u | ⟨1, _⟩ => u').imp fun _ => .imp_right And.left
  rw [y, x, f, show ∑ j, _ = Nat.card G.ver.hl.Ca + Nat.card A.ver.hl.Ca from Fin.sum_univ_two _, show ∑ j, _ = Nat.card G.ver.hl.t.Cn +
    Nat.card A.ver.hl.t.Cn from Fin.sum_univ_two _, show Nat.card (G.two A r0).Cφ = 7 from Nat.card_fin 7]
  omega
end NarrowNodeRig.Rig
namespace Frame
variable {K Gk Yy L : Type} [Field K] [Algebra F2 K] [Algebra B K] [IsScalarTower F2 B K] [Fintype K] [Fintype Yy] [DecidableEq Yy]
  {p : St B K (Fin 68) (Fin 4) → St B K (Fin 68) (Fin 4)} [Field L] {C : Car} {sy : Byte × Byte ≃ B} {D : Std C} {R : Kit (bytes C)} {V : Side L}
  {Z : Reads ((fm R D.w).heads (framed_is R D.w)) V.par} {a : Base Yy p sy Z}
  {J I A1 A2 T2 Eq σ Q : Type} [Fintype J] [Fintype I] [Fintype A1] [Fintype A2] [Fintype T2] [Fintype Eq]
  {M : NodeRounds.Sys F2 B K J I A1 A2 T2 Eq σ Q} (deg : ∀ j, (M.gate j).totalDegree ≤ 4) {κ : Fin 8 → K} (hκ : LinearIndependent B κ)
/-- One small thin type makes a block proof whose lists of one item are spelt. -/
theorem cells_one [CharP K 2] {Bs : Type} [Field Bs] [Fintype Bs] [Algebra Bs K] (i : Cut a M)
    (sz : (i.prog deg hκ false).g.s ≤ 1704 ∧ (i.prog deg hκ false).g.nr ≤ 2 ^ 17)
    (cB : Fintype.card Bs = 2 ^ 32) (cK : Fintype.card K = 2 ^ 128) (cι : Fintype.card Yy = 320) :
    ∃ t : Cells a M Bs K (Fin 128) K, t.Named deg hκ (fun _ => false) ∧ t.types.Pinned ∧ Nonempty t.types.Sh ∧ ∀ Gd y v, i.kind y →
      (i.prog deg hκ false).Meets (recs y) v → Gd (recs y) ((i.prog deg hκ false).dec (recs y) v) → ∃ x, t.types.Spelt Gd x ∧ ∃ z, t.types.At x y z := by
  obtain ⟨Y, _, Sg, κ, b, c⟩ := back_pins cB cK
  let β := finBasisOfFinrankEq F2 K (dim7 cK)
  let t : Cells a M Bs K (Fin 128) K :=
    { Ty := Unit, Ex := Unit, cut := fun _ => i, laid := fun _ => i.prog deg hκ false, ord := fun _ => default, ι := .refl _
      em := .of (NarrowNodeRig.emb (by simp [cι])) _ _ (fun _ => rfl) fun _ => rfl, sb := NarrowNodeRig.emb (by simp [cι])
      jb := NarrowNodeRig.emb (by simp), e := β, es := β.traceDual
      dual := fun j j' => by rw [β.trace_traceDual_mul]; try simp [eq_comm]
      cards := ⟨cB, cK⟩, Y := Y, Sg := Sg, built := b, κ := κ }
  refine ⟨t, fun _ => rfl, c, ⟨(⟨[], nofun, by simp⟩, ())⟩, fun Gd y v k m g => ?_⟩
  have s : ∑ a, GroupPlan.cnt [((), [recs y])] a * (GroupPlan.ty t.types.pr [((), [recs y])] a).s ≤ 1704 :=
    (Fin.sum_univ_one _).trans_le ((Nat.one_mul _).trans_le sz.1)
  have ft : GroupPlan.Fits t.types.pr [((), [recs y])] := by
    refine ⟨?_, s.trans (by norm_num)⟩
    rintro ⟨a, (u : a < 1)⟩
    obtain rfl := Nat.lt_one_iff.1 u
    have := (Nat.clog_le_iff_le_pow one_lt_two).2 sz.2
    show Nat.clog 2 (i.prog deg hκ false).g.nr + Nat.clog 2 1 + Nat.clog 2 1 ≤ 32
    rw [Nat.clog_one_right]; omega
  refine ⟨(⟨_, ft⟩, ()), ⟨?_, small_entry (s.trans (by decide)) (Seal.first_entry ft.2).choose_spec.1, (GroupPlan.bits_thin (fun _ => rfl) 5).trans (by norm_num)⟩,
    (⟨0, one_pos⟩, 0), one_pos, ⟨k, trivial⟩, rfl⟩
  rintro ⟨a, (u : a < 1)⟩ j l
  obtain rfl := Nat.lt_one_iff.1 u
  obtain rfl := Nat.lt_one_iff.1 l
  exact ⟨v, m, g⟩
/-- The same for two types and lists of two items. -/
theorem cells_two [CharP K 2] {Bs : Type} [Field Bs] [Fintype Bs] [Algebra Bs K] (i : Bool → Cut a M)
    (sz : (((i false).prog deg hκ false).g.s + ((i true).prog deg hκ false).g.s ≤ 2048) ∧ ∀ τ, ((i τ).prog deg hκ false).g.nr ≤ 2 ^ 19)
    (cB : Fintype.card Bs = 2 ^ 32) (cK : Fintype.card K = 2 ^ 128) (cι : Fintype.card Yy = 320) :
    ∃ t : Cells a M Bs K (Fin 128) K, t.Named deg hκ (fun _ => false) ∧ t.types.Pinned ∧ Nonempty t.types.Sh ∧
      ∀ (Gd : List R.sys.Rec → Data (fm R D.w) → Prop) (y : Bool → _), (∀ τ, (i τ).kind (y τ) ∧ ∃ v,
      ((i τ).prog deg hκ false).Meets (recs (y τ)) v ∧ Gd (recs (y τ)) (((i τ).prog deg hκ false).dec (recs (y τ)) v)) →
      ∃ x, t.types.Spelt Gd x ∧ ∀ τ, ∃ z, t.types.At x (y τ) z := by
  obtain ⟨Y, _, Sg, κ, b, c⟩ := back_pins cB cK
  let β := finBasisOfFinrankEq F2 K (dim7 cK)
  let t : Cells a M Bs K (Fin 128) K :=
    { Ty := Bool, Ex := Unit, cut := i, laid := fun τ => (i τ).prog deg hκ false, ord := fun _ => default, ι := .refl _
      em := .of (NarrowNodeRig.emb (by simp [cι])) _ _ (fun _ => rfl) fun _ => rfl, sb := NarrowNodeRig.emb (by simp [cι])
      jb := NarrowNodeRig.emb (by simp), e := β, es := β.traceDual
      dual := fun j j' => by rw [β.trace_traceDual_mul]; try simp [eq_comm]
      cards := ⟨cB, cK⟩, Y := Y, Sg := Sg, built := b, κ := κ }
  refine ⟨t, fun _ => rfl, c, ⟨(⟨[], nofun, by simp⟩, ())⟩, fun Gd y k => ?_⟩
  let x := [(false, [recs (y false)]), (true, [recs (y true)])]
  have s : ∑ a, GroupPlan.cnt x a * (GroupPlan.ty t.types.pr x a).s ≤ 2048 :=
    (Fin.sum_univ_two _).trans_le ((congrArg₂ (· + ·) (Nat.one_mul _) (Nat.one_mul _)).trans_le sz.1)
  have g : ∀ τ, Nat.clog 2 ((i τ).prog deg hκ false).g.nr + Nat.clog 2 2 + Nat.clog 2 1 ≤ 32 := fun τ => by
    have := (Nat.clog_le_iff_le_pow one_lt_two).2 (sz.2 τ)
    have : Nat.clog 2 2 ≤ 1 := (Nat.clog_le_iff_le_pow one_lt_two).2 (by decide)
    rw [Nat.clog_one_right]; omega
  have ft : GroupPlan.Fits t.types.pr x := by
    refine ⟨?_, s.trans (by norm_num)⟩
    rintro ⟨a, (u : a < 2)⟩
    interval_cases a
    exacts [g false, g true]
  refine ⟨(⟨x, ft⟩, ()), ⟨?_, small_entry s (Seal.first_entry ft.2).choose_spec.1, (GroupPlan.bits_thin (fun _ => rfl) 5).trans (by norm_num)⟩, ?_⟩
  · rintro ⟨a, (u : a < 2)⟩ j l
    interval_cases a <;> obtain rfl := Nat.lt_one_iff.1 l
    exacts [(k false).2, (k true).2]
  · rintro (_ | _)
    exacts [⟨(⟨0, two_pos⟩, 0), one_pos, ⟨(k false).1, trivial⟩, rfl⟩, ⟨(⟨1, one_lt_two⟩, 0), one_pos, ⟨(k true).1, trivial⟩, rfl⟩]
end Frame
end LoggedLedger
