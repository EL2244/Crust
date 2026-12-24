import Join.SealThinType
import Join.SlotTestFamilies
/-! Types on shared calls, thin or batched: a table that holds a hash-linear test is a type with the row equivalence. -/
open Finset Module Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LoggedLedger
open TapeTheorems TapeTheorems.NodeRounds Seal
variable {B K Cp Rt Ca Gk Gm It Bd Yy : Type} [Field B] [Field K] [Fintype K] [Algebra NodeRounds.F2 B] [Algebra NodeRounds.F2 K] [Algebra B K]
  [IsScalarTower NodeRounds.F2 B K] [Fintype Gk] [Fintype Gm] [Fintype Cp] [Fintype Rt] [Fintype Ca] [Fintype Yy] [DecidableEq Yy] [Inhabited It]
  {q : Gm → MvPolynomial Gk K} (d : ∀ j, (q j).totalDegree ≤ 4)
/-- mons at depth 3: a monomial of degree 1 is a copy. -/
noncomputable def mons3 (q : Gm → MvPolynomial Gk K) : Circ K (Gk ⊕ Mo Gk ⊕ Gm) (Gk × Fin 5) :=
  { mons q with
    dep := Sum.elim 0 (Sum.elim (·.1.length - 1) fun _ => 3), rank := Sum.elim 0 (Sum.elim 1 2), cd := fun c => c.2 - 1
    lin := Sum.elim 0 (Sum.elim (fun l => Sum.elim (fun a => if l.1 = [a] then 1 else 0) 0) fun j => (mons q).lin (.inr (.inr j)))
    b := fun w c z => if c.2 = 1 then 0 else (mons q).b w c z
    hl := by
      rintro (w | w | w) (z | z | z) h <;> try exact absurd rfl h
      exacts [⟨Nat.zero_le _, one_pos⟩, ⟨Nat.sub_le_of_le_add z.2, one_lt_two⟩]
    hb := by
      rintro (w | w | w) c (z | z | z) h <;> try exact absurd (ite_self _) h
      obtain ⟨n, h⟩ := ite_ne_left_iff.1 h
      obtain ⟨⟨a, b⟩, -⟩ := ite_ne_right_iff.1 h.symm
      have : c.2.1 ≠ 1 := fun e => n (Fin.ext e)
      have := congrArg List.length a
      simp only [mons, Sum.elim_inr, Sum.elim_inl, Pi.zero_apply, List.length_cons] at *
      omega }
theorem mons3_sat {v x} (h : (mons3 q).Sat (Sum.elim v 0) x) : (mons q).Sat (Sum.elim v 0) x := by
  have a : x (.inr (.inl ⟨[], by simp⟩)) = 1 := (h _).trans (by simp [Circ.rhs, mons3, mons])
  intro w
  refine (h w).trans (congrArg _ ?_)
  rcases w with w | ⟨l, n⟩ | w
  · simp [Circ.rhs, mons3, mons]
  swap; · simp [Circ.rhs, mons3, mons]
  simp only [Circ.rhs, mons3, mons, Fintype.sum_sum_type, Sum.elim_inr, Sum.elim_inl, Pi.zero_apply, zero_mul, sum_const_zero, add_zero,
    zero_add, ite_self, Fintype.sum_prod_type, add_assoc, ← sum_add_distrib]
  refine congrArg _ (sum_congr rfl fun g _ => ?_)
  have e : ∑ z : Mo Gk, (if l = g :: z.1 ∧ (1 : Fin 5).1 = l.length then 1 else 0) * x (.inr (.inl z)) = if l = [g] then 1 else 0 := by
    rw [sum_eq_single ⟨[], by simp⟩ (fun z _ u => by
      rw [if_neg fun e => u (Subtype.ext (List.eq_nil_of_length_eq_zero (Nat.succ.inj (e.2.trans (congrArg List.length e.1))).symm)),
        zero_mul]) (by simp), a]
    by_cases e : l = [g] <;> simp [e]
  rw [← e, mul_comm, ← Fintype.sum_ite_eq' (1 : Fin 5) fun i => x (.inl g) * ∑ z : Mo Gk,
    (if l = g :: z.1 ∧ i.1 = l.length then 1 else 0) * x (.inr (.inl z)), ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by split_ifs <;> simp
variable (prev : Ca → Option Ca) (p : St B K Rt Cp → St B K Rt Cp) (sg : (Fin 5 × Yy → NodeRounds.F2) ≃+ St B K Rt Cp) {k : Kp Yy}
  (hp : ∀ v, p (sg v) = sg (k.perm 3 v)) {E : It → (Ca × Bool × Rt → B) → Prop} (t : HLin (fun j v => MvPolynomial.eval v (q j)) E)
section
omit [Fintype K] [Inhabited It]
/-- Bits of (Out, In) of the calls, one cell a call. -/
abbrev Io (Ca Yy : Type) [Fintype Ca] := Fin (Fintype.card Ca) → Fin 5 × Yy ⊕ Fin 5 × Yy → NodeRounds.F2
/-- Out (true) or In of call x. -/
noncomputable def ioAt (b : Bool) (x : Ca) : Io Ca Yy →+ St B K Rt Cp :=
  .mk' (fun io => sg fun n => io (Fintype.equivFin Ca x) (cond b (.inl n) (.inr n))) fun _ _ => map_add sg _ _
/-- In less the Out before it. -/
noncomputable def ioDif (x : Ca) : Io Ca Yy →+ St B K Rt Cp := ioAt sg false x - (prev x).elim 0 (ioAt sg true)
/-- The symbols of blocks and outputs. -/
noncomputable def ioSym : Io Ca Yy →+ (Ca × Bool × Rt → B) :=
  .mk' (fun io z => (cond z.2.1 (ioAt sg true) (ioDif prev sg) z.1 io).1 z.2.2) fun _ _ => funext fun _ => by simp
end
/-- The views: entries of the vectors, capacities, and the linear part of each condition. -/
noncomputable def netView (ρ : It) : (t.Ve × (Gk ⊕ Mo Gk ⊕ Gm)) ⊕ (Ca × Cp) ⊕ t.Cn → Io Ca Yy →+ K := Sum.elim
  (fun z => z.2.elim (fun n => (t.va ρ z.1 n).1.toAddMonoidHom.comp (ioSym prev sg)) 0) (Sum.elim
    (fun z => (Pi.evalAddMonoidHom _ z.2).comp ((AddMonoidHom.snd _ _).comp (ioDif prev sg z.1)))
    fun c => ((t.a ρ c).1.restrictScalars NodeRounds.F2 + ∑ φ, t.ub c φ • t.γ ρ φ).toAddMonoidHom.comp (ioSym prev sg))
theorem mons3_dep (q : Gm → MvPolynomial Gk K) : ∀ z, (mons3 q).dep z ≤ 3 := by
  rintro (z | z | z); exacts [Nat.zero_le _, Nat.sub_le_of_le_add z.2, le_rfl]
/-- **The program of chained calls under a hash-linear test t**: a row for each capacity word and each condition of t. Its public words are the
constants and gate weights of t. Batched, the circuit reads no record. -/
noncomputable def netProg (bat : Bool) : Prg K (Fin 5 × Yy ⊕ Fin 5 × Yy) It :=
  let r := (Fintype.equivFin (Ca × Cp ⊕ t.Cn)).symm
  Prg.of bat le_rfl (fun _ => thin (mons3 q) (.inr ∘ .inr) (0 : Ca × Cp ⊕ t.Cn → t.Ve → _) 3 (mons3_dep q)) (·.2.2 - 1) (fun _ => rfl)
    (by rintro _ (z | z); exacts [(mons3_dep q _).trans (by decide), Nat.le_succ 3]) (fun ρ => .pi fun z => viewOf (netView prev sg t ρ z))
    (fun ρ => Sum.elim (fun z => z.2.elim (fun n => (t.va ρ z.1 n).2) 0) fun c => c.elim (fun _ => 0) fun c => (t.a ρ c).2)
    (fun _ j => .proj (.inr (r j))) (fun ρ j (z : t.Ve × Gm) => (r j).elim (fun _ => 0) fun c => t.g ρ c z.1 z.2) (fun z => .inl (z.1, .inr (.inr z.2)))
    (3 + bat.toNat) (Nat.add_le_add_left bat.toNat_le 3) fun _ _ => le_rfl
/-- Depth 3 thin, 4 batched. -/
theorem netProg_depth (bat o ρ) : ∀ w, ((netProg prev sg t bat).circ o ρ).dep w ≤ 3 + bat.toNat := by
  rintro ((z | z) | _ | _)
  exacts [(mons3_dep q _).trans (Nat.le_add_right _ _), Nat.le_add_right _ _, le_rfl, Nat.zero_le _]
/-- No vector, no product. -/
theorem netProg_linear [IsEmpty t.Ve] (bat) : IsEmpty (netProg prev sg t bat).Cv := ⟨by rintro (z | z) <;> exact isEmptyElim z.1⟩
include d hp in
/-- Its rows vanish exactly when the calls chain and the test holds. -/
theorem netProg_rows (bat ρ) (v : Fin (Fintype.card Ca) → _) : (netProg prev sg t bat).row ρ (fun m => Seal.up K (k.io (v m))) = 0 ↔
    let e := Fintype.equivFin Ca
    ∃ bl, (∀ x, sg (v (e x)) = (bl x, 0) + (prev x).elim 0 fun y => p (sg (v (e y)))) ∧ E ρ (sym p bl fun x => sg (v (e x))) := by
  let e := Fintype.equivFin Ca
  let r := (Fintype.equivFin (Ca × Cp ⊕ t.Cn)).symm
  let io : Io Ca Yy := fun m => k.io (v m)
  obtain ⟨x, hx, s⟩ : ∃ x, (thin (mons3 q) (.inr ∘ .inr) (0 : Ca × Cp ⊕ t.Cn → t.Ve → _) 3 (mons3_dep q)).val _ = x ∧ Circ.Sat _ _ x :=
    ⟨_, rfl, (Circ.exists_sat _ (LinearMap.pi (fun z => viewOf (netView prev sg t ρ z)) (fun m => Seal.up K (io m)) + Sum.elim (fun z => z.2.elim (fun n => (t.va ρ z.1 n).2) 0)
      fun c => c.elim (fun _ => 0) fun c => (t.a ρ c).2)).choose_spec⟩
  have x1 : ∀ z : t.Ve × Gm, x (.inl (z.1, .inr (.inr z.2))) = MvPolynomial.eval (fun n => (t.va ρ z.1 n).ev (ioSym prev sg io)) (q z.2) := fun z =>
    mons_out d _ (fun y => x (.inl (z.1, y))) (mons3_sat fun y => (s _).trans (congrArg₂ _ ((congrArg₂ _ (viewOf_up _ _) rfl).trans (by
      rcases y with _ | _; exacts [rfl, add_zero _])) (by simp [Circ.rhs, thin, Fintype.sum_prod_type]))) _
  have x2 : ∀ c : Ca × Cp ⊕ t.Cn, x (.inr c) = netView prev sg t ρ (.inr c) io + c.elim (fun _ => 0) fun c => (t.a ρ c).2 := fun c =>
    (s _).trans ((congrArg₂ _ (congrArg₂ _ (viewOf_up _ _) rfl) (by simp [Circ.rhs, thin])).trans (add_zero _))
  have o1 : ∀ y, ioAt sg true y io = p (sg (v (e y))) := fun y => (hp _).symm
  have d1 : ∀ y, ioDif prev sg y io = sg (v (e y)) - (prev y).elim 0 fun y => p (sg (v (e y))) := fun y => by
    simp only [ioDif, ← o1]; cases prev y <;> rfl
  refine Iff.trans (b := ∀ c : Ca × Cp ⊕ t.Cn, x (.inr c) + ∑ z : t.Ve × Gm, (c.elim (fun _ => 0) fun c => t.g ρ c z.1 z.2) * x (.inl (z.1, .inr (.inr z.2))) = 0)
    (by rw [r.surjective.forall, ← hx]; exact funext_iff) ?_
  rw [Sum.forall]
  refine (and_congr (c := ∀ y, (ioDif prev sg y io).2 = 0) (d := E ρ (ioSym prev sg io)) (by simp [x2, netView, funext_iff])
    (Iff.trans (forall_congr' fun c => ?_) (t.iff ρ _))).trans
    ⟨fun ⟨a, b⟩ => ⟨fun y => (ioDif prev sg y io).1, fun y => sub_eq_iff_eq_add.1 ((d1 y).symm.trans (Prod.ext rfl (a y))), ?_⟩, fun ⟨bl, a, b⟩ => ?_⟩
  · simp [x1, x2, netView, Af.ev, Fintype.sum_prod_type, add_right_comm _ (t.a ρ c).2, LinearMap.sum_apply]
  · convert b using 1; funext ⟨y, u, n⟩; cases u; exacts [rfl, congrArg (·.1 n) (o1 y).symm]
  · have a : ∀ y, ioDif prev sg y io = (bl y, 0) := fun y => by rw [d1, sub_eq_iff_eq_add]; exact a y
    refine ⟨fun y => by rw [a], ?_⟩
    convert b using 1; funext ⟨y, u, n⟩; cases u; exacts [congrArg (·.1 n) (a y), congrArg (·.1 n) (o1 y)]
include d hp t in
theorem net_type (bat : Bool) : ∃ (g : Prg K (Fin 5 × Yy ⊕ Fin 5 × Yy) It) (e : Ca ≃ Fin g.C), g.bat = bat ∧ g.s = g.C ∧
    g.nr = Nat.card (Ca × Cp ⊕ t.Cn) ∧ ∀ ρ (v : Fin g.C → _), g.row ρ (fun m => Seal.up K (k.io (v m))) = 0 ↔
      ∃ bl, (∀ x, sg (v (e x)) = (bl x, 0) + (prev x).elim 0 fun y => p (sg (v (e y)))) ∧ E ρ (sym p bl fun x => sg (v (e x))) :=
  ⟨netProg prev sg t bat, Fintype.equivFin Ca, rfl, rfl, Nat.card_eq_fintype_card.symm, netProg_rows d prev p sg hp t bat⟩
theorem chain_exists {rk : Ca → ℕ} (down : ∀ x y, prev x = some y → rk y < rk x) (bl : Ca → Rt → B) :
    ∃ st : Ca → St B K Rt Cp, ∀ x, st x = (bl x, 0) + (prev x).elim 0 fun y => p (st y) :=
  ⟨(measure rk).wf.fix fun x f => (bl x, 0) + (prev x).attach.elim 0 fun y => p (f y.1 (down _ _ y.2)), fun x =>
    ((measure rk).wf.fix_eq _ x).trans (congrArg _ (by generalize down x = z; revert z; cases prev x <;> exact fun _ => rfl))⟩
include d in
/-- **Row equivalence on shared calls**: one site a cell of the table. -/
theorem Tab.Has.type {Sc : Type} [Fintype Sc] {p} {sg : _ ≃+ St B K (Fin 68) (Fin 4)} (hp : ∀ v, p (sg v) = sg (k.perm 3 v))
    {T : Tab B K Gk Gm It Ca Sc} {ub Dom} {Good : It → Bd → Prop} {c : HL (fun j v => MvPolynomial.eval v (q j)) (blocks p) Dom Good}
    (m : T.Has ub c) {κ : Fin 8 → K} (hκ : LinearIndependent B κ) (bat : Bool) :
    ∃ (g : Prg K (Fin 5 × Yy ⊕ Fin 5 × Yy) It) (dec : It → (Fin g.C → Fin 5 × Yy → NodeRounds.F2) → c.X → B), g.bat = bat ∧ g.s = Nat.card Ca ∧
      g.nr = Nat.card Ca * 141 + Nat.card Sc ∧ ∀ ρ, Dom ρ → (∀ v, g.row ρ (fun m => Seal.up K (k.io (v m))) = 0 → Good ρ (c.body ρ (dec ρ v))) ∧
      (m.Exact → ∀ u, Good ρ (c.body ρ u) → ∃ v : Fin _ → _, g.row ρ (fun m => Seal.up K (k.io (v m))) = 0) := by
  obtain ⟨g, e, a, b, n, h⟩ := net_type d T.prev p sg hp (T.hlin _ ub hκ) bat
  refine ⟨g, fun r v x => (sg (v (e (m.pl r x).1)) - (T.prev (m.pl r x).1).elim 0 fun y => p (sg (v (e y)))).1 (m.pl r x).2, a,
    b.trans ((Nat.card_fin _).symm.trans (Nat.card_congr e.symm)), n.trans (by simp; ring), fun r hr => ⟨fun v z => ?_, fun ex u z => ?_⟩⟩
  · obtain ⟨bl, ru, t1, t2⟩ := (h r v).1 z
    simp only [sub_eq_iff_eq_add.2 (ru _)]
    refine (c.iff r _ hr (m.out ru fun z => ?_)).mp (m.rest r _ hr t1 t2)
    rcases x : c.ptok r z with (y | ⟨g, o⟩) | y
    · simp only [Sum.elim_inl, Function.comp, put, m.dat _ _ _ x]; rfl
    · exact (m.hsh _ _ _ _ x).elim (fun y => (t1.lnk _ _ _ y).symm) fun y => y.1 ▸ t1.lx _ _ _ y.2
    · exact t1.cst _ _ _ (m.cst _ _ _ x)
  · obtain ⟨u, ru, rfl⟩ := c.run_exists r u
    obtain ⟨bl, y, f⟩ := ex r u hr ((c.iff r u hr ru).mpr z)
    obtain ⟨st, rs⟩ := chain_exists T.prev p T.down bl
    refine ⟨fun i => sg.symm (st (e.symm i)), (h r _).2 ⟨bl, ?_⟩⟩
    simp only [e.symm_apply_apply, sg.apply_symm_apply]
    refine ⟨rs, f _ (fun _ _ => rfl) (funext fun | .inl x => ?_ | .inr z => (m.out rs y _ _).trans (ru _ _).symm)⟩
    obtain ⟨z, i⟩ := c.located r x
    show bl (m.pl r x).1 (m.pl r x).2 = _
    rw [m.dat _ _ _ i, y, i]; rfl
end LoggedLedger
