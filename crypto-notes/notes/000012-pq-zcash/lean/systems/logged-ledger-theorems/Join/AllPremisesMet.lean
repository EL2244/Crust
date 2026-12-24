import Join.ClosedNodeType
import Join.KitConsistent
import Join.SpecifiedCallPrograms
/-! All premises at once (carried to the specified call bound). -/
open Finset Polynomial Classical Module
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LoggedLedger
open TapeTheorems TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car WitnessLedger WitnessLedger.Par
variable {S : Sys} {F : Fmt S} {is : F.Is} {P : Par S.Hash} (Z : Reads (F.heads is) P) (ap : ∀ id b l, Z.typed id b l → ¬ Z.appr id)
  (d0 : S.Rec × F.Head) (j : Job P)
theorem unsolved {B : Heads S} {M : Main S} (U : Use B M) (br : ∀ H ws, U.brk H ws = []) (x) : M.space.PP (Space.Ev U.Solved) ≤ x := by
  rw [show Space.Ev U.Solved = ∅ from Set.eq_empty_of_forall_notMem fun _ h =>
    h.exists.elim fun _ h => found_iff.mp h.2 (by rw [br]; nofun), MeasureTheory.measure_empty]
  exact zero_le
theorem unsolved' {B : Heads S} {M : Main S} (Y : LedgerGame B M P) (v : ∀ H, Y.view H = ⟨0, [], [], [], [], []⟩) (x) :
    M.space.PP (Space.Ev Y.use.Solved) ≤ x := unsolved Y.use (fun H ws => by
  show Y.brk H ws = []
  unfold LedgerGame.brk; generalize Y.rings H _ ws = u; rw [v]; rfl) x
def Short.plain (S : Sys) : Short S := ⟨id, fun _ => True, fun _ => [], fun _ => [], nofun, fun _ _ _ _ h _ => h⟩
noncomputable def idle (G : Spec S) : Told is P G where
  toReads := Z
  p := .done ⟨[], [], [], [], [], j, fun _ => False, [], False⟩
  Q := 0
  Fd := 0
  δ := 0
  d0 := d0
  apart := ap
  costs := trivial
theorem idle_ok (G : Spec S) (n : ℕ) {Ws : ℝ} {Wd} (w0 : 0 < S.wb) (w1 : 0 < Ws) (w2 : ∀ k, 0 < Wd k) : let X := (idle Z ap d0 j G).bare
    X.Fd ≤ 8 * n ∧ X.game.ledgerGame.use.Hyp X.Q n 1 Ws Wd ∧ X.game.M.law.P X.game.ledgerGame.ShortCol ≤ 0 ∧
    X.game.M.law.P X.game.Misread ≤ 0 := by
  intro X
  have tp : ∀ H o p, ¬ Placed (X.game.M.tops H) o p := fun H o p h => by
    induction h with
    | top m => exact nomatch m
    | kid _ _ _ ih => exact ih
  have ne : ∀ H, X.game.M.Need H = ∅ := fun H => eq_empty_of_forall_notMem fun a h => tp H _ _ (X.game.M.need_ok H a h).2.1
  have nf : ∀ {A C : Type} (g : A → C), ¬ Found g [] := fun g h => found_iff.mp h nofun
  refine ⟨Nat.zero_le _, ⟨X.game.run.budget, Nat.zero_le _, fun s => s.elim, fun H => by simp [ne], by simpa using w0, w1, w2, fun _ => ?_, ?_, fun k => ?_, ?_⟩,
    (Law.P_mono _ fun H h => nf _ h).trans (Law.P_false _).le, (Law.P_mono _ fun H ⟨_, h, _⟩ => nomatch h).trans (Law.P_false _).le⟩
  · simp only [ne, sum_empty]; simp [Space.MeanU]
  · simp only [ne, sum_empty]; simp [Space.MeanU]
  · refine (Law.P_mono _ ?_).trans ((Law.P_false _).trans_le ?_)
    · rintro _ ⟨_, _, (⟨_, h, -⟩ | h | ⟨_, h, -⟩) | h, -⟩
      exacts [tp _ _ _ (.top h), (nomatch h), by simp [ne] at h, (nomatch h)]
    simp only [ne, sum_empty, Law.E_const]
    have := w2 k
    positivity
  · exact unsolved' X.game.ledgerGame (fun _ => rfl) _
end LoggedLedger
deriving instance Countable for WitnessLedger.Call
namespace LoggedLedger.NarrowNodeRig
open TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car
variable {B K' K1 K ι : Type} [Field B] [Field K'] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [Algebra B K']
  [Algebra K' K] [IsScalarTower B K' K] [IsScalarTower F2 B K] [Fintype B] [Fintype K'] [Fintype K] [Fintype ι]
  [Field K1] [Algebra B K1] [Algebra K1 K] [IsScalarTower B K1 K] [Fintype K1]
namespace Tow
variable (T : Tow B K' K ι) (r : NRow)
noncomputable def wt (_ : Unit) (hd : T.car.Hd) (c : Fin 4) : ℝ := if (hd c).2 then 9 else 0
noncomputable def ps (hd : T.car.Hd) (c : Fin 4) : ℝ := if (hd c).2 then r.a * max 0 (min (T.wt () hd c - 1) (32 / 33 * T.wt () hd c)) else 0
noncomputable def zz (n : ℕ) : Fin n → K := if h : n ≤ 2 ^ 128 then T.pts n h else 0
theorem zz_inj {n} (h : n ≤ 2 ^ 128) : Function.Injective (T.zz n) := by rw [zz, dif_pos h]; exact (T.pts n h).injective
noncomputable abbrev kitB (Γ : Fin 4 → List T.car.Rec → T.N0.Gam)
    (sl : Fin 4 → List T.car.Rec → ℕ → (Fin (63 + 1) → Fin (402 + 1) → K) → T.car.Body) : Kit T.car :=
  { T.kit T.p1 Γ sl with
    rl := fun _ _ _ => ⟨0, 0, r.dN.x1 * (63 + 1), r.dN.x2 * (402 + 1), r.dN.x3 * ((63 + 1) * (402 + 1)), 0, 0, 0, T.zz _, T.zz _, T.zz _⟩
    sh := fun _ _ _ => (r.dN.s1, r.dN.s2, r.dN.s3)
    kind := fun _ => .inr ((T.node T.p1 Γ).nd T.law four.ε)
    rule := fun _ hd c L => (hd c).2 = true ∧ L.length = 1 ∧ (L.map fun x => ∑ c', T.wt () x.hd c').sum ≤ 8
    b := fun _ => four.b
    ε := fun _ => four.ε
    α := fun _ hd c => (r.a * T.wt () hd c - T.ps r hd c) / (1 + T.ps r hd c)
    Ψ := fun _ => T.ps r
    wb := r.wb
    W := r.W 64 }
theorem nl (Γ sl id) : ¬ (T.kitB r Γ sl).leaf id := by simp [Kit.leaf]
theorem pair_inj (t) : Function.Injective (T.pair t) := fun x y e => by
  have a := List.append_cancel_right e
  have b := List.append_inj a (by simp)
  exact Prod.ext (List.ofFn_injective b.1) (List.ofFn_injective b.2)
theorem th : 2 ^ 128 ≤ #T.N0.Th + 2 ^ 64 := by
  have e : K ≃ₐ[F2] KitInstances.K := by
    have : CharP K 2 := charP_of_injective_algebraMap (algebraMap F2 K).injective 2
    exact FiniteField.algEquivOfCardEq 2 ((Nat.card_eq_fintype_card.symm.trans T.cK).trans KitInstances.cK.symm)
  refine KitInstances.th.trans (Nat.add_le_add_right (card_le_card_of_injOn e.symm (fun θ h => ?_) e.symm.injective.injOn) _)
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  rw [minpoly.algEquiv_eq, e.toLinearEquiv.finrank_eq]
  exact (mem_filter.mp h).2
/-- Built holds for a kit whose one type is the four-slot node over itself. -/
theorem built (k : r.Holds) (K0 : r.K ≠ 0) (c4 : Fintype.card K' = 2 ^ 32) (c1 : Fintype.card K1 = 2 ^ 64) :
    ∃ Γ sl, (T.kitB r Γ sl).Built K' K1 (T.bytes T.p1) r T.wt fun _ => False := by
  obtain ⟨Γ, sl, h⟩ := T.closes
  obtain ⟨-, ⟨x1, x2, x3⟩, -⟩ := k.rd.2
  refine ⟨Γ, sl, ⟨Nat.card_eq_fintype_card.symm.trans T.cB, c4, c1, Nat.card_eq_fintype_card.symm.trans T.cK⟩,
    fun id => .inr (.inr (.inl ⟨T.node T.p1 Γ, ⟨rfl, fun _ _ => rfl, fun _ => Fin.is_lt _, ⟨rfl, rfl, le_rfl, by simp [four]⟩,
      fun hd c hc => h.laid hd c hc⟩, rfl, ⟨T.packok, ⟨rfl, rfl, rfl, rfl⟩, ⟨le_rfl, le_rfl, le_rfl, le_rfl, by simp, by simp, by simp, T.th⟩, ?_⟩,
      h.ok.z, h.ok.pk, h.ok.coins⟩)),
    ⟨fun _ x y e => Prod.ext rfl (List.append_cancel_right e), fun _ _ => T.pair_inj _, fun _ _ => id, fun _ _ _ => id⟩, by simp,
    ⟨k.wb.1, by norm_num, by norm_num, fun _ _ _ => by unfold wt; positivity, fun _ hd c => ?_, fun _ _ _ => rfl, fun _ hd c L x => ?_,
      fun _ hd c _ _ => by unfold wt; split_ifs <;> norm_num, k.wb.2.2.2.2.2.2.1⟩, fun _ hd _ _ => ⟨?_, fun s _ => .inr ?_⟩,
    fun _ hd s => ⟨?_, T.zz_inj (by omega), T.zz_inj (by omega), T.zz_inj (by omega)⟩, fun _ _ => k.K.resolve_left K0, rfl, le_rfl, one_pos⟩
  · show ((5367 : ℝ) / 65536) ^ 32 ≤ (1 + 1 / 2 ^ 10) * (((5367 : ℕ) : ℝ) / 65536) ^ 32
    norm_num
  · show T.ps r hd c = _
    cases e : (hd c).2 <;> simp [ps, Kit.Low, Kit.leaf, e]
  · obtain ⟨a, b, d⟩ := x
    refine ⟨by simp [wt, a], ?_, ?_⟩
    · show _ = cond (hd c).2 [()] []
      rw [a]; obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp b; rfl
    · simp only [if_neg (T.nl r Γ sl _)]
      exact d.trans (by simp only [wt, a, if_true]; norm_num)
  · refine (sum_le_card_nsmul _ _ 9 fun c _ => by unfold wt; split_ifs <;> norm_num).trans (by simp; norm_num)
  · cases e : (hd s).2
    · exact .inl ⟨by simp [e], by simp [wt, e]⟩
    · exact .inr ⟨(), by simp [e], T.nl r Γ sl _, by simp [wt, e]⟩
  · rw [if_neg fun ⟨j, _, l⟩ => T.nl r Γ sl j l]; exact ⟨rfl, rfl, rfl, rfl⟩
section
open WitnessLedger WitnessLedger.Par
variable (Γ : Fin 4 → List T.car.Rec → T.N0.Gam) (sl : Fin 4 → List T.car.Rec → ℕ → (Fin (63 + 1) → Fin (402 + 1) → K) → T.car.Body)
theorem pl_inj : Function.Injective fun m : T.Ms => (m.1, m.2.1, m.2.2.map (·, ())) := fun a b e => by
  simp only [Prod.mk.injEq] at e
  exact Prod.ext e.1 (Prod.ext e.2.1 (List.map_injective_iff.2 (fun _ _ x => (Prod.mk.inj x).1) e.2.2))
noncomputable def fm : Fmt (T.kitB r Γ sl).sys where
  Cut := Hv T.Z; Kd := Unit; Out := Unit; Inn := Unit; Key := Unit; Core := List B; Rw := Unit × List B; Text := List B; Mw := List B; Nu := Unit
  cls _ := ()
  cut _ := id
  nd _ _ k z := T.pair (10 + k) z.1
  nd_inj _ _ _ _ _ e := Prod.ext (T.pair_inj _ e) rfl
  pt _ := ((), (), none)
  pt_inj _ _ _ := rfl
  rt m := ((), m.1, m.2.1, m.2.2.map (·, ()))
  rt_inj _ _ e := T.pl_inj (Prod.mk.inj e).2
  msg m := (m.1, m.2.1, m.2.2.map (·, ()))
  msg_inj := T.pl_inj
  f0 _ _ := True
  fR _ _ := True
  fM _ _ _ := True
  R _ := id
  Rc _ _ := []
  R_bd _ := bd_inj _ _ fun _ _ _ _ => id
  Mh _ _ := id
  Mc _ _ _ := []
  M_bd _ _ := bd_inj _ _ fun _ _ _ _ => id
  e0 _ _ x := x.2.2.2 ++ List.ofFn (T.tag 0)
  e0_inj _ _ _ _ _ _ e := Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (List.append_cancel_right e)))
  e1 _ τ m := m ++ List.ofFn (T.tag (round τ + 1))
  e1_inj _ _ _ _ _ q e := List.append_cancel_right (q ▸ e)
  dig _ _ := id
theorem tr (ys : List (Hv T.Z)) : ∀ k s j, rise (fun k x => T.Z.H (T.pair (10 + k) x)) k (T.Z.H s) j ys =
    T.Z.H (top T.Z.H (fun k (z : (Hv T.Z × Hv T.Z) × Unit) => T.pair (10 + k) z.1) k s j (ys.map (·, ()))) := by
  induction ys with
  | nil => exact fun _ _ _ => rfl
  | cons y ys ih => exact fun k s j => ih _ _ _
theorem fm_is : (T.fm r Γ sl).Is := fun x b c i _ => by
  cases i
  · exact ⟨⟨(if_neg (T.nl r Γ sl _)).symm, trivial, Prod.ext (T.tr _ _ _ _) (Prod.ext (List.length_map _).symm rfl)⟩, trivial⟩
  · exact ⟨trivial, Prod.ext (T.tr _ _ _ _) (Prod.ext (List.length_map _).symm rfl)⟩
abbrev Cl0 := Call (Hv T.Z) Unit Unit Unit Unit Unit Unit
noncomputable def par (e : T.Cl0 ↪ List B) : Par (Hv T.Z) where
  K := Unit; Cm := Unit; Yt := Unit; Pc := Unit; Id := Unit; Rest := Unit; Ent := Unit; Hn := Unit
  h c := T.Z.H (e c)
  cut _ := (); c32 _ := (); fmt _ := 1; top := 2; fmt_pos _ := one_pos; fmt_lt _ := one_lt_two; xor _ _ := (); k0 := (); Lk _ _ := (); Fk _ := ()
  E := 1; γ := 0; Λ := 1; dE := 0; dT := 0; dP := 0; dF := 0; room := 0; mat := 0
  E_pos := one_pos; lag := le_rfl; fitT := le_rfl; fitP := one_pos
  zero := 0; leaf _ _ := 1; X := 1; X_ge := le_rfl
  leaf_inj _ _ _ _ a b _ := ⟨rfl, by omega⟩
  leaf_ne _ _ := one_ne_zero
  tins _ := []; cap _ _ := none; ok _ _ _ _ _ := true
noncomputable def reads' (e : T.Cl0 ↪ List B) (x : (T.par e).Stmt) (w : (T.par e).Wit) : Reads ((T.fm r Γ sl).heads (T.fm_is r Γ sl)) (T.par e) where
  enc := e
  G := ⟨fun _ => True, fun _ => True, fun _ => True, fun _ _ _ _ => trivial, by show 2 < _; norm_num, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, by show 0 < _; norm_num⟩
  enc_inj _ _ _ _ h := e.injective h
  h_eq _ _ := rfl
  stm _ := x
  no _ _ := 0
  port _ := ⟨0, 0, 0, 0⟩
  pc _ := ()
  wit _ := w
  w0 := ()
  typed _ _ _ := False
  rows _ _ _ _ _ _ _ _ _ _ h := h.elim
  appr _ := False
  msg _ := ()
  appr_leaf _ h := h.elim
  arows _ _ _ _ h := h.elim
  phi _ _ _ _ _ _ _ _ := rfl
theorem widths (k : r.Holds) : (T.kitB r Γ sl).Widths ((T.fm r Γ sl).heads (T.fm_is r Γ sl)) r (r.W r.cm) (fun _ => r.W 64) :=
  ⟨le_rfl, fun _ => (if_neg (T.nl r Γ sl _)).le, fun _ _ _ _ => rfl, fun _ => k.W0 _,
    (Fintype.sum_unique (ι := Unit) _).trans_le (le_add_of_nonneg_left (by have := k.W0 r.dg; positivity))⟩
end
/-- Every premise of the specified call bound at once, on the specified calls, at every row with nodes: the four-slot node over itself, an idle program. -/
theorem all_met (row : r ∈ nrows) (K0 : r.K ≠ 0) (c4 : Fintype.card K' = 2 ^ 32) (c1 : Fintype.card K1 = 2 ^ 64) :
    ∃ (R : Kit T.car) (F : Fmt R.sys) (is : F.Is) (P : WitnessLedger.Par R.sys.Hash) (G : Spec R.sys) (Y : Told is P G) (Wd : _), let X := Y.bare
      R.Built K' K1 (T.bytes T.p1) r T.wt (fun _ => False) ∧ R.Widths (F.heads is) r (r.W r.cm) Wd ∧ ∀ n : ℕ,
      X.Fd ≤ 8 * n ∧ X.game.ledgerGame.use.Hyp X.Q n 1 (r.W r.cm) Wd ∧ X.game.M.law.P X.game.ledgerGame.ShortCol ≤ 0 ∧
      X.game.M.law.P X.game.Misread ≤ 0 := by
  have k := nrows_hold r row
  obtain ⟨Γ, sl, b⟩ := T.built (K1 := K1) r k K0 c4 c1
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat T.Cl0
  let e : T.Cl0 ↪ List B := ⟨fun c => List.replicate (f c) 0, fun _ _ h => hf (by simpa using congrArg List.length h)⟩
  let sd : (T.par e).Sd := ⟨0, 0, 0, 0, (), [], [], []⟩
  exact ⟨_, _, T.fm_is r Γ sl, T.par e, @Spec.std _ (inferInstanceAs (Fintype Unit)) (.plain _) Unit none, idle (T.reads' r Γ sl e ⟨⟨sd, 0, 0, (), 0, 0, []⟩, 0, []⟩
      ⟨0, (), (), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, fun _ => ⟨false, (), (), (), (), 0, 0, 0, (), [], fun _ => ⟨0, 0, 0, 0, []⟩⟩, ⟨0, 0, 0, false, (), 0, [], ()⟩⟩)
      (fun _ _ _ h => h.elim) (⟨(), default, fun _ => ⟨(0, 0, 0), 0, default, default⟩, 0⟩, none, ((), (), (), []), 0, [])
      ⟨⟨0, 0, 0, 0, (), [], 0, ⟨0, 0, fun _ => (), 0, 0, fun _ => none⟩, fun _ => (), 0, 0, 0, 0, 0, 0, fun _ => none, 0, 0, fun _ => none⟩, 0, 0, [], [], [], fun _ _ => (), fun _ => (), fun _ => ()⟩ _,
    _, b, T.widths r Γ sl k, fun n => idle_ok _ _ _ _ _ n (lt_of_lt_of_le (by have := k.wb.1; positivity) k.wb.2.2.2.2.2.2.1) (k.W0 _) fun _ => k.W0 _⟩
end Tow
end LoggedLedger.NarrowNodeRig
