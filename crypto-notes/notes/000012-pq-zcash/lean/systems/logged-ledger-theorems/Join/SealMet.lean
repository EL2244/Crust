import Join.SealClosing
import Join.SealThinType
import Join.AllPremisesMet
/-! All premises of sealed_told at once, with a type of tops whose rows ARE Check, and seals that close. -/
open Finset Module Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LoggedLedger.NarrowNodeRig.Tow
open TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car WitnessLedger
variable {B K' K1 K ι : Type} [Field B] [Field K'] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [Algebra B K']
  [Algebra K' K] [IsScalarTower B K' K] [IsScalarTower F2 B K] [Fintype B] [Fintype K'] [Fintype K] [Fintype ι]
  [Field K1] [Algebra B K1] [Algebra K1 K] [IsScalarTower B K1 K] [Fintype K1] [CharP K 2] (T : Tow B K' K ι) (r : NRow)
/-- A top in format that passes Check. -/
def Fine (Γ : Fin 4 → List T.car.Rec → T.N0.Gam)
    (sl : Fin 4 → List T.car.Rec → ℕ → (Fin (63 + 1) → Fin (402 + 1) → K) → T.car.Body) (x : T.car.Rec) : Prop :=
  ∃ b u ys, (T.lay T.p1).Range x ∧ (T.lay T.p1).Shows x u ys b ∧ (T.kitB r Γ sl).sys.Check x b
/-- The thin type of tops: 1,983 calls, under 2^19 rows, the row equivalence both ways. -/
theorem tops (Γ sl) : ∃ (g : Prg K (Fin 5 × ι ⊕ Fin 5 × ι) (List T.car.Rec)) (dec : _ → (Fin g.C → Fin 5 × ι → F2) → T.car.Body),
    g.s = 1983 ∧ g.nr ≤ 2 ^ 19 ∧ ∀ x, (∀ v, g.row [x] (fun m => Seal.up K (T.P.kp.io (v m))) = 0 → (T.kitB r Γ sl).sys.Check x (dec [x] v)) ∧
    (T.Fine r Γ sl x → ∃ v : Fin _ → _, g.row [x] (fun m => Seal.up K (T.P.kp.io (v m))) = 0) := by
  obtain ⟨g, dec, a, b, c⟩ := HL.thin_type (q := (T.NN T.p1).gate) (T.kids T.p1).hl (Kec.flip.trans T.P.sg) T.N0ok.deg T.P.kp_eq
  have e : g.nr = Nat.card (T.kids T.p1).hl.Ca * Nat.card (Fin 4) + Nat.card (T.kids T.p1).hl.test.Cn := b
  have := T.conds T.p1
  rw [T.calls, Nat.card_fin] at e
  refine ⟨g, fun ρ v => dec ρ v ⟨0, one_pos⟩, a.trans (T.calls _), by omega, fun x => ⟨fun v h =>
    T.check_eq T.p1 (Γ' := Γ) (s' := sl) (((c [x] fun _ => rfl).1 v h).1 ⟨0, one_pos⟩).2, fun ⟨b, u, ys, n, s, k⟩ => ?_⟩⟩
  obtain ⟨d, k, -⟩ := (T.ver T.p1).onto rfl n s (T.check_eq T.p1 (Γ := Γ) (s := sl) k)
  exact (c [x] fun _ => rfl).2 (fun y => d y.2) ⟨fun j => by obtain rfl := Fin.fin_one_eq_zero j; exact ⟨n, k⟩, trivial⟩
theorem types {Γ sl} {F : Fmt (T.kitB r Γ sl).sys} {is : F.Is} {P : Par (T.kitB r Γ sl).sys.Hash} (Z : Reads (F.heads is) P) (η : F.Head)
    (c4 : Fintype.card K' = 2 ^ 32) : ∃ Θ : Types K K' K ι (Fin 128) ℕ (List K) Z, Θ.Honest ∧ ∀ l : List T.car.Occ, l.length ≤ 1024 →
    (∀ o ∈ l, T.Fine r Γ sl o.rc) → ∃ x, Θ.Met x ∧ ∀ o ∈ l, ∃ z, Θ.At x (.inr (.inr o)) z := by
  have cK := Nat.card_eq_fintype_card.symm.trans T.cK
  choose Y _ Sg κ b c using fun E : {E // E ∈ Seal.ents} => have h := Seal.ents_hold _ E.2
    built_shuts c4 cK rfl h.last h.shape.2.2.1.2.2 _ h.shape.2.2.2 h.inner
  obtain ⟨g, dec, gs, gn, k⟩ := T.tops r Γ sl
  have at' : ∀ l : List T.car.Occ, ∀ o ∈ l, ∃ i < (l.map fun o => [o.rc]).length, (l.map fun o => [o.rc]).getD i default = [o.rc] :=
    fun l o m => (List.getElem_of_mem m).imp fun i ⟨lt, e⟩ => ⟨by simpa using lt, by simp [lt, e]⟩
  have cι := Nat.card_eq_fintype_card.symm.trans T.cι
  refine ⟨{ Ty := Unit, It := List T.car.Rec, Ex := Unit, pr := fun _ => g, ord := fun _ => default, p := T.P.kp, ι := .refl _
            em := .of (emb (by simp [cι])) _ _ (fun _ => rfl) fun _ => rfl, sb := emb (by simp [cι]), jb := emb (by simp), e := T.βK
            es := T.βK.traceDual, dual := fun j j' => by rw [T.βK.trace_traceDual_mul]; try simp [eq_comm]
            cards := ⟨c4, cK⟩, Y := Y, Sg := Sg, built := b, κ := κ
            key := Sum.elim (fun _ => []) (Sum.elim (fun _ => []) fun o => [o.rc]), kind := fun _ y => ∃ o, y = .inr (.inr o)
            dec := fun _ ρ v => (dec ρ v, T.b0, η)
            eq := by rintro _ _ v ⟨o, rfl⟩ h; exact (k o.rc).1 v h },
    fun E => c E 0, fun l le h => ⟨(⟨[((), l.map fun o => [o.rc])], fun a => ?_, ?_⟩, ()), fun a i lt => ?_, fun o m => ?_⟩⟩
  · obtain rfl := Fin.fin_one_eq_zero a
    have a := (Nat.clog_le_iff_le_pow one_lt_two).2 gn
    have b : Nat.clog 2 (l.map fun o => [o.rc]).length ≤ 10 := (Nat.clog_le_iff_le_pow one_lt_two).2 (by simpa)
    show Nat.clog 2 g.nr + Nat.clog 2 1 + Nat.clog 2 (l.map fun o => [o.rc]).length ≤ 32
    rw [Nat.clog_one_right]; omega
  · exact (Fin.sum_univ_one _).trans_le ((Nat.mul_le_mul ((List.length_map _).trans_le le) gs.le).trans (by decide))
  · obtain ⟨_ | _, a⟩ := a
    swap; · simp at a
    have lt : i < l.length := lt.trans_eq (List.length_map _)
    have e : (l.map fun o => [o.rc]).getD i default = [l[i].rc] := by simp [lt]
    show ∃ v : Fin g.C → _, g.row ((l.map fun o => [o.rc]).getD i default) _ = 0
    rw [e]
    exact (k _).2 (h _ (List.getElem_mem lt))
  · exact (at' l o m).elim fun i x => ⟨(⟨0, one_pos⟩, i), x.1, ⟨o, rfl⟩, x.2⟩
/-- Every premise of sealed_told at once, at every row with nodes, for answers of any length m: the four-slot node over itself,
an idle program, a seal for tops. From some m on, any 1,024 tops in format that pass Check (none, too) get a seal that the seal test accepts. -/
theorem seal_met (row : r ∈ srows) (K0 : r.K ≠ 0) (c4 : Fintype.card K' = 2 ^ 32) (c1 : Fintype.card K1 = 2 ^ 64) :
    ∃ Γ sl, ∃ (F : Fmt (T.kitB r Γ sl).sys) (is : F.Is) (P : WitnessLedger.Par _) (G : ℕ → Spec _) (Y : ∀ m, Told is P (G m)) (Wd : _)
      (Θ : ∀ m, Closer K' K K ι (Fin 128) (Y m).toReads (G m) K),
      (T.kitB r Γ sl).Built K' K1 (T.bytes T.p1) r T.wt (fun _ => False) ∧ (T.kitB r Γ sl).Widths (F.heads is) r (r.W r.cm) Wd ∧
      (∀ m n : ℕ, let X := ((Y m).bare.reading (Θ m).seals (Θ m).call).game
        (Y m).Fd ≤ 8 * n ∧ X.ledgerGame.use.Hyp (Y m).Q n 1 (r.W r.cm) Wd ∧ X.M.law.P X.ledgerGame.ShortCol ≤ 0) ∧
      ∀ l : List T.car.Occ, l.length ≤ 1024 → (∀ o ∈ l, T.Fine r Γ sl o.rc) → ∀ᶠ m in .atTop, ∃ x H, (Θ m).Takes x H ∧
        ∀ o ∈ l, (Θ m).seals.V9 (some ∘ H) (.inr (.inr o)) := by
  have k := (srows_sealed r row).holds
  obtain ⟨Γ, sl, b⟩ := T.built (K1 := K1) r k K0 c4 c1
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat T.Cl0
  let e : T.Cl0 ↪ List B := ⟨fun c => List.replicate (f c) 0, fun _ _ h => hf (by simpa using congrArg List.length h)⟩
  let sd : (T.par e).Sd := ⟨0, 0, 0, 0, (), [], [], []⟩
  let Z := T.reads' r Γ sl e ⟨⟨sd, 0, 0, (), 0, 0, []⟩, 0, []⟩
      ⟨0, (), (), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, fun _ => ⟨false, (), (), (), (), 0, 0, 0, (), [], fun _ => ⟨0, 0, 0, 0, []⟩⟩, ⟨0, 0, 0, false, (), 0, [], ()⟩⟩
  let η : (T.fm r Γ sl).Head := (none, ((), (), (), []), 0, [])
  obtain ⟨Θ, hon, cl⟩ := T.types r Z η c4
  let G0 := @Spec.std (T.kitB r Γ sl).sys (inferInstanceAs (Fintype Unit)) (.plain _) Unit none
  have ap : ∀ id b l, Z.typed id b l → ¬ Z.appr id := fun _ _ _ h => h.elim
  let d : T.car.Rec × _ := (⟨(), default, fun _ => ⟨(0, 0, 0), 0, default, default⟩, 0⟩, η)
  let j : (T.par e).Job := ⟨⟨0, 0, 0, 0, (), [], 0, ⟨0, 0, fun _ => (), 0, 0, fun _ => none⟩, fun _ => (), 0, 0, 0, 0, 0, 0, fun _ => none, 0, 0,
    fun _ => none⟩, 0, 0, [], [], [], fun _ _ => (), fun _ => (), fun _ => ()⟩
  refine ⟨Γ, sl, _, T.fm_is r Γ sl, T.par e, Θ.wide (T.b0, T.b0, η) G0, fun m => idle Z ap d j _,
    _, Θ.closer _ G0, b, T.widths r Γ sl k, fun m n => ?_, fun l le h => ?_⟩
  · exact (idle_ok Z ap d j (Θ.wide (T.b0, T.b0, η) G0 m) n (lt_of_lt_of_le (by have := k.wb.1; positivity) k.wb.2.2.2.2.2.2.1) (k.W0 _) fun _ => k.W0 _).imp_right
      (.imp_right And.left)
  · obtain ⟨x, met, a⟩ := cl l le h
    refine (Θ.closer_closes (T.b0, T.b0, η) G0 x hon met).mono fun m c => ?_
    obtain ⟨H, u⟩ := lucky (Θ.wide (T.b0, T.b0, η) G0 m).μ
    exact ⟨x, H, c H u, fun o y => (a o y).elim ((c H u).2 _)⟩
end LoggedLedger.NarrowNodeRig.Tow
