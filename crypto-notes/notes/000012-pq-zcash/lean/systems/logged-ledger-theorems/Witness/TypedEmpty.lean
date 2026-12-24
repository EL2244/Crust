import Join.CellTypesExist
/-! Why the statements on item types name their programs. `Typed`, which instances use, leaves program and decoder existential. It then holds of a
program with no call, whose one public word decides whether passing data exist, and whose decoder picks them by choice. No type of `Cut` has that program. -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace LoggedLedger.Witness
open TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car WitnessLedger WitnessLedger.Par WitnessLedger.Real
variable {K : Type} [Field K] [Fintype K] [Algebra F2 K]
/-- No call, no product; every row is 0 or 1 as q holds of the record. -/
noncomputable def oracleProg {N It : Type} (bat : Bool) (s n : ℕ) (q : It → Prop) : Prg K N It where
  bat := bat; C := 0; s := s; nr := n; le := Nat.zero_le _
  Wi := Unit
  Cv := Empty
  row ρ _ _ := if q ρ then 0 else 1
  circ _ _ := ⟨0, 0, 0, 0, Empty.elim, Empty.elim, 0, fun _ _ h => absurd rfl h, fun _ c => c.elim⟩
  cd := Empty.elim
  cd_eq _ _ := rfl
  top _ _ _ := Nat.zero_le _
  view _ := 0
  pub o ρ _ := ∑ j, o j * if q ρ then 0 else 1
  φ _ _ := LinearMap.proj ()
  weigh o ρ io x h := (h ()).trans (by simp [Seal.Circ.rhs])
variable {Yy : Type} [Fintype Yy] [DecidableEq Yy] (k : Seal.Kp Yy) {S : CompiledLine.Sys} {F : Fmt S} {is : F.Is} {P : Par S.Hash}
  (Z : Reads (F.heads is) P)
/-- Typed says only that items in Fit have passing data. It reads neither the permutation, nor the mode, nor the sizes. -/
theorem typed_iff (d0 : Data F) (bat : Bool) (kind Fit : Shown S → Prop) (s : ℕ) {n : ℕ} (n0 : 0 < n) :
    Typed K k Z bat kind Fit s n ↔ ∀ y, kind y → Fit y → ∃ β, ∀ y', kind y' → recs y' = recs y → Z.Passes (y'.fill β) := by
  refine ⟨fun ⟨g, dec, _, _, _, h⟩ y a f => ((h y a).2 f).elim fun v e => ⟨dec (recs y) v, fun y' a' r => ?_⟩, fun h => ?_⟩
  · rw [← r] at e ⊢; exact (h y' a').1 v e
  let q : List S.Rec → Prop := fun l => ∃ β, ∀ y', kind y' → recs y' = l → Z.Passes (y'.fill β)
  refine ⟨oracleProg bat s n q, fun l _ => if x : q l then x.choose else d0, rfl, rfl, rfl, fun y a => ⟨fun v e => ?_, fun f => ⟨default, ?_⟩⟩⟩
  · have x : q (recs y) := by_contra fun x => one_ne_zero ((if_neg x).symm.trans (congrFun e ⟨0, n0⟩))
    simp only [dif_pos x]; exact x.choose_spec y a rfl
  · exact funext fun _ => if_pos (h y a f)
/-- The conclusion of tops_typed, with no table, no gates, no permutation and no layout hypothesis. -/
theorem tops_free (d0 : Data F) (bat : Bool) (id : S.Ty) (A : S.Occ → S.Body → Prop) (s : ℕ) {n : ℕ} (n0 : 0 < n) :
    Typed K k Z bat (fun y => ∃ o, y = .inr (.inr o) ∧ o.rc.id = id) (fun y => ∀ o, y = .inr (.inr o) → ∃ b, A o b ∧ S.Check o.rc b) s n :=
  (typed_iff k Z d0 bat _ _ s n0).2 (by
    rintro _ ⟨o, rfl, -⟩ f
    obtain ⟨b, -, c⟩ := f o rfl
    refine ⟨(b, d0.2), ?_⟩
    rintro _ ⟨o', rfl, -⟩ r
    have : o'.rc = o.rc := (List.cons.inj r).1
    show S.Check o'.rc b
    rwa [this])
/-- The conclusion of heads_typed, with no name test, no calls and no permutation. -/
theorem heads_free (d0 : Data F) (bat : Bool) (id : S.Ty) (A : S.Rec → S.Body → Prop) (s : ℕ) {n : ℕ} (n0 : 0 < n) :
    Typed K k Z bat (fun y => ∃ r, y = .inr (.inl r) ∧ r.id = id)
      (fun y => ∀ r, y = .inr (.inl r) → ∃ b, A r b ∧ S.Check r b ∧ Z.Ties r (F.hd r.id b.y b.rt)) s n :=
  (typed_iff k Z d0 bat _ _ s n0).2 (by
    rintro _ ⟨r, rfl, -⟩ f
    obtain ⟨b, -, c, t⟩ := f r rfl
    refine ⟨(d0.1, d0.2.1, F.hd r.id b.y b.rt), ?_⟩
    rintro _ ⟨r', rfl, -⟩ e
    obtain rfl : r' = r := (List.cons.inj e).1
    exact ⟨F.honest_head is c, t⟩)
/-- A seal with no round and error 0: V9 decides whether passing data exist, and the reader ignores the log. kappa_in_game holds of it. -/
noncomputable def emptySeal {A Pos Col Str : Type} [Fintype A] [Inhabited Col] (V : Wires A Pos Col Str) (d0 : Data F) : Seals Z A 0 where
  Pos := Pos; Col := Col; Str := Str; O := Unit; V := V
  π := .done ()
  fmt := ()
  has _ y := ∃ β, Z.Passes (y.fill β)
  rd _ _ y := if x : ∃ β, Z.Passes (y.fill β) then x.choose else d0
  safe := fun y x => by simp only [dif_pos x]; exact x.choose_spec
section
variable {B Rc Dt : Type} [Field B] [Algebra F2 B] [Algebra B K] [IsScalarTower F2 B K] [Inhabited Rc]
  {p : St B K (Fin 68) (Fin 4) → St B K (Fin 68) (Fin 4)} {n : Net B Rc Dt} {sg} (l : n.Laid p sg k)
/-- A program that holds a net's calls is not the program with no call. -/
theorem oracle_fails [Nonempty n.Ca] (bat s m q) : l.g ≠ oracleProg bat s m q := fun e =>
  (l.cell (Classical.arbitrary _)).2.not_ge ((congrArg Prg.C e).trans_le (Nat.zero_le _))
/-- Nor can it skip the capacity of a first call: on its records the rows refuse such inputs. -/
theorem capacity_pinned {x ρ v} (o : l.on ρ) (first : n.prev x = none) (h : (sg (v (l.cell x))).2 ≠ 0) : ¬ l.Meets ρ v := fun m =>
  (l.rows ρ v o m).elim fun _ r => h (by have := r.1 x; rw [first] at this; simpa using congrArg Prod.snd this)
end
end LoggedLedger.Witness
