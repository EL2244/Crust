import Join.SingleSlotSixRounds
import Join.ApprovalHashLinear
import Join.ShapeFits
/-! One co and one U for all lists: every list that is padded to the counts of a frame has a slot on it. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace LoggedLedger
open TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car
section
variable {B K Gk Gm Rc V : Type} [Field B] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [IsScalarTower F2 B K]
  [Fintype Gm] {ga : Gm → (Gk → K) → K}
/-- Each form on bits stands, with weight 1, in one condition of its own. -/
def Own {Cn Bf : Type} (u : Cn → Bf → K) : Prop := ∃ m : Bf ↪ Cn, ∀ e φ, u e φ = if e = m φ then 1 else 0
theorem own_none {Cn : Type} (u : Cn → Empty → K) : Own u := ⟨.ofIsEmpty, fun _ φ => φ.elim⟩
theorem own_one {Cn : Type} {u : Cn → Unit → K} (c : Cn) (h : ∀ e, u e () = if e = c then 1 else 0) : Own u :=
  ⟨⟨fun _ => c, fun _ _ _ => rfl⟩, fun e _ => h e⟩
theorem own_bool : Own fun (b : Bool) (_ : Unit) => (cond b 1 0 : K) := own_one true (by simp)
theorem Own.and {P Q : Rc → (V → B) → Prop} {t : HLin ga P} {u : HLin ga Q} : Own t.ub → Own u.ub → Own (t.and u).ub :=
  fun ⟨m, a⟩ ⟨n, b⟩ => ⟨m.sumMap n, by
    rintro (e | e) (φ | φ)
    exacts [(a e φ).trans (if_congr Sum.inl_injective.eq_iff.symm rfl rfl), (if_neg Sum.inl_ne_inr).symm,
      (if_neg Sum.inr_ne_inl).symm, (b e φ).trans (if_congr Sum.inr_injective.eq_iff.symm rfl rfl)]⟩
theorem own_all {ι : Type} [Fintype ι] {P : ι → Rc → (V → B) → Prop} {t : ∀ i, HLin ga (P i)} (h : ∀ i, Own (t i).ub) :
    Own (HLin.all t).ub := by
  choose m a using h
  refine ⟨(Function.Embedding.refl ι).sigmaMap m, fun ⟨i, e⟩ ⟨j, φ⟩ => ?_⟩
  by_cases c : j = i
  · subst c
    exact (congrFun (Pi.single_eq_same (M := fun i => (t i).Bf → K) _ _) φ).trans ((a _ e φ).trans
      (if_congr (sigma_mk_injective (β := fun i => (t i).Cn)).eq_iff.symm rfl rfl))
  · exact (congrFun (Pi.single_eq_of_ne (M := fun i => (t i).Bf → K) c _) φ).trans (if_neg fun x => c (congrArg Sigma.fst x).symm).symm
variable {Cp J I A1 A2 T2 E σ Q : Type} [Fintype B] [Fintype K] [Fintype Cp] [Fintype J] [Fintype I] [Fintype A1] [Fintype A2]
  [Fintype T2] [Fintype E] {S : CompiledLine.Sys} {Z : Sponge B K Cp} {Y : Bytes S Z} {N : NodeRounds.Sys F2 B K J I A1 A2 T2 E σ Q} {ts Φ}
  (k : Kids Y N ts Φ)
theorem Kids.owns (h : ∀ j, Own (k.ver j).t.ub) : Own k.hl.test.ub :=
  (own_none _).and (Own.and (Own.and (own_all fun j => (own_none _).and ((own_none _).and ((own_none _).and (h j)))) (own_none _))
    ⟨.refl _, fun e φ => by simp [Pi.single_apply, eq_comm]⟩)
variable {H Rr Ep JK Sp : Type} [Fintype H] [Fintype Rr] [Fintype Ep] [Fintype JK] [Fintype Sp] {hw : H → Fin Z.R → K}
  {h : Holds N Z.p hw Rr Ep} {c : Fin N.cb} {nc nb nv nn : ℕ}
variable (N) in
noncomputable def frame (nc nb nv nn : ℕ) : Shape N (Fin (nc + 1)) (Fin nb) (Fin nv) (Fin nb ⊕ Fin nn) :=
  ⟨fun _ => none, 0, fun e φ => if e = .inl φ then 1 else 0, 0⟩
/-- co and U are those of the frame, whatever the list; Γ and the slices are the list's. -/
theorem Kids.framed (L : Fits (Fin (nc + 1)) (Fin nb) (Fin nv) (Fin nb ⊕ Fin nn) h c JK Sp) (co : N.co c = L.co)
    (U : N.U c = L.U (frame N nc nb nv nn)) (own : ∀ j, Own (k.ver j).t.ub) (h1 : Nat.card k.hl.Ca = nc + 1)
    (h2 : Nat.card k.hl.test.Bf = nb) (h3 : Nat.card k.hl.test.Ve = nv) (h4 : Nat.card k.hl.test.Cn ≤ nn) (b0 : S.Body) :
    ∃ Γ sl, Nonempty (Slot Y N ts Φ c Γ sl) := by
  obtain ⟨m, hm⟩ := k.owns own
  let a := Finite.equivFinOfCardEq h1
  let b := Finite.equivFinOfCardEq h2
  let w := (Finite.equivFin k.hl.test.Cn).toEmbedding.trans (Fin.castLEEmb h4)
  let n : _ → Fin nb ⊕ Fin nn := Function.extend m (fun φ => .inl (b φ)) fun e => .inr (w e)
  have n1 : ∀ φ, n (m φ) = .inl (b φ) := m.injective.extend_apply _ _
  have n2 : ∀ e, (¬ ∃ φ, m φ = e) → n e = .inr (w e) := Function.extend_apply' _ _
  have ni : Function.Injective n := fun e e' x => by
    by_cases p : ∃ φ, m φ = e <;> by_cases q : ∃ φ, m φ = e'
    · obtain ⟨φ, rfl⟩ := p; obtain ⟨ψ, rfl⟩ := q
      rw [n1, n1] at x; rw [b.injective (Sum.inl.inj x)]
    · obtain ⟨φ, rfl⟩ := p; rw [n1, n2 _ q] at x; cases x
    · obtain ⟨φ, rfl⟩ := q; rw [n1, n2 _ p] at x; cases x
    · rw [n2 _ p, n2 _ q] at x; exact w.injective (Sum.inr.inj x)
  let f := pull L a b (Finite.equivFinOfCardEq h3) ⟨n, ni⟩
  have e := pull_U L a b (Finite.equivFinOfCardEq h3) ⟨n, ni⟩ (k.hl.sh (a.symm 0)) (frame N nc nb nv nn) rfl rfl
    (fun e φ => (if_congr (by rw [← n1]; exact ni.eq_iff) rfl rfl).trans (hm e φ).symm)
    fun e z => funext fun φ => if_neg fun x => z ⟨m (b.symm φ), (n1 _).trans (by rw [x, Equiv.apply_symm_apply])⟩
  exact ⟨_, fun l j Ω => if x : j < ts.length then k.hl.slice f (a.symm 0) l Ω ⟨j, x⟩ else b0,
    ⟨{ k with H, Rr, Ep, JK, Sp, hw, holds := h, fits := f, x0 := a.symm 0, co := co.trans (pull_co L _ _ _ _), U := U.trans e
              Γ_eq := fun _ => rfl, slice_eq := fun _ j _ => dif_pos j.2 }⟩⟩
end
variable {C : Car} {B K' Cp Gk Gm : Type} [Field B] [Field K'] [Algebra F2 B] [Algebra F2 C.K] [Algebra B C.K] [Algebra B K']
  [Algebra K' C.K] [IsScalarTower B K' C.K] [IsScalarTower F2 B C.K] [Fintype B] [Fintype K'] [Fintype Cp] [Fintype Gm]
  {ga : Gm → (Gk → C.K) → C.K} {R : Kit C} {Z : Sponge B C.K Cp} {Y : Bytes R.sys Z} {id : C.Ty} (L : Lay Y id)
theorem own_eight {N : Eight C F2 B K' _ _} {law ε} (k cb ls sl slots e) (m : Among ga _) (rd q fix) :
    Own (L.eight (N := N) (law := law) (ε := ε) k cb ls sl slots e m rd (q := q) fix).t.ub := (own_none _).and ((own_none _).and own_bool)
end LoggedLedger
