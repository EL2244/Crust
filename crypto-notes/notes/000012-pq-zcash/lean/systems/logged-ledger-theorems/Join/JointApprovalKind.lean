import Join.JointObject
import Join.ApprovalKind
/-! The approval as a kind of Kit: ApprOK from a plan, an ordered circuit with two blocks and uniform raw words. -/
open Finset Polynomial Classical Module
set_option linter.unusedSectionVars false
namespace LoggedLedger.ApprovalProof
open TapeTheorems TapeTheorems.CompiledLine
theorem unif_of_pr {α β : Type} [Fintype α] [Fintype β] {ν : Law α} {f : α → β} (h : ∀ Ev, ν.P (fun ρ => Ev (f ρ)) = ClaimLayer.Pr Ev) :
    Unif ν f := fun Q => by convert h fun b => ¬ Q b; unfold ClaimLayer.Pr; congr!

variable {S : Car} {E B L Gc Gs Cs Sp A K K' O : Type} [Field E] [Field B] [Field L] [Algebra (ZMod 2) B] [Algebra (ZMod 2) L]
  [Algebra B L] [IsScalarTower (ZMod 2) B L] [Algebra E B] [Algebra E L] [CharP B 2] [Fintype E] [Fintype B] [Fintype L]
  [Fintype Gc] [Nonempty Gc] [Fintype Gs] [Fintype Cs] [Fintype Sp] [AddCommGroup A] [Fintype A] [Fintype O] {m : ℕ}
  {r : Row} [NeZero r.S] [NeZero r.P] (p : Plan E B L Gc Gs Cs Sp A r) {a : ℕ} [NeZero a]
  {Z : Circ E L (Cs × Bool) Gc m} (P : Z.Block K (Fin m)) (F : Z.Block K' O)
  (Yf : S.Hd → S.Port → p.LayT m) (col : S.Sym → Col B (Fin r.η) (Fin p.nr) (Fin 8))
  (w1 : S.Chal → p.Raw1) (w2 : S.Chal → Coin2 L (Fin r.s) (Fr B) (Fin 2)) (w3 : S.Chal → Plan.Raw3 r a)
  (mR : S.Msg → Fin r.η → B[X]) (my : S.Hd → S.Port → S.Chal → S.Msg → Cl (Fin 2) (Fr B) × Fin r.s → L)
  (mT : S.Hd → S.Port → S.Chal → S.Msg → Tail L (Fin r.s))
  (mW : S.Hd → S.Port → S.Chal → S.Msg → S.Chal → S.Msg → Fin 8 → B[X]) (wit : (K → E) → (K' → E) → S.Wit)
noncomputable def Plan.ap : Ap S B L where
  toThree := p.three a Yf col w1 w2 w3 mR my mT mW
  wit _ t := wit (p.by' ((p.Y0 m).wires t) ∘ P.key) (p.by' ((p.Y0 m).wires t) ∘ F.key)
  er := r.e
/-- Yf is p.pick or p.closed; Errs comes from errs_P (or errs_F) and Errs.mono; wb: wb_rows. -/
theorem Plan.apprOK {rk} (o : Z.Ord rk) {μ : S.Hd → Fin m → O → L} {c : S.Port → Fin m → L}
    (hY : p.Lays Yf (Circ.link P F μ c)) (hm : m ≤ r.m) (h0 : 0 < r.l) (R : Kit S) (id : S.Ty)
    (kind : R.kind id = .inl (p.ap P F Yf col w1 w2 w3 mR my mT mW wit).lf)
    (u : Unif (R.law id 0) w1 ∧ Unif (R.law id 1) w2 ∧ Unif (R.law id 2) w3) (e : p.Errs a (R.ε id))
    (hl : r.S * r.P ≤ R.ℓ id) (wb : 1 + (r.A : ℝ) / (r.e + 1) ≤ R.wb)
    (rel : ∀ hd q k z, c q = P.fn k + full (μ hd) (F.fn z) → R.Rel id hd q (wit k z)) :
    R.ApprOK id (p.ap P F Yf col w1 w2 w3 mR my mT mW wit) where
  kind := kind
  sound := p.sound a Yf col w1 w2 w3 mR my mT mW hm e
  coins :=
    have h := p.coins a Yf col w1 w2 w3 mR my mT mW (pr := fun i => (R.law id i).P) (unif_pr u.1)
      (unif_pr u.2.1) (unif_pr u.2.2)
    ⟨unif_of_pr h.1, unif_of_pr h.2.1, unif_of_pr h.2.2⟩
  t0 := h0
  ix := ⟨p.ix_ok.1, fun z => (p.ix_ok.2 z).trans_le hl⟩
  e := r.e_ok
  wb := wb
  rows hd q t h := rel hd q _ _ ((Circ.link_iff o P F μ c hd q).1 _ (p.rows a Yf col w1 w2 w3 mR my mT mW hY hd q t h))
theorem wb_rows : 1 + (rowP.A : ℝ) / (rowP.e + 1) ≤ 6.95 ∧ 1 + (rowF.A : ℝ) / (rowF.e + 1) ≤ 6.83 :=
  ⟨show 1 + ((101 : ℕ) : ℝ) / (((16 : ℕ) : ℝ) + 1) ≤ _ by norm_num, show 1 + ((99 : ℕ) : ℝ) / (((16 : ℕ) : ℝ) + 1) ≤ _ by norm_num⟩

/-- Carriers for the approval alone: the header is the matrix, the port is c, a witness is (k, z). -/
noncomputable abbrev Plan.car (a : ℕ) [NeZero a] (K K' O : Type) (m : ℕ) : Car :=
  { Ty := Unit, Hd := Fin m → O → L, Sl := Unit, Port := Fin m → L, Msg := Plan.Words B L r, Cl := Unit
    Sym := Col B (Fin r.η) (Fin p.nr) (Fin 8), Salt := Unit, Chal := p.Raw a, NV := Unit, Wit := (K → E) × (K' → E)
    Str := Unit, Hash := Unit, Root := Unit, Dig := Unit, Link := Unit, K := L, Word := Unit
    inhSym := ⟨0⟩, inhChal := Classical.inhabited_of_nonempty inferInstance, inhPort := ⟨0⟩ }
end LoggedLedger.ApprovalProof
