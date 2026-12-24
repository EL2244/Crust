import Join.NodeBodyLayout
import Join.PaddedLists
/-! Counts, and the closed type. -/
open Finset Polynomial Classical Module
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace LoggedLedger.NarrowNodeRig
open TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car
variable {B K' K ι : Type} [Field B] [Field K'] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [Algebra B K']
  [Algebra K' K] [IsScalarTower B K' K] [IsScalarTower F2 B K] [Fintype B] [Fintype K'] [Fintype K] [Fintype ι]
namespace Tow
variable (T : Tow B K' K ι) (p : Co K)
abbrev Sg := Σ _ : Fin 1, (Σ _ : Fin 8, Fin 0) ⊕ (Σ _ : Fin 8, Fin 9) ⊕ Fin 32 × Fin 11
def ln (g : Sg) : ℕ := g.2.elim 0 (Sum.elim (fun x => if x.2 = 0 then len x.1 + 3 else 67) fun x => if x.2 = 0 then 1011 else 67)
/-- 1,965 calls and 18 idle ones. -/
theorem calls : Nat.card (T.kids p).hl.Ca = 1982 + 1 := by
  have : (T.kids p).hl.Ca = Σ g : Sg ⊕ Fin 18, Fin (g.elim ln 0 / 68 + 1) := by
    refine congrArg (fun f : Sg → ℕ => Σ g : Sg ⊕ Fin 18, Fin (g.elim f 0 / 68 + 1)) (?_ : (fun g : Sg => (T.lay p).len g.2) = _)
    funext ⟨_, g⟩
    rcases g with ⟨_, ⟨⟩⟩ | ⟨i, k⟩ | ⟨q, k⟩
    · omega
    all_goals induction k using Fin.cases <;> simp only [Lay.len, Fin.cases_zero, Fin.cases_succ, ln, Sum.elim_inl, Sum.elim_inr,
      if_true, Fin.succ_ne_zero, if_false, bytes, both, tags, List.length_append, List.length_ofFn]
  rw [this, Nat.card_sigma]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
  decide +kernel
abbrev On := (Σ _ : Fin 1, Empty ⊕ Empty ⊕ Empty ⊕ Empty ⊕ Empty ⊕ Unit) ⊕ Empty
theorem two : Nat.card (T.kids p).hl.test.Bf = 2 ∧ Nat.card (T.kids p).hl.test.Ve = 1 :=
  ⟨show Nat.card (Empty ⊕ On ⊕ Fin 1) = 2 by simp, show Nat.card (Empty ⊕ On ⊕ Fin 0) = 1 by simp⟩
theorem conds : Nat.card (T.kids p).hl.test.Cn ≤ 2 ^ 18 := by
  show Nat.card (((T.kids p).hl.Ca × Fin 68) ⊕ ((Σ _ : Fin 1, Unit ⊕ (Fin 8 × Fin 32) ⊕ (Fin 32 × Fin 32) ⊕ Unit ⊕
    ((Fin 4 × Fin 4) ⊕ Fin 4 ⊕ Fin 32 × Bool) ⊕ Bool) ⊕ Empty) ⊕ Fin 1) ≤ _
  rw [Nat.card_sum, Nat.card_prod, calls]; simp
noncomputable def holds := Kec.holds (S := T.NN p) T.P g (g.injective.extend_apply _ _)
noncomputable def rows : Fin 4 × Fin 8064 ↪ I × Fin 16 := emb (by simp)
/-- The frame: 1,983 calls, one wide row, two forms on bits (room for a pair) in 31 groups of four columns and three more,
8,064 bit rows a slot. -/
noncomputable def fit (c : Fin 4) : Fits (Fin (1982 + 1)) (Fin 2) (Fin 1) (Fin 2 ⊕ Fin (2 ^ 18)) (T.holds p) c (Fin 128) (Fin 3) :=
  fits T.βK t2 T.pos (T.holds p) c a2 T.nd
    (fun _ _ h => Prod.ext (congrArg (fun s => T.P.sg (FlatLedger.Gate.In _ s)) (by funext a b; exact h (.inl (a, b)))) (h (.inr ()))) rfl
    (emb (by simp)) (emb (by simp)) ((emb (by simp)).trans ((Function.Embedding.sectR c _).trans rows))
    (emb (by simp [finrank_eq_card_basis T.β])) (emb (by simp [finrank_eq_card_basis T.β]))
noncomputable def p1 : Co K := (fun c => (T.fit 0 c).co, (T.fit 0 0).U (frame _ _ _ _ _))
theorem fixed (c) : T.p1.1 c = (T.fit p c).co ∧ T.p1.2 = (T.fit p c).U (frame _ _ _ _ _) := ⟨rfl, rfl⟩
attribute [irreducible] p1
theorem own : Own (T.ver p).t.ub :=
  own_eight (R := T.kit0 p) (T.lay p) (N := T.node p 0) rfl _ id (fun _ => rfl) _ (T.enc p) Among.refl _ (fun _ => True) _
theorem slot (c : Fin 4) : ∃ Γ sl, Nonempty (Slot (T.bytes T.p1) (T.NN T.p1) [()] (fun _ _ => True) c Γ sl) :=
  (T.kids T.p1).framed (T.fit T.p1 c) (T.fixed T.p1 c).1 (T.fixed T.p1 c).2
    (fun _ => T.own _) (T.calls _) (T.two _).1 (T.two _).2 (T.conds _) T.b0
theorem acc_eq {Γ Γ' hd f c nv τ l ρ} (a : (T.node p Γ).acc hd f c nv τ l ρ) : (T.node p Γ').acc hd f c nv τ l ρ := by
  unfold Eight.acc at a ⊢
  split at a
  exacts [a, a.elim]
theorem check_eq {Γ Γ' s s'} {r : T.car.Rec} {b : T.car.Body} (h : (T.kit p Γ s).sys.Check r b) : (T.kit p Γ' s').sys.Check r b := by
  simp only [Sys.Check, Sys.Accepts, Sys.rpos, Rec.pre, Sum.elim_inr, Eight.pos, Kit.dn] at h ⊢
  exact ⟨h.1, h.2.1, h.2.2.1, fun c hc => T.acc_eq p (Γ := Γ) (h.2.2.2 c hc)⟩
/-- A node type whose slots are void or hold a node of the same type meets EightOK. -/
theorem closes : ∃ Γ sl, EightOK (T.kit T.p1 Γ sl) () (T.bytes T.p1) (T.node T.p1 Γ) := by
  choose Γ sl h using T.slot
  refine ⟨Γ, sl, rfl, fun _ _ => id, fun _ _ => id, T.nodeok _ _, rfl, fun _ _ => rfl, fun _ => Fin.is_lt _, fun hd c _ =>
    .inr ⟨fun _ _ => ⟨T.check_eq _, T.check_eq _⟩, ?_⟩⟩
  cases e : (hd c).2 <;> simp only [e, cond_true, cond_false]
  exacts [.inl ⟨trivial, fun _ _ => trivial⟩, .inr ⟨_, _, _, rfl, h c, fun _ _ _ => rfl, fun _ _ _ _ => trivial⟩]
end Tow
theorem tow (β : Basis (Fin 16) F2 B) (κ' : Basis (Fin 2) B K') (κ : Basis (Fin 8) B K) : Nonempty (Tow B K' K (Fin 320)) := by
  have := Module.Finite.of_basis β
  have r : finrank F2 K = 128 := by rw [← finrank_mul_finrank F2 B K, finrank_eq_card_basis β, finrank_eq_card_basis κ]; rfl
  exact ⟨β, κ', κ, ⟨.refl _, 0, emb (by simp), (LinearEquiv.ofFinrankEq (R := F2) _ ((Fin 68 → B) × (Fin 4 → K)) (by
    simp [finrank_pi_fintype, finrank_eq_card_basis β, r])).toAddEquiv⟩, by simp, 0, 0⟩
/-- Such towers exist. -/
theorem tow_exists : ∃ (B K' K : Type) (_ : Field B) (_ : Field K') (_ : Field K) (_ : Algebra F2 B) (_ : Algebra F2 K)
    (_ : Algebra B K) (_ : Algebra B K') (_ : Algebra K' K) (_ : Fintype B) (_ : Fintype K') (_ : Fintype K),
    IsScalarTower B K' K ∧ IsScalarTower F2 B K ∧ Nonempty (Tow B K' K (Fin 320)) := by
  let B := ClaimLayer.Bf 16
  let K' := ClaimLayer.Kf 16 2
  have : CharP K' 2 := charP_of_injective_algebraMap (algebraMap B K').injective 2
  let K := FiniteField.Extension K' 2 4
  let a : Algebra B K := ((algebraMap K' K).comp (algebraMap B K')).toAlgebra
  have t : IsScalarTower B K' K := .of_algebraMap_eq fun _ => rfl
  have u : IsScalarTower F2 B K := .of_algebraMap_eq' (RingHom.ext_zmod _ _)
  have := Fintype.ofFinite K
  have r : finrank B K' = 2 := FiniteField.finrank_extension B 2 2
  exact ⟨B, K', K, _, _, _, _, _, a, _, _, inferInstance, inferInstance, this, t, u,
    tow (finBasisOfFinrankEq F2 B (GaloisField.finrank 2 (by norm_num))) (finBasisOfFinrankEq B K' r) (finBasisOfFinrankEq B K (by
      rw [← finrank_mul_finrank B K' K, r, FiniteField.finrank_extension K' 2 4]))⟩
end LoggedLedger.NarrowNodeRig
