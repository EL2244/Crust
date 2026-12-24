import Join.SealList
import Join.HashLinearRows
import Join.KeccakGates
import Seal.Thin
/-! A hash-linear test with gates of degree at most 4 is a thin type with the row equivalence, both ways. -/
open Finset Module Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LoggedLedger
open TapeTheorems TapeTheorems.NodeRounds Seal
variable {B K Cp Gk Gm It Bd Yy : Type} [Field B] [Field K] [Fintype K] [Algebra NodeRounds.F2 B] [Algebra NodeRounds.F2 K] [Algebra B K]
  [IsScalarTower NodeRounds.F2 B K] [Fintype Gk] [Fintype Gm] [Fintype Cp] [Fintype Yy] [DecidableEq Yy] [Inhabited It]
abbrev Mo (Gk : Type) := {l : List Gk // l.length ≤ 4}
noncomputable instance : Fintype (Mo Gk) := (List.finite_length_le Gk 4).fintype
/-- Inputs, monomials of degree at most 4, gates. -/
noncomputable def mons (q : Gm → MvPolynomial Gk K) : Circ K (Gk ⊕ Mo Gk ⊕ Gm) (Gk × Fin 5) where
  dep := Sum.elim 0 (Sum.elim (·.1.length) fun _ => 4)
  rank := Sum.elim 0 (Sum.elim 0 1)
  k := Sum.elim 0 (Sum.elim (fun l => if l.1 = [] then 1 else 0) 0)
  lin := Sum.elim 0 (Sum.elim 0 fun j => Sum.elim 0 (Sum.elim
    (fun l => ∑ m ∈ (q j).support, if m.toMultiset.toList = l.1 then (q j).coeff m else 0) 0))
  cov c := .inl c.1
  cd c := c.2
  b := Sum.elim 0 (Sum.elim (fun l c => Sum.elim 0 (Sum.elim (fun l' => if l.1 = c.1 :: l'.1 ∧ c.2 = l.1.length then 1 else 0) 0)) 0)
  hl := by
    rintro (w | w | w) (z | z | z) h <;> try exact absurd rfl h
    exact ⟨z.2, one_pos⟩
  hb := by
    rintro (w | w | w) c (z | z | z) h <;> try exact absurd rfl h
    obtain ⟨⟨a, b⟩, -⟩ := ite_ne_right_iff.1 h
    exact ⟨b, by simp [a], by simp [a]⟩
theorem mons_out {q : Gm → MvPolynomial Gk K} (d : ∀ j, (q j).totalDegree ≤ 4) (v x) (h : (mons q).Sat (Sum.elim v 0) x) (j) :
    x (.inr (.inr j)) = MvPolynomial.eval v (q j) := by
  have a : ∀ g, x (.inl g) = v g := fun g => (h _).trans (by simp [Circ.rhs, mons])
  have b : ∀ l n, x (.inr (.inl ⟨l, n⟩)) = (l.map v).prod := fun l => by
    induction l with
    | nil => exact fun _ => (h _).trans (by simp [Circ.rhs, mons])
    | cons g l ih =>
      intro n
      have n' : l.length ≤ 4 := (Nat.le_succ _).trans n
      rw [h, List.map_cons, List.prod_cons, ← ih n', ← a]
      simp only [Circ.rhs, mons, Fintype.sum_sum_type, Sum.elim_inr, Sum.elim_inl, Pi.zero_apply, zero_mul, sum_const_zero, add_zero,
        zero_add, reduceCtorEq, if_false]
      rw [sum_eq_single (g, ⟨_, Nat.lt_succ_of_le n⟩) (fun c _ u => mul_eq_zero_of_right _ (sum_eq_zero fun _ _ => by
        rw [if_neg fun z => u (Prod.ext (List.cons.inj z.1).1.symm (Fin.ext z.2)), zero_mul])) (by simp),
        sum_eq_single ⟨l, n'⟩ (fun c _ u => by rw [if_neg fun z => u (Subtype.ext (List.cons.inj z.1).2.symm), zero_mul]) (by simp)]
      simp
  rw [h, MvPolynomial.eval_eq]
  simp only [Circ.rhs, mons, Fintype.sum_sum_type, Sum.elim_inr, Sum.elim_inl, Pi.zero_apply, zero_mul, sum_const_zero, add_zero,
    zero_add, mul_zero, sum_mul]
  refine sum_comm.trans (sum_congr rfl fun m hm => ?_)
  rw [sum_eq_single ⟨m.toMultiset.toList, by
    rw [Multiset.length_toList, Finsupp.card_toMultiset]; exact (MvPolynomial.le_totalDegree hm).trans (d j)⟩
    (fun c _ u => by rw [if_neg fun z => u (Subtype.ext z.symm), zero_mul]) (by simp), if_pos rfl, b, Multiset.prod_map_toList,
    prod_multiset_map_count]
  simp
theorem mons_dep (q : Gm → MvPolynomial Gk K) : ∀ w, (mons q).dep w ≤ 4 := by rintro (w | w | w); exacts [Nat.zero_le _, w.2, le_rfl]
namespace HL
variable {q : Gm → MvPolynomial Gk K} {Z : Sponge B K Cp} {Dom : It → Prop} {Good : It → Bd → Prop}
  (c : HL (fun j v => MvPolynomial.eval v (q j)) Z Dom Good) (sg : (Fin 5 × Yy → NodeRounds.F2) ≃+ St B K (Fin Z.R) Cp)
/-- (In, Out) of the calls, from bits. -/
noncomputable def tbl : (Fin (Fintype.card c.Ca) → Fin 5 × Yy ⊕ Fin 5 × Yy → NodeRounds.F2) →+ c.Tb × c.Tb :=
  .mk' (fun io => (fun x => sg fun n => io (Fintype.equivFin _ x) (.inr n), fun x => sg fun n => io (Fintype.equivFin _ x) (.inl n)))
    fun _ _ => Prod.ext (funext fun _ => map_add sg _ _) (funext fun _ => map_add sg _ _)
noncomputable def wire (ρ : It) : (c.test.Ve × (Gk ⊕ Mo Gk ⊕ Gm)) ⊕ (c.Ca × Cp) ⊕ c.test.Cn → c.Tb × c.Tb →+ K :=
  Sum.elim (fun z => z.2.elim (c.ent ρ z.1) 0) (c.lin ρ)
noncomputable def prg : Prg K (Fin 5 × Yy ⊕ Fin 5 × Yy) It :=
  Prg.of (I := Empty) false le_rfl
    (fun ρ => thin (mons q) (.inr ∘ .inr) (fun e : (c.Ca × Cp) ⊕ c.test.Cn => e.elim (fun _ => 0) (c.test.g (ρ.getD default))) 4 (mons_dep q))
    (·.2.2) (fun _ => rfl) (by rintro _ (w | w); exacts [mons_dep q _, le_rfl])
    (fun ρ => LinearMap.pi fun w => (view_of ((c.wire ρ w).comp (c.tbl sg))).choose)
    (fun ρ => Sum.elim (fun z => z.2.elim (fun n => (c.test.va ρ z.1 n).2) 0) fun e => e.elim (fun _ => 0) fun e => (c.test.a ρ e).2)
    (fun _ j => .proj (.inr ((Fintype.equivFin _).symm j))) 0 Empty.elim 0 (Nat.zero_le _) nofun
variable (d : ∀ j, (q j).totalDegree ≤ 4) {p : Kp Yy} (hp : ∀ v, Z.p (sg v) = sg (p.perm 3 v))
include d hp
theorem prg_rows (ρ) (v : Fin _ → _) : (c.prg sg).row ρ (fun m => Seal.up K (p.io (v m))) = 0 ↔ c.Rows ρ fun x => sg (v (Fintype.equivFin _ x)) := by
  have t : c.tbl sg (fun m => p.io (v m)) = (fun x => sg (v (Fintype.equivFin _ x)), Z.p ∘ fun x => sg (v (Fintype.equivFin _ x))) :=
    Prod.ext rfl (funext fun x => (hp _).symm)
  rw [Rows, ← t, (Fintype.equivFin _).symm.surjective.forall, funext_iff]
  refine forall_congr' fun j => Eq.congr_left ?_
  refine ((congrArg _ (Fintype.sum_empty (ι := Empty) _)).trans (add_zero _)).trans ?_
  refine thin_row (mons q) (.inr ∘ .inr) _ 4 (mons_dep q) (Sum.elim · 0) (mons_out d) _
    (fun e => c.lin ρ e _ + e.elim (fun _ => 0) fun e => (c.test.a ρ e).2) (fun w => ?_) _
  refine ((Circ.exists_sat _ _).choose_spec w).trans (congrArg₂ _ ?_ rfl)
  refine (congrArg₂ _ ((view_of ((c.wire ρ w).comp (c.tbl sg))).choose_spec _) rfl).trans ?_
  rcases w with ⟨_, _ | _⟩ | _
  exacts [rfl, add_zero _, rfl]
/-- **Row equivalence.** Inputs that meet the rows give good data; good data have such inputs. -/
theorem prg_eq {ρ} (hr : Dom ρ) : (∀ v : Fin _ → _, (c.prg sg).row ρ (fun m => Seal.up K (p.io (v m))) = 0 →
    Good ρ (c.body ρ (c.data ρ fun x => sg (v (Fintype.equivFin _ x))))) ∧
    ∀ u, Good ρ (c.body ρ u) → ∃ v : Fin _ → _, (c.prg sg).row ρ (fun m => Seal.up K (p.io (v m))) = 0 :=
  ⟨fun v h => (c.eq hr).1 ((c.prg_rows sg d hp ρ v).1 h), fun u g => ((c.eq hr).2.2 g).elim fun t h =>
    ⟨fun m => sg.symm (t ((Fintype.equivFin _).symm m)), (c.prg_rows sg d hp ρ _).2 (by simpa using h.1)⟩⟩
include sg in
theorem thin_type : ∃ (g : Prg K (Fin 5 × Yy ⊕ Fin 5 × Yy) It) (dec : It → (Fin g.C → Fin 5 × Yy → NodeRounds.F2) → Bd), g.s = Nat.card c.Ca ∧
    g.nr = Nat.card c.Ca * Nat.card Cp + Nat.card c.test.Cn ∧ ∀ ρ, Dom ρ →
    (∀ v, g.row ρ (fun m => Seal.up K (p.io (v m))) = 0 → Good ρ (dec ρ v)) ∧
    ∀ u, Good ρ (c.body ρ u) → ∃ v : Fin _ → _, g.row ρ (fun m => Seal.up K (p.io (v m))) = 0 :=
  ⟨c.prg sg, fun ρ v => c.body ρ (c.data ρ fun x => sg (v (Fintype.equivFin _ x))), Nat.card_eq_fintype_card.symm,
    Nat.card_eq_fintype_card.symm.trans (by rw [Nat.card_sum, Nat.card_prod]), fun _ => c.prg_eq sg d hp⟩
end HL
namespace Kec
variable {Rt : Type} [Fintype Rt] {k : ℕ} (P : Kec B K Yy Rt Cp k)
def flip : (Fin 5 × Yy → NodeRounds.F2) ≃+ FlatLedger.Gate.St Yy NodeRounds.F2 := ⟨⟨fun v a b => v (b, a), fun s n => s n.2 n.1, fun _ => rfl, fun _ => rfl⟩, fun _ _ => rfl⟩
/-- The seal's permutation is that of the sponge. -/
noncomputable def kp : Kp Yy := ⟨(flip.trans (P.L.trans flip.symm)).toLinearEquiv fun a x => ZMod.map_smul _ a x, fun i => flip.symm (P.RC i)⟩
theorem kp_eq (v) : P.p (flip.trans P.sg v) = flip.trans P.sg (P.kp.perm 3 v) := by
  have : ∀ n, FlatLedger.Gate.run P.L.toEquiv P.RC (flip v) n = flip (P.kp.st v n) := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [FlatLedger.Gate.run, ih]; rfl
  rw [p, AddEquiv.trans_apply, AddEquiv.symm_apply_apply, this]; rfl
end Kec
end LoggedLedger
