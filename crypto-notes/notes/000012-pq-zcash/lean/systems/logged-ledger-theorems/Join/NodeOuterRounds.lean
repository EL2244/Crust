import MainLines.SlotSoundness
import LayoutProtocol.ProjectionSumcheck
/-! The first and the last two rounds of a node, alone: bit rows are packed μ·|J| to an oracle row, and one vector is the
fold of the rows that (f, ρ_1, g) fix. The last coin is any draw of points with a covering bound. -/
open Finset Polynomial Classical AllButCoins
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace LoggedLedger
open TapeTheorems.NodeRounds TapeTheorems.NodeRounds.Sys ClaimLayer.LayerProofs
variable {F B K' K J I A1 A2 T2 E σ Q : Type} [Field F] [Field B] [Field K'] [Field K] [Algebra F B] [Algebra F K]
  [Algebra B K'] [Fintype K] [Fintype J] [Fintype I] [Fintype A1] [Fintype A2] [Fintype T2] [Fintype E] [Fintype σ]
  [Fintype Q] (S : Sys F B K J I A1 A2 T2 E σ Q)
def fold (W : S.Rows) (u : I × J → K) (n : Fin S.k) : K := ∑ x, u x * algebraMap F K (W x n)
noncomputable def e7 : ℝ := (S.k + Fintype.card J * S.r - 1 : ℕ) / #S.Th
/-- Oracle rows I' of length μ k with components J'; the last coin Ω opens the points op. -/
structure Pack (F B I J I' : Type) [Field F] [Field B] [Algebra F B] (k : ℕ) (Dom : Finset B) where
  (J' Ω Q' : Type)
  [fJ : Fintype J'] [fΩ : Fintype Ω] [fQ : Fintype Q']
  μ : ℕ
  y : ClaimLayer.Layout F B J' μ k
  rw : I' × J' ≃ I × J
  op : Ω → Q' → Dom
  e8 : ℝ
attribute [instance] Pack.fJ Pack.fΩ Pack.fQ
namespace Pack
variable {I' : Type} [Fintype I'] (P : Pack F B I J I' S.k S.Dom)
/-- The system of the first round: rows of length μ k. -/
abbrev long : Sys F B K J I' A1 A2 T2 E σ Q :=
  {S with k := P.μ * S.k, m := 0, cb := 0, gate := Fin.elim0, co := Fin.elim0, U := Fin.elim0, pk := Fin.elim0}
structure OK : Prop where
  ok : S.OK
  μ1 : 1 ≤ P.μ
  Θ : P.μ * S.k + S.r - 1 + max (2 * S.r) (P.μ * (S.w + 1) - 1) ≤ S.Θ
  e0 : 0 ≤ P.e8
  cov : ∀ G : Finset S.Dom, #G ≤ S.Θ → AllBut P.e8 fun ρ => ¬ ∀ q, P.op ρ q ∈ G
noncomputable def ψu (u : I × J → K) (θ : K) (i : I') : B[X] := ∑ j, P.y.lift (S.bin θ (u (P.rw (i, j)))) * P.y.β j
/-- Formats of g, g', and the checks for the weights u and the vector v. -/
structure Tail (f : I' → S.Dom → B) (ψ : I' → K'[X]) (g : K'[X]) (u : I × J → K) (v : Fin S.k → K) (θ : S.Th) (g' : B[X])
    (ρ : P.Ω) : Prop where
  dg : g.degree < (P.μ * S.k + S.r : ℕ)
  dg' : g'.natDegree ≤ P.μ * S.k - 1 + (P.μ * (S.w + 1) - 1)
  c5 : aeval θ.1 (P.y.rd g') = ∑ n, v n * θ.1 ^ (n : ℕ)
  c6 : ∀ q, (P.long S).Fit f ψ g (P.op ρ q) ∧ g'.eval (P.op ρ q).1 = ∑ i, (P.ψu S u θ i).eval (P.op ρ q).1 * f i (P.op ρ q)
def Folds (f : I' → S.Dom → B) (ψ : I' → K'[X]) (g : K'[X]) (W : S.Rows) : Prop :=
  ∀ u v, AllBut (e7 S) fun θ => ∀ g', AllBut P.e8 fun ρ => P.Tail S f ψ g u v θ g' ρ → v = fold S W u
variable {S P} (h : P.OK S)
include h
theorem OK.long : (P.long S).OK :=
  have : P.μ * S.k + S.r - 1 + max (2 * S.r) S.w ≤ S.Θ := by
    have := h.Θ; have := Nat.mul_le_mul_right (S.w + 1) h.μ1; omega
  {h.ok with k1 := Nat.mul_pos h.μ1 h.ok.k1, deg := fun j => j.elim0, Θ := this}
theorem ψu_deg (u) (θ : S.Th) (i) : (P.ψu S u θ i).natDegree ≤ P.μ * (S.w + 1) - 1 :=
  natDegree_sum_le_of_forall_le _ _ fun j _ => natDegree_mul_le.trans (by
    have a : (P.y.β j).natDegree ≤ P.μ - 1 := natDegree_le_iff_coeff_eq_zero.mpr fun N hN =>
      coeff_eq_zero_of_degree_lt ((P.y.β_deg j).trans_le (Nat.cast_le.mpr (by omega)))
    have := Nat.mul_le_mul_left P.μ (h.ok.bin θ θ.2 (u (P.rw (i, j)))).1
    have := h.μ1
    rw [lift_deg, mul_comm, mul_add]; omega)
theorem tr_u (u) (θ : S.Th) (p : I' → B[X]) : aeval θ.1 (P.y.rd (∑ i, P.ψu S u θ i * p i)) =
    ∑ x, u x * aeval θ.1 (P.y.cmp (p (P.rw.symm x).1) (P.rw.symm x).2) := by
  simp only [ψu, sum_mul, mul_assoc, map_sum, rd_lift, map_mul, (h.ok.bin θ θ.2 _).2, ← P.rw.sum_comp, Fintype.sum_prod_type,
    Equiv.symm_apply_apply, ClaimLayer.Layout.cmp]
omit h in
theorem norm' {D : B[X]} (hD : D ≠ 0) : ∃ ν : F[X], ν.Monic ∧ ν.natDegree ≤ Fintype.card J * D.natDegree ∧ D ∣ P.y.lift ν := by
  have : Module.Finite F B := Module.Finite.of_basis S.β
  have : Module.Finite B (AdjoinRoot D) := (AdjoinRoot.powerBasis hD).finite
  have : Module.Finite F (AdjoinRoot D) := Module.Finite.trans B _
  refine ⟨minpoly F (aeval (AdjoinRoot.root D) P.y.σ), minpoly.monic (Algebra.IsIntegral.isIntegral _),
    (minpoly.natDegree_le _).trans ?_, ?_⟩
  · rw [← Module.finrank_mul_finrank F B (AdjoinRoot D), (AdjoinRoot.powerBasis hD).finrank,
      AdjoinRoot.powerBasis_dim, Module.finrank_eq_card_basis S.β]
  · rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq, ClaimLayer.Layout.lift, aeval_map_algebraMap, aeval_comp, minpoly.aeval]
theorem folds {f : I' → S.Dom → B} {ψ : I' → K'[X]} (pin : (P.long S).Pinned f ψ) (g : K'[X]) : ∃ W, P.Folds S f ψ g W := by
  have e0 : 0 ≤ e7 S := by unfold e7; positivity
  by_cases big : g.degree < (P.μ * S.k + S.r : ℕ) ∧ S.Θ < #{p | (P.long S).Fit f ψ g p}
  swap
  · exact ⟨0, fun u v => .all e0 fun _ _ => (imp_but h.e0 (h.cov {p | (P.long S).Fit f ψ g p})).mono fun _ h6 acc =>
      absurd (fun q => mem_filter.mpr ⟨mem_univ _, (acc.c6 q).1⟩) (h6 (not_lt.mp fun lt => big ⟨acc.dg, lt⟩))⟩
  obtain ⟨D, fh, D0, Dd, hf⟩ := pin g big.1 _ (fun p hp => (mem_filter.mp hp).2) big.2
  obtain ⟨ν, νm, νd, D', nm⟩ := norm' (P := P) D0
  set num := fun x : I × J => P.y.cmp (D' * fh (P.rw.symm x).1) (P.rw.symm x).2 with hnum
  refine ⟨fun x n => (num x /ₘ ν).coeff n, fun u v => ?_⟩
  have k1 := h.ok.k1; have Θ := h.Θ; have k2 := Nat.mul_pos h.μ1 k1
  dsimp only at Dd hf
  have fd : ∀ i, (fh i).natDegree ≤ P.μ * S.k + S.r - 1 := fun i => natDegree_le_iff_coeff_eq_zero.mpr fun N hN =>
    coeff_eq_zero_of_degree_lt ((hf i).1.trans_le (Nat.cast_le.mpr (by omega)))
  have νr := νd.trans (Nat.mul_le_mul_left _ Dd)
  have D'd : D'.natDegree + S.r ≤ P.μ * (Fintype.card J * S.r) := by
    have e := congrArg natDegree nm
    rw [lift_deg, natDegree_mul D0 fun z => (lift_monic P.y h.μ1 νm).ne_zero (by rw [nm, z, mul_zero]), mul_comm] at e
    have := S.β.index_nonempty
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le Dd
    have := (Nat.le_mul_of_pos_left t (Fintype.card_pos (α := J))).trans (Nat.le_mul_of_pos_left _ h.μ1)
    have := Nat.mul_le_mul_left P.μ νd
    rw [ht, mul_add, mul_add]; omega
  have Δd : (Del ν num u v).natDegree ≤ S.k + Fintype.card J * S.r - 1 :=
    (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans ((add_le_add natDegree_map_le (vp_deg v)).trans (by omega)))
      (natDegree_sum_le_of_forall_le _ _ fun x _ => (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans
        (natDegree_le_iff_coeff_eq_zero.mpr fun N hN => coeff_eq_zero_of_degree_lt ((P.y.cmp_deg _ _ (S.k + Fintype.card J * S.r)
          (degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (natDegree_mul_le.trans_lt (by
            have := fd (P.rw.symm x).1; rw [mul_add]; omega))))).trans_le (Nat.cast_le.mpr (by omega)))))))
  refine (imp_but e0 fun n : Del ν num u v ≠ 0 => (roots_but n Δd S.Th).2).mono fun θ h5 g' => ?_
  let G' : Finset S.Dom := {p | (P.long S).Fit f ψ g p ∧ g'.eval p.1 = ∑ i, (P.ψu S u θ i).eval p.1 * f i p}
  refine (imp_but h.e0 (h.cov G')).mono fun ρ6 h6 acc => by_contra fun no => ?_
  refine h5 (fun z => no (funext (pp_fix νm z))) ?_
  have e := eq_of_natDegree_lt_card_of_eval_eq (D * g') (∑ i, P.ψu S u θ i * fh i) (f := fun p : G' => p.1.1)
    (Subtype.val_injective.comp Subtype.val_injective) (fun p => by
      have := (mem_filter.mp p.2).2
      simp only [eval_mul, this.2, eval_finset_sum, mul_sum, ← fun i => (hf i).2 _ (mem_filter.mpr ⟨mem_univ _, this.1⟩),
        mul_left_comm])
    (lt_of_le_of_lt (max_le (natDegree_mul_le.trans (by have := acc.dg'; omega)) (natDegree_sum_le_of_forall_le _ _ fun i _ =>
      natDegree_mul_le.trans (by have := fd i; have := ψu_deg h u θ i; omega)))
        ((not_le.mp fun le => h6 le fun q => mem_filter.mpr ⟨mem_univ _, acc.c6 q⟩).trans_eq (Fintype.card_coe _).symm))
  have e2 := tr_u h u θ fun i => D' * fh i
  rw [show ∑ i, P.ψu S u θ i * (D' * fh i) = P.y.lift ν * g' by
    rw [nm, mul_comm D, mul_assoc, e, mul_sum]; exact sum_congr rfl fun _ _ => mul_left_comm _ _ _,
    rd_lift, map_mul, acc.c5] at e2
  simp only [vp, Del, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X, eval_sub, eval_map_algebraMap, hnum, ← e2, sub_self]
/-- Honest provers pass, on rows f whose components are W. -/
theorem complete (W : S.Rows) (f : I' → B[X]) (pd : ∀ i, (f i).natDegree ≤ P.μ * S.k - 1)
    (pc : ∀ i j, P.y.cmp (f i) j = vp (W (P.rw (i, j)))) (ψ : I' → K'[X]) (hψ : ∀ i, (ψ i).natDegree ≤ S.r) (u θ ρ) :
    P.Tail S (fun i p => (f i).eval p.1) ψ (∑ i, ψ i * (f i).map (algebraMap B K')) u (fold S W u) θ
      (∑ i, P.ψu S u θ i * f i) ρ := by
  have k1 := Nat.mul_pos h.μ1 h.ok.k1
  refine ⟨degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (lt_of_le_of_lt
    (natDegree_sum_le_of_forall_le _ _ fun i _ => natDegree_mul_le.trans (add_le_add (hψ i) (natDegree_map_le.trans (pd i))))
      (by omega))), natDegree_sum_le_of_forall_le _ _ fun i _ => natDegree_mul_le.trans
        ((add_le_add (ψu_deg h _ _ i) (pd i)).trans_eq (add_comm _ _)), ?_, fun q => ⟨?_, by simp only [eval_finset_sum, eval_mul]⟩⟩
  · rw [tr_u h]
    simp only [pc, fold, vp, map_sum, map_mul, aeval_C, map_pow, aeval_X, sum_mul, mul_sum, mul_assoc, Prod.mk.eta,
      Equiv.apply_symm_apply]
    exact sum_comm
  · simp only [Fit, eval_finset_sum, eval_mul, eval_map_algebraMap, aeval_algebraMap_apply_eq_algebraMap_eval]
omit h in
/-- Such rows exist if the β_j have a dual family α of degree below μ. -/
theorem packs (μ1 : 1 ≤ P.μ) (k1 : 1 ≤ S.k) (α : P.J' → B[X]) (αd : ∀ j, (α j).natDegree ≤ P.μ - 1)
    (du : ∀ j j', P.y.cmp (α j') j = if j' = j then 1 else 0) (W : S.Rows) :
    ∃ f : I' → B[X], (∀ i, (f i).natDegree ≤ P.μ * S.k - 1) ∧ ∀ i j, P.y.cmp (f i) j = vp (W (P.rw (i, j))) := by
  refine ⟨fun i => ∑ j, P.y.lift (vp (W (P.rw (i, j)))) * α j, fun i => natDegree_sum_le_of_forall_le _ _ fun j _ =>
    natDegree_mul_le.trans ?_, fun i j => ?_⟩
  · have := Nat.mul_le_mul_left P.μ (vp_deg (W (P.rw (i, j))))
    have := αd j
    have := Nat.le_mul_of_pos_right P.μ k1
    rw [lift_deg, mul_comm]; rw [Nat.mul_sub_one] at *; omega
  · simp only [ClaimLayer.Layout.cmp] at du ⊢
    simp [mul_sum, mul_left_comm (P.y.β j), rd_lift, du]
end Pack
end LoggedLedger
