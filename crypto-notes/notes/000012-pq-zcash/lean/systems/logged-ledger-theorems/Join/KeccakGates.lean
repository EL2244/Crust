import Join.SpongeCircuits
import FlatLedger.SignatureRows
/-! The gates hold a permutation of twelve chi rounds on four rows. -/
open Finset Classical MvPolynomial
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace LoggedLedger
open TapeTheorems TapeTheorems.NodeRounds
open FlatLedger.Gate hiding up
variable {B K ι Rt Cp : Type} [Field B] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [IsScalarTower F2 B K]
  [Fintype ι] [Fintype Rt] [Fintype Cp]
noncomputable def unit (j : ι × ZMod 5) : St ι F2 := Pi.single j.1 (Pi.single j.2 1)
theorem add_form {M : Type} [AddCommGroup M] [Module F2 M] (φ : St ι F2 →+ M) (s : St ι F2) :
    ∑ j : ι × ZMod 5, s j.1 j.2 • φ (unit j) = φ s := by
  have : s = ∑ j : ι × ZMod 5, s j.1 j.2 • unit j := by
    funext a b; simp [unit, Fintype.sum_prod_type, Finset.sum_apply, Pi.single_apply, ite_apply]
  conv_rhs => rw [this, map_sum]
  exact sum_congr rfl fun j _ => (ZMod.map_smul φ _ _).symm
/-- Round function data; the places of state, four round bits and a free bit in a row; a state as symbols and packs. -/
structure Kec (B K ι Rt Cp : Type) [Field B] [Field K] (k : ℕ) where
  L : St ι F2 ≃+ St ι F2
  RC : ℕ → St ι F2
  ρ : (ι × ZMod 5) ⊕ Fin 4 ⊕ Unit ↪ Fin k
  sg : St ι F2 ≃+ NodeRounds.St B K Rt Cp
namespace Kec
variable {k : ℕ} (P : Kec B K ι Rt Cp k)
def p (s : NodeRounds.St B K Rt Cp) : NodeRounds.St B K Rt Cp := P.sg (run P.L.toEquiv P.RC (P.sg.symm s) 12)
def sta {R : Type} (w : Fin k → R) : St ι R := fun a b => w (P.ρ (.inl (a, b)))
noncomputable def con (d : ℕ) : St ι (MvPolynomial (Fin k) F2) := fun a b => ∑ o : Fin 4, P.RC (3 * o + d) a b • X (P.ρ (.inr (.inl o)))
noncomputable def mx (f : St ι F2 → St ι F2) := mat (σ := Fin k) fun a b j => f (unit j) a b
/-- Backward to the input (false), forward by two rounds and three constants (true). -/
noncomputable def side : Bool → St ι (MvPolynomial (Fin k) F2)
  | false => mx P.L.symm (chiInvS (P.sta X))
  | true => chiS (mx P.L (chiS (mx P.L (P.sta X + P.con 0)) + P.con 1)) + P.con 2
def val (z : Rt ⊕ Cp) : St ι F2 →+ K := .mk' (fun s => (P.sg s).get z) (by cases z <;> simp [St.get])
/-- The gates: 1, and each symbol and pack of both sides. -/
noncomputable def gate : Option (Bool × (Rt ⊕ Cp)) → MvPolynomial (Fin k) K
  | none => 1
  | some z => ∑ j : ι × ZMod 5, P.val z.2 (unit j) • (P.side z.1 j.1 j.2).map (algebraMap F2 K)
theorem gate_deg (g) : (P.gate g).totalDegree ≤ 4 := by
  have s : Deg 1 (P.sta (X : _ → MvPolynomial _ F2)) := fun _ _ => by simp [sta]
  have c : ∀ d, Deg 1 (P.con d) := fun d _ _ => totalDegree_finsetSum_le fun _ _ => (totalDegree_smul_le _ _).trans (by simp)
  rcases g with _ | ⟨b, z⟩
  · simp [gate]
  have m : ∀ q : MvPolynomial (Fin k) F2, (q.map (algebraMap F2 K)).totalDegree ≤ q.totalDegree :=
    fun q => sup_mono (support_map_subset _ _)
  have d : Deg 4 (P.side b) := by
    cases b
    · have d0 : Deg 3 (mx P.L.symm (chiInvS (P.sta X))) := Deg.mat _ s.chiInv
      exact fun a b => le_trans (d0 a b) (by norm_num)
    · have d1 : Deg 2 (chiS (mx P.L (P.sta X + P.con 0))) := (Deg.mat _ (s.add (c 0) le_rfl)).chi
      have d2 : Deg 4 (chiS (mx P.L (chiS (mx P.L (P.sta X + P.con 0)) + P.con 1))) := (Deg.mat _ (d1.add (c 1) (by norm_num))).chi
      exact d2.add (c 2) (by norm_num)
  exact totalDegree_finsetSum_le fun j _ => (totalDegree_smul_le _ _).trans ((m _).trans (d _ _))
noncomputable def ev (w : Fin k → F2) (s : St ι (MvPolynomial (Fin k) F2)) : St ι F2 := fun a b => eval w (s a b)
theorem ev_mx (w : Fin k → F2) (f : St ι F2 ≃+ St ι F2) (s) : ev w (mx f s) = f (ev w s) := by
  have := add_form f.toAddMonoidHom (ev w s)
  funext a b
  simp [ev, mx, mat, ← (show _ = f (ev w s) from this), Finset.sum_apply, mul_comm]
theorem ev_side (w : Fin k → F2) : ev w (P.side false) = In P.L.toEquiv (P.sta w) ∧
    ∀ o : Fin 4, (∀ o', w (P.ρ (.inr (.inl o'))) = if o = o' then 1 else 0) → ev w (P.side true) = Fw P.L.toEquiv P.RC o (P.sta w) := by
  have a : ∀ s t : St ι _, ev w (s + t) = ev w s + ev w t := fun s t => by funext a b; simp [ev]
  have c : ∀ s : St ι _, ev w (chiS s) = chiS (ev w s) := fun s => by funext a b; simp [ev, chiS, chi]
  have i : ∀ s : St ι _, ev w (chiInvS s) = chiInvS (ev w s) := fun s => by funext a b; simp [ev, chiInvS, chiInv, chi]
  have x : ev w (P.sta X) = P.sta w := by funext a b; simp [ev, sta]
  refine ⟨by rw [side, ev_mx, i, x]; rfl, fun o h => ?_⟩
  have d : ∀ d, ev w (P.con d) = P.RC (3 * o + d) := fun d => by funext a b; simp [ev, con, h]
  simp only [side, a, c, ev_mx, x, d]; rfl
theorem ev_gate (w : Fin k → F2) (z) : eval (up w) (P.gate (some z)) = (P.sg (ev w (P.side z.1))).get z.2 := by
  refine Eq.trans ?_ (add_form (P.val z.2) _)
  simp only [gate, map_sum, smul_eval]
  refine sum_congr rfl fun j _ => ?_
  rw [Algebra.smul_def, mul_comm, eval_map, ev, eval₂_comp (algebraMap F2 K) w]; rfl
theorem get_inj {s t : NodeRounds.St B K Rt Cp} (h : ∀ z, s.get z = t.get z) : s = t :=
  Prod.ext (funext fun x => (algebraMap B K).injective (h (.inl x))) (funext fun x => h (.inr x))
end Kec
theorem lin_add (o) (a b : KS) : lin o (a + b) = lin o a + lin o b := by
  funext r x
  simp only [lin, FlatLedger.Gate.pi, rho, theta, par, Pi.add_apply, sum_add_distrib]; ring
/-- Keccak-p[1600, 12], for any places in the row and any reading of the state. -/
noncomputable def keccak {k : ℕ} (ρ : (KI × ZMod 5) ⊕ Fin 4 ⊕ Unit ↪ Fin k) (sg : KS ≃+ NodeRounds.St B K Rt Cp) : Kec B K KI Rt Cp k :=
  ⟨⟨kL, lin_add kOff⟩, rcs 3, ρ, sg⟩
theorem keccak_p {k : ℕ} (ρ : _ ↪ Fin k) (sg : KS ≃+ NodeRounds.St B K Rt Cp) (s) : (keccak ρ sg).p (sg s) = sg (perm 3 s) :=
  perm_eq_run (q := 3) (by omega) s ▸ congrArg (fun x => sg (run kL (rcs 3) x 12)) (sg.symm_apply_apply s)

variable {J I A1 A2 T2 E σ Q : Type} [Fintype B] [Fintype K] [Fintype J] [Fintype I] [Fintype A1] [Fintype A2] [Fintype T2]
  [Fintype E] {S : Sys F2 B K J I A1 A2 T2 E σ Q}
namespace Kec
variable (P : Kec B K ι Rt Cp S.k) (g : Option (Bool × (Rt ⊕ Cp)) → Fin S.m) (hg : ∀ x, S.gate (g x) = P.gate x)
noncomputable def gp : (Fin 4 × Fin 4) ⊕ Fin 3 × (Rt ⊕ Cp) → Fin 4 → Fin S.m → K
  | .inl (o, o') => Pi.single o (Pi.single (g none) (if o = o' then -1 else 0))
  | .inr (o, z) => Pi.single o.castSucc (Pi.single (g (some (true, z))) 1) - Pi.single o.succ (Pi.single (g (some (false, z))) 1)
noncomputable def upw : (Fin 4 × Fin 4) ⊕ Fin 3 × (Rt ⊕ Cp) → Fin 4 → Fin S.k → K
  | .inl (o, o') => Pi.single o (Pi.single (P.ρ (.inr (.inl o'))) 1)
  | .inr _ => 0
include hg in
theorem eqs (w : Fin 4 → Fin S.k → F2) : (∀ e, ∑ r, S.form (gp g e r) (P.upw e r) (up (w r)) = 0) ↔
    (∀ o o', w o (P.ρ (.inr (.inl o'))) = if o = o' then 1 else 0) ∧
    Junction P.L.toEquiv P.RC 3 fun o => P.sta (w (Fin.ofNat 4 o)) := by
  rw [Sum.forall, Prod.forall, Prod.forall]
  refine (and_congr_left' (forall₂_congr fun o o' => ?_)).trans (and_congr_right fun h => ?_)
  · rw [← (algebraMap F2 K).injective.eq_iff]
    simp only [Sys.form, gp, upw, Pi.single_apply, ite_apply, Pi.zero_apply, ite_mul, zero_mul, sum_add_distrib,
      sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, if_true, hg, gate, map_one, mul_one, one_mul, up]
    split_ifs
    exacts [by rw [map_one, neg_add_eq_zero, eq_comm], by rw [map_zero, zero_add]]
  · have : ∀ o : Fin 3, (∀ z, ∑ r, S.form (gp g (.inr (o, z)) r) (P.upw (.inr (o, z)) r) (up (w r)) = 0) ↔
        P.L (Fw P.L.toEquiv P.RC o (P.sta (w o.castSucc))) = chiInvS (P.sta (w o.succ)) := fun o => by
      simp only [Sys.form, gp, upw, Pi.sub_apply, sub_mul, sum_sub_distrib, Pi.single_apply, ite_apply, Pi.zero_apply, ite_mul,
        zero_mul, sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, if_true, hg, one_mul, add_zero, ev_gate, sub_eq_zero,
        (P.ev_side _).1, (P.ev_side _).2 _ (h _)]
      rw [← P.L.eq_symm_apply, ← P.sg.injective.eq_iff]
      exact ⟨get_inj, fun e z => congrArg (St.get · z) e⟩
    simp only [this, Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
    exact ⟨fun a o ho => by interval_cases o; exacts [a.1, a.2.1, a.2.2], fun a => ⟨a 0 (by omega), a 1 (by omega), a 2 (by omega)⟩⟩
/-- 1 + 2(|Rt| + |Cp|) gates of degree at most 4 hold the permutation. -/
noncomputable def holds : Holds (H := Empty) S P.p Empty.elim (Fin 4) ((Fin 4 × Fin 4) ⊕ Fin 3 × (Rt ⊕ Cp)) where
  gp := gp g
  upw := P.upw
  r0 := 0
  inp w := (P.sg (In P.L.toEquiv (P.sta w)), w (P.ρ (.inr (.inr ()))))
  gi z := (0, g (some (false, z)))
  go z := (3, g (some (true, z)))
  gd := Empty.elim
  one := g none
  one_eq := hg none
  sound w h := by
    obtain ⟨a, b⟩ := (P.eqs g hg w).mp h
    refine ⟨fun z => ?_, fun h => h.elim⟩
    simp only [hg, ev_gate, (P.ev_side _).1, (P.ev_side _).2 _ (a _), true_and, p, AddEquiv.symm_apply_apply]
    exact congrArg (fun s => (P.sg s).get z) ((call_iff _ _ 3 _ _).mp ⟨_, b, rfl, rfl⟩)
  complete z := by
    obtain ⟨r, a, b, -⟩ := (call_iff P.L.toEquiv P.RC 3 (P.sg.symm z.1) _).mpr rfl
    let w : Fin 4 → Fin S.k → F2 := fun o => Function.extend P.ρ
      (Sum.elim (fun j => r o j.1 j.2) (Sum.elim (fun o' => if o = o' then 1 else 0) fun _ => z.2)) 0
    have s : ∀ o, P.sta (w o) = r o := fun o => by funext a b; exact P.ρ.injective.extend_apply _ _ _
    refine ⟨w, (P.eqs g hg w).mpr ⟨fun o o' => P.ρ.injective.extend_apply _ _ _, fun o ho => ?_⟩,
      Prod.ext (by simp only [s]; exact (congrArg P.sg b).trans (by simp)) (P.ρ.injective.extend_apply _ _ _)⟩
    simp only [s]
    interval_cases o
    exacts [a 0 (by omega), a 1 (by omega), a 2 (by omega)]
end Kec
end LoggedLedger
