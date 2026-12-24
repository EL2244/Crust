import Join.NodeByteLayout
import Join.LayoutHypotheses
import Join.StrataDraw
/-! Rows on another binary basis of the polynomials, and last coins with an order. -/
open Finset Classical Matrix
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace LoggedLedger
open TapeTheorems TapeTheorems.NodeRounds
variable {B K J I A1 A2 T2 E σ Q : Type} [Field B] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [IsScalarTower F2 B K]
  [Fintype J] [Fintype I] [Fintype A1] [Fintype A2] [Fintype T2] [Fintype E] {k : ℕ}
variable (B) in
noncomputable def upL (A : Matrix (Fin k) (Fin k) F2) : (Fin k → K) →ₗ[B] Fin k → K := (A.map (algebraMap F2 K)).mulVecLin.restrictScalars B
noncomputable def dn (A : Matrix (Fin k) (Fin k) F2) (U : Fin k → K) : Fin k → K := U ᵥ* A.map (algebraMap F2 K)
noncomputable def sbs (A : Matrix (Fin k) (Fin k) F2) : MvPolynomial (Fin k) K →ₐ[K] MvPolynomial (Fin k) K :=
  MvPolynomial.bind₁ fun n => ∑ m, .C (algebraMap F2 K (A n m)) * .X m
section
variable (A : Matrix (Fin k) (Fin k) F2) (U v : Fin k → K) (g : MvPolynomial (Fin k) K)
theorem dn_dot : ∑ n, dn A U n * v n = ∑ n, U n * upL B A v n := (dotProduct_mulVec _ _ _).symm
theorem dn_zero : dn A (0 : Fin k → K) = 0 := zero_vecMul _
theorem sub_eval : MvPolynomial.eval v (sbs A g) = MvPolynomial.eval (upL B A v) g :=
  (MvPolynomial.eval₂Hom_bind₁ _ _ _ _).trans (congrArg (MvPolynomial.eval · g) (funext fun n => by simp [upL, mulVec, dotProduct]))
theorem sub_deg : (sbs A g).totalDegree ≤ g.totalDegree := by
  rw [g.as_sum, map_sum, ← g.as_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun s m => le_trans ?_ (MvPolynomial.le_totalDegree m)
  rw [sbs, MvPolynomial.bind₁_monomial]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact (MvPolynomial.totalDegree_finsetProd _ _).trans (sum_le_sum fun n _ => (MvPolynomial.totalDegree_pow _ _).trans (mul_le_of_le_one_right'
    (MvPolynomial.totalDegree_finsetSum_le fun _ _ => (MvPolynomial.totalDegree_mul _ _).trans (by simp))))
theorem up_up (A : (Matrix (Fin k) (Fin k) F2)ˣ) : upL B A.1 (upL B A⁻¹.1 v) = v := by
  simp [upL, ← Matrix.map_mul, -Matrix.coe_units_inv]
theorem up_rows {X : Type} [Fintype X] (c : X → K) (W : X → Fin k → F2) :
    upL B A (fun n => ∑ x, c x * algebraMap F2 K (W x n)) = fun n => ∑ x, c x * algebraMap F2 K ((A *ᵥ W x) n) := by
  funext n
  simp only [upL, LinearMap.restrictScalars_apply, mulVecLin_apply, mulVec, dotProduct, map_apply, map_sum, map_mul, mul_sum]
  exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _)
end
attribute [irreducible] upL dn sbs
variable (S : NodeRounds.Sys F2 B K J I A1 A2 T2 E σ Q) (A : Matrix (Fin S.k) (Fin S.k) F2)
/-- S reads the entries A v of a row whose coefficients on the monomials are v. -/
noncomputable abbrev rebase : NodeRounds.Sys F2 B K J I A1 A2 T2 E σ Q :=
  {S with gate := fun j => sbs A (S.gate j), U := fun c e a b => dn A (S.U c e a b), pk := fun c b m t => dn A (S.pk c b · t) m}
theorem rebase_ok (h : S.OK) : (rebase S A).OK := {h with deg := fun j => (sub_deg _ _).trans (h.deg j)}
theorem rebase_eq (W c) : (∀ Γ y, (rebase S A).Eqs W c Γ y ↔ S.Eqs (fun x => A *ᵥ W x) c Γ y) ∧
    (rebase S A).word W c = S.word (fun x => A *ᵥ W x) c := by
  have e : ∀ a b, upL B A ((rebase S A).cell W c a b) = S.cell (fun x => A *ᵥ W x) c a b := fun a b => up_rows A _ W
  refine ⟨fun Γ y => ?_, funext₂ fun a t => ?_⟩ <;> simp only [Sys.Eqs, Sys.form, Sys.word, dn_dot (B := B), sub_eval (B := B), e]
/-- A test on the gates of rebase S A is one on the gates of S, at the entries. -/
noncomputable def HLin.entries {Rc V : Type} {P} (t : HLin (gates (rebase S A)) (Rc := Rc) (V := V) (B := B) P) (va : Fin S.k → (V → B) →ₗ[B] K)
    (h : ∀ r w s, upL B A (fun n => (t.va r w n).ev s) = fun n => va n s) : HLin (gates S) P :=
  {t with va := fun _ _ n => (va n, 0)
          iff := fun r s => by
            rw [← t.iff]; simp only [gates, sub_eval (B := B), h]; simp only [Af.ev, add_zero]}
/-- A last coin: t strata in the order of the draw. -/
structure Drw (t : ℕ) (fac : ℝ) where
  Ω : Type
  [fin : Fintype Ω] [inh : Inhabited Ω]
  coin : Ω → ClaimLayer.Coin7 (Fin 64) (Fin 1024) t
  near : ClaimLayer.Near coin fac
  st : Ω → Fin t ↪ Fin 64
  all : ∀ ω a, a ∈ (coin ω).1.1 ↔ ∃ q, st ω q = a
attribute [instance] Drw.fin Drw.inh
namespace Drw
variable {t : ℕ} {fac : ℝ} (d : Drw t fac)
def op (ω : d.Ω) (q : Fin t) := (d.st ω q, (d.coin ω).2 (d.st ω q))
def en (ω : d.Ω) (q : Fin t) : ℕ := finProdFinEquiv (d.op ω q)
theorem en_inj (ω) : Function.Injective (d.en ω) := fun _ _ e => (d.st ω).injective (Prod.mk.inj (finProdFinEquiv.injective (Fin.ext e))).1
theorem cov (f : 0 ≤ fac) {D : Type} (pt : Fin 64 × Fin 1024 ↪ D) {Θ : ℕ} (G : Finset D) (h : #G ≤ Θ) :
    AllButCoins.AllBut (fac * (Θ / 65536) ^ t) fun ω => ¬ ∀ q, pt (d.op ω q) ∈ G := by
  have := @cov_draw _ _ _ _ _ _ _ d.fin _ pt d.coin _ f (by convert d.near) (fun ω q => pt (d.op ω q))
    (fun ω a m => by obtain ⟨q, rfl⟩ := (d.all ω a).mp m; exact ⟨q, rfl⟩) _ G h
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at this
  exact this.le (le_of_eq (by norm_num))
open ApprovalProof.Draw in
/-- The swap list on words of 32 bits, low bits of words of 16. -/
noncomputable def swap (h : t ≤ 63) (f : 1 + 1 / 2 ^ 20 ≤ fac) : Drw t fac :=
  ⟨_, filled (N := 2 ^ 32) shift (h.trans (by decide)) (Fin.modNat : Fin (64 * 1024) → _), fun a => (nearStrata _ _ _ (near_low _ _) le_rfl le_rfl h a).trans
    (by gcongr), fun ω => ⟨_, str_inj shift (h.trans (by decide)) ω.1.1⟩, fun _ _ => by simp [filled]⟩
end Drw
end LoggedLedger
