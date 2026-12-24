import Join.MessageTailTests
import Join.ProtocolRows
import Join.LayoutPadGates
import Join.HidingCompleteness
/-! For the laid system: knowledge at a certified row, completeness and hiding, for one object. -/
open Finset Polynomial Classical
set_option linter.unusedSectionVars false
namespace LoggedLedger.ApprovalProof
open ClaimLayer

variable {B L H D U I S J Je G0 Gp Wc Qc St Pt Ω : Type} {m : ℕ} [Field B] [Field L] [Algebra B L] [Fintype B]
  [Fintype L] [Fintype H] [Fintype D] [Fintype U] [Fintype I] [Fintype S] [Fintype J] [Fintype Je] [Fintype G0]
  [Fintype Gp] [Fintype Wc] [Fintype Qc] [Fintype St] [Fintype Pt] [Fintype Ω] [Nonempty (G0 ⊕ Gp)]
  (Y : Lay B L D I S J Je G0 Gp Wc Qc m) (κ : Module.Basis U B L) {x : I → B} {M : B[X]} (o : S ↪ L)
/-- The second coin: (θ, ε), (ζ, ξ). -/
abbrev Coin2 (L S J Je : Type) := ((S → L) × (Cl Je J → L)) × ((S ⊕ S ⊕ S → L) × L)
def Row.Errs (r : Row) (l1 l2 : ℕ) : Prop := Row.One { r with lam := l1 } ∧ max 2 (2 * r.s - 2) * 2 ^ l2 ≤ 2 ^ 128
instance (r : Row) (l1 l2 : ℕ) : Decidable (r.Errs l1 l2) := by unfold Row.Errs; infer_instance
/-- The plain set (no grinding): 133, 125, 125 bits; A = 101, e = 16; the plain bound gives 124 only. -/
def rowP : Row := { rowF with l := 37, η := 26, lam := 125 }
theorem rowP_errs : rowP.Errs 133 125 ∧ rowP.Exact ∧ (rowP.d, rowP.A, rowP.e) = (68, 101, 16) ∧ ¬ rowP.Errs 134 125 ∧
    ¬ rowP.Errs 133 126 ∧ ¬ Row.Exact { rowP with lam := 126 } ∧ ¬ rowP.Plain ∧ Row.Plain { rowP with lam := 124 } := by
  decide +kernel
namespace Lay
noncomputable def dl (θ : Coin2 L S J Je) : Cl Je J × S → L :=
  dstruct (Equiv.refl _) (fun q => (Y.τ.ψ (Y.tw q)).symm) θ.1
def chk (r : ∀ σ, Y.gates.Rs σ) (y : Cl Je J × S → L) (tl : Tail L S) (θ : Coin2 L S J Je) : Prop :=
  tests o (Y.gates.e r y) (Y.gates.f r y) (Y.gates.v r y) tl θ.2
noncomputable def tail (r : ∀ σ, Y.gates.Rs σ) (y : Cl Je J × S → L) : Tail L S := honT o (Y.gates.e r y) (Y.gates.f r y)

/-- Column knowledge for any a* = A > d + k, with its error terms. -/
theorem knows {η w d A l : ℕ} (eh : H ≃ Fin η) (ew : Rw D U ≃ Fin w) (pt : St × Pt ↪ B) (draw : Ω → Coin7 St Pt l)
    (hx : Function.Injective x) (hM : M.natDegree ≤ Fintype.card I) (hA : d + Fintype.card I < A)
    (deg : ∀ c, (Y.qb c).natDegree < Fintype.card (G0 ⊕ Gp)) {ε : ℕ → ℝ}
    (h0 : epsA (Fintype.card (St × Pt)) d A (Fintype.card B) η + Lam (Fintype.card (St × Pt)) d A *
      ∏ σ, ((2 * Fintype.card (G0 ⊕ Gp) + m - 1 : ℕ) : ℝ) / #(Y.Rs σ) ≤ ε 0)
    (h1 : ((max 2 (2 * Fintype.card S - 2) : ℕ) : ℝ) / Fintype.card L ≤ ε 1) (h2 : 0 ≤ ε 2) (cv : Cov pt draw A (ε 2)) :
    KnowsT Y.inner κ x M (hankel eh ew) d pt draw Y.dl (Y.chk o) A ε := by
  have e2 : (2 : ℝ) / Fintype.card L ≤ ε 1 := le_trans (by gcongr; exact_mod_cast le_max_left 2 _) h1
  have ev : Evades Y.dl (ε 1) := fun err he c => by
    have := evades_struct (Equiv.refl (Cl Je J × S)) (fun q => (Y.τ.ψ (Y.tw q)).symm) err he c
    exact (Pr_fst fun θ : (S → L) × (Cl Je J → L) => ∑ p, dstruct (Equiv.refl _) (fun q => (Y.τ.ψ (Y.tw q)).symm) θ p *
      err p = c).trans (le_trans (by convert this) e2)
  have k : Knows Y.inner κ x M (hankel eh ew) d pt draw Y.dl A ε :=
    ApprovalProof.knows Y.inner κ x M _ d pt draw Y.dl hx hM hA (hankel_univ eh ew) (prod_nonneg fun _ _ => by positivity)
      (le_trans (by positivity) h1) (by rwa [Fintype.card_congr eh, Fintype.card_fin]) (Y.sound deg) ev cv
  refine Knows.tail Y.inner κ x M _ d pt draw Y.dl (Y.chk o) k h2 fun r y tl nt => ?_
  have := tests_sound o (Y.gates.e r y) (Y.gates.f r y) (Y.gates.v r y) nt tl
  exact (Pr_snd (tests o (Y.gates.e r y) (Y.gates.f r y) (Y.gates.v r y) tl)).trans (le_trans (by convert this) h1)

variable {Y} (h : Y.OK) {G : Type} [Fintype G] (Γ : G → (Rw D U → B) →ₗ[B] (H → B)) {d : ℕ}
/-- Completeness for all coins: an honest tape passes the checks, with the tail that the parts fix. -/
theorem complete {w : Wc → B} (hw : Y.Rel w) (hx : Function.Injective x) (hM : M.natDegree ≤ Fintype.card I) (g r)
    (θ : Coin2 L S J Je) (T : Finset B) {z} (hz : z ∈ Tapes (H := H) Y.inner x M d (fill h hw)) :
    let v := view Y.inner κ x M Γ (fill h hw) g r (Y.dl θ) T z
    Y.chk o r v.1.y (Y.tail o r v.1.y) θ ∧ Clear Y.inner κ x d v.1 ∧ ∀ a : T, Fits Y.inner κ x M Γ v.1 a.1 (v.2 a) :=
  let ⟨_, _, _, c, f⟩ := ApprovalProof.complete Y.inner κ Γ (fill h hw) g r (Y.dl θ) T hx hM hz
  ⟨tests_hon o _ _ _ c.2.1 _, c, f⟩
/-- Zero knowledge for all coins: the view runs once through a set that reads no witness; so any two witnesses give one law. -/
theorem hides {w : Wc → B} (hw : Y.Rel w) (hx : Function.Injective x) (g r δ) (T : Finset B) (hT : ∀ ω, x ω ∉ T)
    (hd : d + 1 = Fintype.card I + #T) (hM : M.natDegree = Fintype.card I) (M0 : M ≠ 0) :
    Set.BijOn (view Y.inner κ x M Γ (fill h hw) g r δ T) (Tapes Y.inner x M d (fill h hw))
      (Views Y.inner κ x M Γ d g r δ T) := ApprovalProof.hides Y.inner κ Γ (fill h hw) g r δ T hx hT hd hM M0
end Lay
end LoggedLedger.ApprovalProof
