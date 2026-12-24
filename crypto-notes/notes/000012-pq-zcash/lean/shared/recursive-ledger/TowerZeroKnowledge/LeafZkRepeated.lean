import TowerZeroKnowledge.SeededLeafZk
import TowerZeroKnowledge.RepeatedWordsZk
/-! nlK when hidden words are long-lived and repeat (resets, clones, a fixed wallet key). -/
open Finset Classical HashProofs HashProofs.CompileCore
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
namespace TowerProofs.CellTableRel
open PT CosetLeafHiding TowerField
attribute [local irreducible] instFintypeQ
variable {Cell Msg S D R V IM Dat Ky X Ix : Type} [Fintype Cell] [Fintype D] [AddCommGroup D] [Fintype R] [AddCommGroup R] [Fintype V] [AddCommGroup V] [Fintype IM] [Inhabited IM] [Fintype Dat] [Fintype Ky] [AddCommGroup Ky]
  [Fintype Ix] {c c' : Coin Cell} {cb NI ZN H nr : ℕ} (inst : ℕ → ℕ) {G : ℕ → ℕ → ℕ → Lc} {o t nb r As gq mx j2 xq : ℕ} {mk : ℕ → ℕ → Prop}
  (dK : Msg → ℕ → TowerProofs.Q) (dG : Msg → ℕ → TowerField.K) (dF : Msg → ℕ → F16) (dU : S → ℕ → F16) (d0 : S → fix TowerProofs.Q 64)
/-- Each request names a hidden word ix r, drawn once. Two requests under one word agree in (seed, fresh, d) on at most C of its values: none if the known word differs, or if the seed is hidden and d differs;
for a reused hidden fresh C counts the values on which d collides (a property of the fixed function, taken as a hypothesis). -/
theorem nlR (s : Shp c c' cb NI ZN H nr G o t nb r As gq mx j2 mk) {enc : List TowerProofs.Q → Msg} (hd : ∀ m, dK (enc m) = (m.getD · 0)) (eG eF eS) (hD : Fintype.card D = 2 ^ 256) {b : ℕ} :
    let N := nlQ c cb NI ZN H nr inst G o xq mx; let P := s.P dK dG dF dU d0
    ∀ (T : Ky → D × V → P.Col) (h : P.Req N mk X → Bool) (y : P.Req N mk X → D) (dat : Fin (b + 1) → P.Col × D × V → D × Dat) (dec : (IM → D × R) →+ Ky × P.Ms N mk × (Fin P.n → D × V)) (off : P.Req N mk X → _) St,
      Function.Surjective dec → ∀ (d : _ → D → Dat) z0 (ix : _ → Ix) (C : ℝ) A q n, let m := fun r x => ((two (h r) (y r) x).1, (two (h r) (y r) x).2, d r x)
      1 ≤ C → Bd A q n → Sep (fun r s => ix r = ix s → pr (fun x => m r x = m s x) ≤ C * (Fintype.card D : ℝ)⁻¹) A [] →
      (P.lf (c := 0) N mk (Q.of 2) (J1 cb nr) (range j2) enc dK eG eF eS (fun x => (finProdFinEquiv.symm x).1) T (fun _ _ x => (x, z0)) (fun r x _ => m r x) dat (fun r g => dec g + off r) St).advL ix A ≤
        n * (5 * q + n * (C + 1 + (2 * Fintype.card IM + t * 2 ^ nb * (b + 1)))) / 2 ^ 256 := by
  intro N P T h y dat dec off St ud d z0 ix C A q n m c1 bd sp
  refine (Lf.zkL (m := m) (fun _ _ _ => rfl) (fun r a b e => two_inj _ _ (Prod.ext (congrArg (·.1) e) (congrArg (·.2.1) e))) ix c1 bd sp).trans
    ((add_le_add le_rfl (((nlK inst dK dG dF dU d0 s hd eG eF eS hD).2 T h y dat dec off St ud).2 d z0 A q n bd)).trans (le_of_eq ?_))
  rw [hD]; push_cast; ring
#print axioms nlR
end TowerProofs.CellTableRel
