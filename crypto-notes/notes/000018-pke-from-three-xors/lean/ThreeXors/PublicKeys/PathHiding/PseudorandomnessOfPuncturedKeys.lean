import ThreeXors.PublicKeys.PathHiding.TreePrograms
import Foundations.Prob.Beside

/-! # The co-path of a pseudorandom tree

If both maps of a tree program are pseudorandom generators, then for a uniform root the co-path of a leaf and the output
at that leaf are jointly pseudorandom (`pseudorandom_leaving`). This is the security of punctured keys in the tree of
Goldreich, Goldwasser and Micali. -/

open scoped Classical

noncomputable section

namespace Pke.Path

variable {K Out : Type} {P : Program K Out} {d s s' c : ℕ} {ε δ : ℝ}

namespace Program

/-- In a tree of depth zero the co-path is empty, and the output is that of the root. -/
private theorem copath_depth_zero (z : V 0) : (fun k => (P.leaving k z, P.value k z)) = fun k => (default, P.out k) :=
  funext fun _ => Prod.ext (Subsingleton.elim _ _) rfl

variable (P) in
/-- The co-path and the output for the leaf `b z`, as a function of the states `y` of the two children of the root. -/
private def below (b : F2) (z : V d) (y : F2 → K) : (Fin (d + 1) → K) × Out :=
  (Fin.cons (y (b + 1)) (P.leaving (y b) z), P.value (y b) z)

/-- The co-path and the output depend on the root only through its children. -/
private theorem copath_eq_below (b : F2) (z : V d) :
    (fun k => (P.leaving k (Fin.cons b z : V (d + 1)), P.value k (Fin.cons b z : V (d + 1)))) =
      fun k => P.below b z (P.next k) :=
  funext fun k => Prod.ext (leaving_cons k b z) (value_cons k b z)

variable [Bits K] [Bits Out]

private theorem isProj_cons :
    IsProj fun p : K × (Fin d → K) × Out => ((Fin.cons p.1 p.2.1 : Fin (d + 1) → K), p.2.2) := by fun_prop

/-- Adding the sibling to the co-path takes no gates. -/
private theorem hasCirc_below (b : F2) {z : V d} (h : HasCirc (fun k => (P.leaving k z, P.value k z)) c) :
    HasCirc (P.below b z) c :=
  isProj_cons.comp_circ ((((IsProj.apply (b + 1)).hasCirc (s := 0)).prodMk
    (h.comp_proj (IsProj.apply (δ := fun _ => K) b))).mono (by omega))

/-- The co-path and the output are computed with one step for each level and one evaluation of the output map. -/
theorem hasCirc_leaving (next : HasCirc P.next c) (out : HasCirc P.out c) (z : V d) :
    HasCirc (fun k => (P.leaving k z, P.value k z)) ((d + 1) * c) := by
  induction d with
  | zero => exact copath_depth_zero z ▸ (((IsProj.const _).hasCirc (s := 0)).prodMk out).mono (by omega)
  | succ d ih =>
    rw [← Fin.cons_self_tail z, copath_eq_below]
    exact ((hasCirc_below _ (ih _)).comp next).mono (add_one_mul _ c).ge

variable [Finite K] [Nonempty K] [Finite Out] [Nonempty Out]

/-- If the two children are uniform, one of them is revealed and the other is the root of a smaller tree. -/
private theorem pseudorandom_below (b : F2) {z : V d}
    (h : Pseudorandom s ε fun k => (P.leaving k z, P.value k z)) : Pseudorandom s ε (P.below b z) := by
  have children : (law fun y : F2 → K => (y (b + 1), y b)) = unif (K × K) :=
    (law_comp (law_restrict (e := ![b + 1, b]) (by revert b; decide)) fun y => (y 0, y 1)).trans
      (law_bijective (finTwoArrowEquiv K).bijective)
  have regroup := ((Equiv.prodAssoc ..).symm.trans
    ((Fin.consEquiv fun _ : Fin (d + 1) => K).prodCongr (.refl Out))).bijective
  exact ((h.unif_pair.comp_key children).map_proj isProj_cons (law_bijective regroup) :)

/-- The co-path and the output look uniform. Level by level, the two children of the node on the path are replaced by
uniform states. -/
theorem pseudorandom_leaving (next : Pseudorandom s ε P.next) (out : Pseudorandom s δ P.out)
    (nextCirc : HasCirc P.next c) (outCirc : HasCirc P.out c) (hs : s' + d * c ≤ s) (z : V d) :
    Pseudorandom s' (d * ε + δ) fun k => (P.leaving k z, P.value k z) := by
  induction d with
  | zero =>
    exact copath_depth_zero z ▸ (out.map_proj (f := fun o => (default, o)) (by fun_prop)
      (law_bijective (Equiv.uniqueProd Out _).symm.bijective)).mono (by omega) (by simp)
  | succ d ih =>
    rw [← Fin.cons_self_tail z, copath_eq_below]
    have root := next.coins_circ (hasCirc_below (z 0) (hasCirc_leaving nextCirc outCirc (Fin.tail z))) hs
    have lower := pseudorandom_below (z 0) (ih (le_trans (by rw [add_one_mul]; omega) hs) (Fin.tail z))
    exact Indist.mono (root.trans lower) le_rfl (by push_cast; linarith)

end Program

end Pke.Path
