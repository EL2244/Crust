import ThreeXors.PublicKeys.PathHiding.NodeProgramAndEncoding
import ThreeXors.PublicKeys.PathHiding.PseudorandomnessOfPuncturedKeys
import ThreeXors.PublicKeys.PathHiding.SimulationFromSiblings

/-! # The puncturable function

A generator that doubles its seed defines a tree of keys, as in the construction of Goldreich, Goldwasser and Micali.
The values at all its leaves are jointly pseudorandom (`Program.pseudorandom_value`). The tree gives the puncturable
function on groups that the node program needs (`keys`), and the value at the punctured group looks uniform given the
punctured key (`punc_indist`). -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 2048

namespace Pke.Path

variable {n u w h s s' c : ℕ} {ε δ : ℝ}

/-- Computing the value at a fixed leaf takes one step per level plus the output map. -/
theorem Program.hasCirc_value {K Y : Type} [Bits K] [Bits Y] {P : Program K Y} (next : HasCirc P.next c)
    (out : HasCirc P.out c) (z : V h) : HasCirc (P.value · z) ((h + 1) * c) :=
  (out.comp (hasCirc_treeLeaf next _)).mono (by rw [List.length_ofFn, add_one_mul, add_comm])

/-- The family of values at all leaves is pseudorandom. -/
theorem Program.pseudorandom_value {K Y : Type} [Bits K] [Finite K] [Nonempty K] [Bits Y] [Finite Y] [Nonempty Y]
    {P : Program K Y} (next : Pseudorandom s ε P.next) (out : Pseudorandom s δ P.out) (nextCirc : HasCirc P.next c)
    (outCirc : HasCirc P.out c) (le : s' + (2 * s' + 1) * ((h + 1) * c) ≤ s) :
    Pseudorandom s' (2 ^ h * (h * ε + δ)) fun k (z : V h) => P.value k z := by
  have less : s' + (2 * s' + 1) * (h * c) ≤ s := le_trans (by gcongr; omega) le
  clear le
  induction h with
  | zero =>
    exact (out.map_proj (f := fun y (_ : V 0) => y) (by fun_prop)
      (law_bijective (Equiv.funUnique (V 0) Y).symm.bijective)).mono (by omega) (by simp)
  | succ h ih =>
    -- Two uniform children are the roots of two independent trees of depth `h`.
    have halves := Pseudorandom.pi fun _ : F2 => ih (le_trans (by gcongr; omega) less)
    have lower := halves.uncurry.restrict (e := fun z : V (h + 1) => (z 0, Fin.tail z))
      (Fin.consEquiv fun _ => F2).symm.injective
    -- Each leaf has a small circuit in the two children, so these may be pseudorandom.
    have circ : LocalCirc (fun (y : F2 → K) (z : V (h + 1)) => P.value (y (z 0)) (Fin.tail z)) ((h + 1) * c) :=
      .pi fun z => ((hasCirc_value nextCirc outCirc (Fin.tail z)).comp_proj
        (IsProj.apply (δ := fun _ => K) (z 0))).localCirc
    have split (k : K) (z : V (h + 1)) : P.value k z = P.value (P.next k (z 0)) (Fin.tail z) := by
      rw [← value_cons, Fin.cons_self_tail]
    have one : ε ≤ 2 ^ (h + 1) * ε := le_mul_of_one_le_left next.nonneg (one_le_pow₀ one_le_two)
    simp only [split]
    refine (next.derive lower circ less).mono le_rfl ?_
    rw [ZMod.card]
    push_cast
    rw [pow_succ] at one ⊢
    linarith

namespace Pass

/-- A key of the puncturable function: a whole key, or the co-path of the group at which it is punctured. -/
abbrev Key (n u w : ℕ) : Type := Cut (V n) (V n) (u + w)

/-- The tree of keys, in which `double` expands a key into those of its two children. -/
def seeds (double : V n → F2 → V n) : Program (V n) (V n) := ⟨double, fun k => k⟩

/-- The puncturable function whose value at a group is the key at the corresponding leaf. -/
def keys (double : V n → F2 → V n) : Keys n u w (Key n u w) where
  leaf k g := (seeds double).value k (Fin.append g.1 g.2)
  value k g := ((seeds double).punctured (u + w)).value k (Fin.append g.1 g.2)
  whole := whole
  punc g k := cut (Fin.append g.1 g.2) ((seeds double).leaving k (Fin.append g.1 g.2)) 0
  value_whole _ := funext fun _ => Program.value_whole ..
  value_punc _ _ _ ne := Program.value_cut_leaving _ _ _ fun eq => ne ((Fin.appendEquiv u w).injective eq)

/-- Given the key punctured at `g`, the value at `g` is indistinguishable from a uniform string. -/
theorem punc_indist {double : V n → F2 → V n} (secure : Pseudorandom s ε double) (circ : HasCirc double c)
    (le : s' + (u + w) * c ≤ s) (g : Group u w) :
    (law fun k => ((keys double).punc g k, (keys double).leaf k g)) ≈[s', 2 * (u + w) * ε]
      law fun p : V n × V n => ((keys double).punc g p.1, p.2) := by
  let z : V (u + w) := Fin.append g.1 g.2
  -- On both sides, the co-path and the last key look uniform.
  have real := Program.pseudorandom_leaving (P := seeds double) secure .id circ IsProj.id.hasCirc le z
  have fresh := (real.map_proj IsProj.id.fst (law_fst fun L => L)).pair_unif (β := V n)
  have proj : IsProj fun p : (Fin (u + w) → V n) × V n => ((cut z p.1 0 : Key n u w), p.2) := by
    unfold cut
    fun_prop
  exact ((Indist.trans real fresh.symm).map_proj proj).mono le_rfl (by push_cast; linarith)

end Pass

end Pke.Path
