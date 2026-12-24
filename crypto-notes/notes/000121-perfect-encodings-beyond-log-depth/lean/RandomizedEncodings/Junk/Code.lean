import RandomizedEncodings.Junk.Lines
import Shared.Algebra.Fields.Defs

/-! # A locally decodable code for the wires of a layer

Put `2 ^ d` wires on the corners of a cube, take their multilinear extension over a field of about `d` elements, and
make it homogeneous by a further variable. -/

noncomputable section

namespace RandomizedEncodings

open Complexity Finset MvPolynomial

theorem IsFamily.mono {Y Ω N : Type} [Fintype Ω] {q : Ω → Y → F2} {v : N → Y → F2} {n n' r r' : ℕ}
    (h : IsFamily q n r v) (hn : n ≤ n') (hr : r ≤ r') : IsFamily q n' r' v :=
  ⟨h.nonempty, h.card_le.trans (Nat.pow_le_pow_right two_pos hn), fun i =>
    let ⟨s, A, B, hs, h⟩ := h.represents i
    ⟨s, A, B, hs.trans (Nat.mul_le_mul_right s hr), h⟩⟩

namespace Junk

variable (F : Type) [Field F] {d : ℕ}

/-- A corner of the cube, in homogeneous coordinates. -/
def corner (c : Fin d → Bool) : Option (Fin d) → F := fun l => l.elim 1 fun l => if c l then 1 else 0

/-- A homogeneous polynomial of degree `e + d` that is `1` at the corner `c` and `0` at the others. -/
def cornerPoly (e : ℕ) (c : Fin d → Bool) : MvPolynomial (Option (Fin d)) F :=
  X none ^ e * ∏ l, if c l then X (some l) else X none - X (some l)

theorem isHomogeneous_cornerPoly (e : ℕ) (c : Fin d → Bool) : (cornerPoly F e c).IsHomogeneous (e + d) := by
  have linear (l : Option (Fin d)) : (X l : MvPolynomial (Option (Fin d)) F).IsHomogeneous 1 := isHomogeneous_X F l
  have factors := IsHomogeneous.prod univ
    (fun l => if c l then (X (some l) : MvPolynomial (Option (Fin d)) F) else X none - X (some l)) (fun _ => 1)
    fun l _ => by
      split_ifs
      exacts [linear _, (linear _).sub (linear _)]
  simpa [cornerPoly] using ((linear none).pow e).mul factors

theorem eval_cornerPoly (e : ℕ) (c c' : Fin d → Bool) :
    eval (corner F c') (cornerPoly F e c) = if c = c' then 1 else 0 := by
  have factor (l : Fin d) : eval (corner F c') (if c l then X (some l) else X none - X (some l)) =
      if c l = c' l then 1 else 0 := by
    cases c l <;> cases h : c' l <;> simp [corner, h]
  simp only [cornerPoly, map_mul, map_prod, factor, Fintype.prod_boole, _root_.funext_iff]
  simp [corner]

end Junk

open Junk in
/-- Any `2 ^ d` predicates are represented, with a loss of a factor `2 d`, by `2 ^ O(d²)` sums of them. -/
theorem exists_code {Y N : Type} [Fintype N] (v : N → Y → F2) {d : ℕ} (hd : 1 ≤ d) (hN : Fintype.card N ≤ 2 ^ d) :
    ∃ (Ω : Type) (_ : Fintype Ω) (q : Ω → Y → F2),
      IsFamily q (d * (d + 1)) (2 * d) v ∧ ∀ ω, q ω ∈ Submodule.span F2 (Set.range v) := by
  classical
  obtain ⟨name⟩ : Nonempty (N ↪ (Fin d → Bool)) := Function.Embedding.nonempty_of_card_le (by simpa using hN)
  obtain ⟨F, _, _, _, hF⟩ : ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : Algebra F2 F),
      Fintype.card F = 2 ^ (Nat.log 2 d + 1) :=
    ⟨GaloisField 2 _, inferInstance, inferInstance, inferInstance, GaloisField.fintype_card 2 _ (Nat.succ_ne_zero _)⟩
  have large : d < Fintype.card F := hF ▸ Nat.lt_pow_succ_log_self one_lt_two d
  have small : 2 ^ Nat.log 2 d ≤ d := Nat.pow_log_le_self 2 (by omega)
  obtain ⟨χ, hχ⟩ := Module.Projective.exists_dual_eq_one F2 (one_ne_zero (α := F))
  let M (i : N) := cornerPoly F (Fintype.card F - 1 - d) (name i)
  let P (y : Y) := ∑ i, C (algebraMap F2 F (v i y)) * M i
  have homogeneous (y : Y) : (P y).IsHomogeneous (Fintype.card F - 1) := by
    rw [show Fintype.card F - 1 = Fintype.card F - 1 - d + d by omega]
    exact .sum _ _ _ fun i _ => (isHomogeneous_cornerPoly F _ _).C_mul _
  have symbol (x : Option (Fin d) → F) (y : Y) : χ (eval x (P y)) = ∑ i, χ (eval x (M i)) * v i y := by
    simp only [P, map_sum, map_mul, eval_C, ← Algebra.smul_def, map_smul]
    exact sum_congr rfl fun i _ => mul_comm _ _
  refine ⟨Unit × (Option (Fin d) → F), inferInstance, fun ω y => χ (eval ω.2 (P y)),
    ⟨⟨((), 0)⟩, ?_, fun i => ?_⟩, fun ω => ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fun, Fintype.card_option, Fintype.card_fin, one_mul,
      hF, ← pow_mul]
    exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self.trans_le small))
  · obtain ⟨s, A, B, hs, h⟩ := reedMuller_represents P homogeneous (fun _ : Unit => χ.toAddMonoidHom) ()
      (x := corner F (name i)) fun h => one_ne_zero (α := F) (congrFun h none)
    have at_corner (y : Y) : χ (eval (corner F (name i)) (P y)) = v i y := by
      simp [symbol, M, eval_cornerPoly, apply_ite χ, hχ]
    refine ⟨s, A, B, hs.trans (Nat.mul_le_mul_right s ?_), fun y => at_corner y ▸ h y⟩
    rw [Fintype.card_unit, hF]
    omega
  · exact (Submodule.mem_span_range_iff_exists_fun F2).2
      ⟨fun i => χ (eval ω.2 (M i)), funext fun y => by simp [symbol, Finset.sum_apply]⟩

end RandomizedEncodings
