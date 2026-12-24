import LayoutCheckers.CellWitnessSoundness
import LayoutCheckers.GateTableBlake3Soundness
/-! From a layout to a witness of the circuit file, with Boolean tests as the only hypotheses. -/
namespace LayoutChecks
open TowerField RowChecker CompiledCircuits Leaf Bits
/-- the words M_6 and M_7 of block 0 are zero on the layout's rows -/
def zeroOk (D : Nat → List (Nat × K)) (b : ByteArray) : Bool :=
  let R := tabF (parse b); hasR R (index R) ⟨[], kl (D 174)⟩ && hasR R (index R) ⟨[], kl (D 175)⟩
/-- w is a witness for the file c, with public words x and constant id: block constraints with the real BLAKE3
compression, glue constraints, and the words (1, x_1, …, x_4, id) of block 0 -/
structure FileWit (c : ByteArray) (id : Nat) (x w : Nat → K) : Prop where
  one : w 168 = 1#64
  blocks : ∀ I, wd c 1 + I < wd c 2 → BK RealLg (blk w I)
  glue : (glueC c).Sat w
  pub : ∀ i < 4, w (169 + i) = x i
  id : w 173 = .ofNat 64 id
variable {D H} {c b : ByteArray} {Cn id : Nat} {sel : Bool} {cell x : Nat → K}
theorem file_sound (h : leOk Cn D H c b sel id = true) (g : gateOk b (parse b) sel = true)
    (R : Rel b (parse b) sel Cn cell x) : FileWit c id x (wit D H (ext b (parse b) sel Cn cell)) :=
  let ⟨a1, a2, a3, a4, a5⟩ := le_sound h (fun W => gate_sound b _ sel W g) R
  ⟨a1, a2, a3, a4, a5⟩
theorem file_zero (z : zeroOk D b = true) (R : Rel b (parse b) sel Cn cell x) :
    wit D H (ext b (parse b) sel Cn cell) 174 = 0#64 ∧ wit D H (ext b (parse b) sel Cn cell) 175 = 0#64 := by
  simp only [zeroOk, Bool.and_eq_true] at z
  have hh := has_ok (i := index (tabF (parse b))) R.glue
  have E : ∀ {j}, j < 190 → hasR (tabF (parse b)) (index (tabF (parse b))) ⟨[], kl (D j)⟩ = true → wit D H (ext b (parse b) sel Cn cell) j = 0#64 :=
    fun {j} p e => (if_neg (by simp [free]; omega)).trans
      (congrArg T.c0 ((holds_eq _ _ []).1 (hh _ (by rw [eqR, List.append_nil]; exact e))))
  exact ⟨E (by omega) z.1, E (by omega) z.2⟩
end LayoutChecks
#print axioms LayoutChecks.file_sound
#print axioms LayoutChecks.file_zero
