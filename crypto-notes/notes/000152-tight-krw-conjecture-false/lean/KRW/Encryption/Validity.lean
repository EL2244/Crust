import KRW.Encryption.Scheme
import KRW.Certificates.Certifiable

/-! # A puzzle is short, and its secret key certifies its plaintext -/

noncomputable section

namespace KRW

open Complexity Matrix Measure

variable {l t : ℕ}

theorem lg_len_puzzle (ht : 2 ≤ t) (hl : l ≤ t) : lg (len (Puzzle l t)) ≤ 4 * lg t := by
  have bound : len (Puzzle l t) ≤ t ^ 4 := calc
    _ = l * l + t * l + (l * t + t * t) := by simp
    _ ≤ t * t + t * t + (t * t + t * t) := by gcongr
    _ = 2 * 2 * t * t := by ring
    _ ≤ t * t * t * t := by gcongr
    _ = t ^ 4 := by ring
  exact_mod_cast lg_le_of_le_pow bound

/-- Guess `R`, and check that `R U = B` and `Z = R Y + μ I`. -/
theorem certifiable_holds (ht : 2 ≤ t) (hl : l ≤ t) (b : Bool) : Certifiable (11 * lg t) fun χ : Puzzle l t => χ.Holds b := by
  have x := IsProj.id (α := Puzzle l t × Matrix (Fin t) (Fin l) F2)
  have dim : lg (Fintype.card (Fin l)) ≤ lg t := by simpa using lg_mono hl
  have size {n : ℕ} (hn : n ≤ t) : lg (len (Matrix (Fin t) (Fin n) F2)) ≤ lg t + lg t := by
    simpa using (lg_mul_le t n).trans (add_le_add le_rfl (lg_mono hn))
  have RU := (Computes.proj (M := depth) x.snd).matMul dim (.proj (isProj_val x.fst.fst.fst))
  have RY := (Computes.proj (M := depth) x.snd).matMul dim (.proj x.fst.snd.fst)
  have key := Decides.eq (size hl) RU ((Computes.proj x.fst.fst.snd).mono RU.nonneg)
  have text := Decides.eq (size le_rfl) ((Computes.proj x.fst.snd.snd).mono RU.nonneg) (RY.add_const (toF2 b • 1))
  refine ((Certifiable.of_witness (key.and text)).mono (by linarith [one_le_lg ht])).congr fun χ => ⟨?_, fun h => ?_⟩
  · rintro ⟨R, key, text⟩
    dsimp only at key text
    simpa [Puzzle.Holds, Encrypts, Puzzle.key, ← key, Matrix.mul_assoc R] using text
  · exact ⟨χ.key, by simp [Puzzle.key, Matrix.mul_assoc], h⟩

theorem certifiable_valid (ht : 2 ≤ t) (hl : l ≤ t) : Certifiable (12 * lg t) (Puzzle.Valid (l := l) (t := t)) :=
  (((certifiable_holds ht hl false).or (certifiable_holds ht hl true)).mono (by linarith [one_le_lg ht])).congr
    fun _ => Bool.exists_bool.symm

end KRW
