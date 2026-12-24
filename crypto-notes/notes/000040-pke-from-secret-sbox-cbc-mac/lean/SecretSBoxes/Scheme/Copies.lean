import SecretSBoxes.Circuits
import SecretSBoxes.Requirements
import Shared.Cryptography.OneWay.XorLemma
import Shared.Cryptography.Pseudorandom.NextBit

/-!
# Sums of independent copies (Lemma 7.2)

List the values of a random function at random inputs. If the function is slightly hard to predict, then so is each entry
of the list, given the inputs and the earlier entries. In a sum of many independent lists, the XOR lemma makes each entry
very hard to predict. By Yao's theorem that sum is pseudorandom.
-/

set_option synthInstance.maxSize 4096
noncomputable section
namespace SecretSBoxes
open Complexity Cryptography

variable {X : Type} [Bits X] [Finite X] [Nonempty X] {F : Law (X → F2)} {M m Z : ℕ}

/-- The earlier entries of the list are just examples. -/
theorem HardToPredict.next_entry {η : ℝ} (hard : HardToPredict F M Z η) (short : m ≤ M) (i : Fin m) :
    Unpredictable (((unif (Fin m → X)).prod F).map fun ω => ((ω.1, keepFirst i fun α => ω.2 (ω.1 α)), ω.2 (ω.1 i)))
      Z (1 - η) := by
  intro A small
  have errs := hard (fun p => A (Function.update (fun α => (p.1 (Fin.castLE short α)).1) i p.2,
      keepFirst i fun α => (p.1 (Fin.castLE short α)).2))
    (small.comp_proj (.prodMk (.update i (by fun_prop) (by fun_prop)) ((isProj_keepFirst i).comp (by fun_prop))))
  rw [le_sub_comm, ← Law.pr_not, Law.pr_map, Law.pr_prod']
  refine errs.trans_eq (Law.ex_congr _ fun f => ?_)
  have earlier (x : Fin m → X) (fresh : X) :
      (keepFirst i fun α => f (Function.update x i fresh α)) = keepFirst i fun α => f (x α) := funext fun α => by
    rcases eq_or_ne α i with rfl | other <;> simp [keepFirst, *]
  rw [unif_fun, Law.iid, Law.pr_pi_update _ i, ← Law.pi_map_comp (fun _ => unif X) (Fin.castLE_injective short), samples,
    ex_law, unif_fun]
  simp only [earlier, Function.update_self]
  rfl

/-- **Lemma 7.2.** If a function cannot be predicted with error below `1 / l`, then a sum of `2 L l` copies of it is
pseudorandom at level `L`. -/
theorem HardToPredict.sum_of_copies {l L ν : ℕ} (hard : HardToPredict F M Z (1 / l)) (l_pos : 0 < l) (L_pos : 0 < L)
    (examples : m ≤ M) (short : m ≤ 2 ^ L) (enough : 2 * L * l ≤ ν) (few : ν ≤ 2 ^ L) (room : (2 ^ L) ^ 22 ≤ Z) :
    PseudorandomGiven (((unif (Fin ν → Fin m → X)).prod (F.iid (Fin ν))).map
      fun ω => (ω.1, fun α => ∑ h, ω.2 h (ω.1 h α))) (2 ^ L) (1 / 2 ^ L) := by
  have decay := never_happens_le l_pos enough
  have two_le : 2 ≤ 2 ^ L := Nat.pow_le_pow_right two_pos L_pos
  rw [pow_mul', show (2 : ℝ) ^ L = (2 ^ L : ℕ) by simp] at decay
  rw [show (2 : ℝ) ^ L = (2 ^ L : ℕ) by simp]
  generalize 2 ^ L = Q at *
  have Q_pos : (0 : ℝ) < Q := Nat.cast_pos.2 (by omega)
  have size : (Q ^ 3) ^ 2 * (Q + 1 + ν * m + 1) + ((Q ^ 3) ^ 2 + 2) ^ 3 ≤ Z := by
    have sixth : Q ≤ Q ^ 6 := Nat.le_self_pow (by omega) Q
    have twelfth : Q ^ 2 ≤ Q ^ 12 := Nat.pow_le_pow_right (by omega) (by omega)
    have sums : Q + 1 + ν * m + 1 ≤ 2 * Q ^ 12 := by
      linarith [Nat.mul_le_mul few short, Nat.mul_le_mul_right Q two_le]
    calc _ ≤ (Q ^ 3) ^ 2 * (2 * Q ^ 12) + ((Q ^ 3) ^ 2 + Q ^ 6) ^ 3 :=
          Nat.add_le_add (Nat.mul_le_mul_left _ sums) (Nat.pow_le_pow_left (by omega) 3)
      _ = 10 * Q ^ 18 := by ring
      _ ≤ Q ^ 4 * Q ^ 18 := Nat.mul_le_mul_right _ (le_trans (by decide) (Nat.pow_le_pow_left two_le 4))
      _ ≤ Z := (pow_add Q 4 18).ge.trans room
  refine (pseudorandomGiven_of_nextBit (ε := 1 / Q ^ 2) fun i A small => ?_).mono le_rfl <| calc
    _ ≤ Q * (1 / Q ^ 2 : ℝ) := by gcongr
    _ = _ := by field_simp
  have error_pos : (0 : ℝ) < 1 / l := one_div_pos.2 (Nat.cast_pos.2 l_pos)
  have very_hard := (((hard.next_entry examples i).mono size (δ := 1 - 1 / l / 2) (by linarith)).xor
    (Nat.pow_pos (by omega)) (by positivity) ν).unpredictable
  have add_up : HasCirc (fun lists : Fin ν → (Fin m → X) × Str m => (fun h => (lists h).1, ∑ h, (lists h).2)) (ν * m) :=
    ((wires fun (lists : Fin ν → (Fin m → X) × Str m) h => (lists h).1).prodMk
      (.sum Finset.univ fun h _ => wires fun lists : Fin ν → (Fin m → X) × Str m => (lists h).2)).mono (by simp)
  refine le_trans (le_of_eq ?_) ((very_hard _ (small.comp add_up)).trans ?_)
  · have kept (y : Fin ν → Str m) : (keepFirst i fun α => ∑ h, y h α) = ∑ h, keepFirst i (y h) := funext fun α => by
      by_cases early : α.val < i.val <;>
        simp only [keepFirst, Finset.sum_apply, early, ite_true, ite_false, Finset.sum_const_zero]
    simp only [xorOfCopies, unif_fun (Fin ν), Law.iid, Law.pi_map, Law.pi_prod, Law.pr_map, kept]
  · have slack : (ν / (Q ^ 3 : ℕ) : ℝ) ≤ 1 / Q ^ 2 := calc
      _ ≤ (Q / Q ^ 3 : ℝ) := by rw [Nat.cast_pow]; gcongr
      _ = _ := by field_simp
    rw [show (2 * (1 / l / 2) : ℝ) = 1 / l by ring]
    linarith

end SecretSBoxes
