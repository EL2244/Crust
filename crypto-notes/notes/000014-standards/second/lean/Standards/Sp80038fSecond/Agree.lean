import Standards.Modes.Lemmas
import Standards.Sp80038f
import Standards.Sp80038fSecond

/-! The two texts of SP 800-38F define the same functions. Each theorem has the name of the definitions that it
equates, with the first text on the left. The first text has the number of semiblocks in the type of a string and
takes every length of Table 1. The second takes any string whose length is in a set of valid lengths. -/
namespace Standards.Sp80038fSecond.Agree
open Sp80038f (Semiblocks)
variable {n : Nat} (E : Vector Bool 128 → Vector Bool 128)

theorem Block : Sp80038f.Block = Block := rfl
theorem Semiblock : Sp80038f.Semiblock = Semiblock := rfl
theorem ICV1 : Sp80038f.ICV1 = ICV1 := rfl
theorem ICV2 : Sp80038f.ICV2 = ICV2 := rfl

theorem KW.Plaintext (len) : (∃ n, len = 64 * n ∧ Sp80038f.KW_plaintext n) ↔ KW.Plaintext len := by
  unfold Sp80038f.KW_plaintext Sp80038fSecond.KW.Plaintext Range
  exact ⟨fun ⟨_, _, _⟩ => by omega, fun _ => ⟨len / 64, by omega⟩⟩

theorem KW.Ciphertext (len) : (∃ n, len = 64 * n ∧ Sp80038f.KW_ciphertext n) ↔ KW.Ciphertext len := by
  unfold Sp80038f.KW_ciphertext Sp80038fSecond.KW.Ciphertext Range
  exact ⟨fun ⟨_, _, _⟩ => by omega, fun _ => ⟨len / 64, by omega⟩⟩

theorem KWP.Plaintext (len) : 8 ∣ len ∧ Sp80038f.KWP_plaintext (len / 8) ↔ KWP.Plaintext len := by
  unfold Sp80038f.KWP_plaintext Sp80038fSecond.KWP.Plaintext Range; omega

theorem KWP.Ciphertext (len) : (∃ n, len = 64 * n ∧ Sp80038f.KWP_ciphertext n) ↔ KWP.Ciphertext len := by
  unfold Sp80038f.KWP_ciphertext Sp80038fSecond.KWP.Ciphertext Range
  exact ⟨fun ⟨_, _, _⟩ => by omega, fun _ => ⟨len / 64, by omega⟩⟩

theorem Wrappable (len) : (∃ n, len = 64 * n ∧ 3 ≤ n ∧ 6 * (n - 1) < 2 ^ 64) ↔ Wrappable len := by
  unfold Sp80038fSecond.Wrappable
  exact ⟨fun ⟨_, _, _⟩ => by omega, fun _ => ⟨len / 64, by omega⟩⟩

theorem output (A : Sp80038fSecond.Semiblock) (R : Vector Sp80038fSecond.Semiblock (n + 1)) (h : 1 ≤ n) :
    (Vector.ofFn fun i : Fin n => if i.val + 1 = 1 then A else R[i.val + 1]).flatten.toList =
      (A ++ (Vector.ofFn fun i : Fin (n - 1) => R[i.val + 2]).flatten).toList := by
  refine List.ext_getElem (by simp; omega) fun k hk _ => ?_
  simp at hk
  simp only [Vector.getElem_toList, Vector.getElem_append, Vector.getElem_flatten, Vector.getElem_ofFn]
  split <;> split
  · congr 1; omega
  · omega
  · omega
  · congr 1
    · congr 1; omega
    · omega

theorem W (S : Semiblocks n) (X : Bits) (e : S.toList = X) (h h') : (Sp80038f.W E S h).toList = (W E X h').toList := by
  obtain rfl : n = len(X) / 64 := by simp [← e]
  have blocks (k p) : block 64 S.toList ⟨k, p⟩ = block 64 X ⟨k, e ▸ p⟩ := Vector.toList_inj.1 (by simp [e])
  simp only [Sp80038f.W, Sp80038fSecond.W, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, Id.run_pure,
    Vector.toList_cast, blocks]
  exact output _ _ (by omega)

theorem W' (S : Semiblocks n) (X : Bits) (e : S.toList = X) (h h') :
    (Sp80038f.W_inv E S h).toList = (W' E X h').toList := by
  obtain rfl : n = len(X) / 64 := by simp [← e]
  have blocks (k p) : block 64 S.toList ⟨k, p⟩ = block 64 X ⟨k, e ▸ p⟩ := Vector.toList_inj.1 (by simp [e])
  simp only [Sp80038f.W_inv, Sp80038fSecond.W', List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, Id.run_pure,
    Vector.toList_cast, blocks]
  exact output _ _ (by omega)

theorem KW_AE (P : Semiblocks n) (h L h') : (Sp80038f.KW_AE E P h).toList = (KW_AE E L P h').toList := by
  rw [Sp80038f.KW_AE, Sp80038fSecond.KW_AE, Vector.toList_cast]
  exact W E _ _ (by rw [Vector.toList_cast, Vector.toList_append, ICV1]) _ _

theorem KW_AD (C : Semiblocks n) (h L h') :
    (Sp80038f.KW_AD E C h).map (·.toList) = (KW_AD E L C h').map (·.toList) := by
  have := L.within h'
  have e (h) := W' E C C rfl h (by unfold Sp80038fSecond.Wrappable Sp80038fSecond.KW.Ciphertext Range at *; omega)
  simp only [Sp80038f.KW_AD, Sp80038fSecond.KW_AD, e, ICV1]
  split <;> simp [LSB]

theorem KWP_AE (P : Bits) (h L h') : (Sp80038f.KWP_AE E P h).toList = (KWP_AE E L P h').toList := by
  have := L.within h'
  unfold Sp80038fSecond.KWP.Plaintext Range at this
  simp only [Sp80038f.KWP_AE, Sp80038fSecond.KWP_AE]
  split
  · simp only [Vector.toList_cast]; refine congrArg (E · |>.toList) (Vector.toList_inj.1 ?_)
    simp only [Vector.toList_cast, Vector.toList_append, toList_first, List.take_length, ICV2]
    exact (List.take_of_length_le (by simp [ceilDiv]; omega)).symm
  · rw [Vector.toList_cast]
    exact W E _ _ (by simp only [Vector.toList_cast, Vector.toList_append, toList_first, List.take_length, ICV2]) _ _

theorem KWP_AD (C : Semiblocks n) (h L h') : Sp80038f.KWP_AD E C h = KWP_AD E L C h' := by
  have := L.within h'
  unfold Sp80038fSecond.KWP.Ciphertext Range at this
  have hn : len(C) / 64 = n := by simp
  by_cases h2 : n = 2
  · subst h2
    have e (p) : first 128 C.toList p = C := Vector.toList_inj.1 (List.take_of_length_le (by simp))
    simp only [Sp80038f.KWP_AD, Sp80038fSecond.KWP_AD, ne_eq, ← Vector.toList_inj, LSB, MSB, toList_first,
      Vector.toList_replicate, hn, e, dite_true, Vector.toList_cast, Vector.cast_rfl, ICV2]
  · have e (h) := W' E C C rfl h (by unfold Sp80038fSecond.Wrappable Sp80038f.KWP_ciphertext at *; omega)
    simp only [Sp80038f.KWP_AD, Sp80038fSecond.KWP_AD, ne_eq, ← Vector.toList_inj, LSB, MSB, toList_first,
      Vector.toList_replicate, hn, h2, dite_false, e, ICV2]

end Standards.Sp80038fSecond.Agree
