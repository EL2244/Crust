import CipherToDecoding.Lock.Labels
import CipherToDecoding.Programs.Cipher

/-!
# The key reads the active entries

Lemma 12.1(a). If the chains of `p` and `-p` both stop at once, the folded ciphertext at `p` is the folded state before
the last step plus the folded key. The key and the labels determine both. This happens for a quarter of the pairs, and
the reader can tell for which.
-/

noncomputable section
namespace CipherToDecoding.Lock
open Complexity Function Matrix

variable (E : Cipher) {M Copy : Type} [Fintype M] [Fintype Copy]

/-- Every entry is carried by some pair in which both chains stop at once. -/
def Readable (ω : E.Instance) (P : Slot M Copy → Block E.n) : Prop :=
  ∀ c m p, ∃ copy, ∀ q ∈ ({p + 1, -p + 1} : Finset _), chi (E.state ω (P (c, m, copy)) E.rounds) q = 1

theorem pr_not_readable (ω : E.Instance) : ((unif (Slot M Copy → Block E.n)).pr fun P => ¬Readable E ω P) ≤
    (14 * (Fintype.card M * E.n) : ℕ) * (3 / 4) ^ Fintype.card Copy := by
  have one (p : ZMod E.n) :
      ((unif (Block E.n)).pr fun P => ¬∀ q ∈ ({p + 1, -p + 1} : Finset _), chi (E.state ω P E.rounds) q = 1) ≤
        3 / 4 := by
    refine (pr_unif_comp (law_bijective (E.chi_bijective.comp (E.state_bijective ω E.rounds)))
      fun z => ¬∀ q ∈ ({p + 1, -p + 1} : Finset _), z q = 1).trans_le ?_
    rw [Law.pr_not, unif_fun, Law.pr_pi_forall_mem _ _ fun _ (b : F2) => b = 1, Finset.prod_const,
      pr_unif_eq, ZMod.card]
    have := pow_le_pow_of_le_one (a := (1 / (2 : ℕ) : ℝ)) (by norm_num) (by norm_num)
      (Finset.card_le_two (a := p + 1) (b := -p + 1))
    linarith [show (1 / (2 : ℕ) : ℝ) ^ 2 = 1 / 4 by norm_num]
  have all (x : Class × M × ZMod E.n) : ((unif (Slot M Copy → Block E.n)).pr fun P => ∀ copy,
      ¬∀ q ∈ ({x.2.2 + 1, -x.2.2 + 1} : Finset _), chi (E.state ω (P (x.1, x.2.1, copy)) E.rounds) q = 1) ≤
      (3 / 4) ^ Fintype.card Copy :=
    ((pr_unif_comp (law_restrict (Ω := Block E.n) (e := fun copy : Copy => ((x.1, x.2.1, copy) : Slot M Copy))
      fun _ _ h => congrArg (·.2.2) h) _).trans (pr_unif_forall _)).trans_le
      (pow_le_pow_left₀ (Law.pr_nonneg _ _) (one x.2.2) _)
  refine le_trans (Law.pr_mono _ fun P h => ?_) ((Law.pr_exists_le_card_mul_const _ all).trans_eq (by simp))
  by_contra none
  exact h fun c m p => not_forall_not.1 fun h => none ⟨(c, m, p), h⟩

/-- The folded state before the last step, computed from the key `K`, the published matrices and a plaintext. -/
def foldedState (K : Block E.n) (L : Fin E.rounds → Matrix (ZMod E.n) (ZMod E.n) F2) (P : Block E.n)
    (p : ZMod E.n) : F2 :=
  E.stateOn K L P E.rounds p + E.roundKey E.last.succ K (-p)

theorem foldedState_eq (ω : E.Instance) (P : Block E.n) (p : ZMod E.n) :
    foldedState E ω.1 (update (E.entries ω.2) E.last (foldMatrix E.n * (ω.2 E.last).val)) P p =
      fold (E.state ω P E.rounds) p := by
  have before (A) (i : ℕ) (hi : i ≤ E.last) : E.stateOn ω.1 (update (E.entries ω.2) E.last A) P i = E.state ω P i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have lt : i < E.rounds := lt_trans hi E.last.2
      rw [E.stateOn_succ _ _ _ ⟨i, lt⟩, E.state_succ _ _ ⟨i, lt⟩, update_of_ne (Fin.ne_of_lt hi), ih (by omega)]
  have rounds : E.last.val + 1 = E.rounds := Nat.sub_add_cancel E.rounds_pos
  have published := E.stateOn_succ ω.1 (update (E.entries ω.2) E.last (foldMatrix E.n * (ω.2 E.last).val)) P E.last
  have real := E.state_succ ω P E.last
  rw [rounds] at published real
  rw [foldedState, published, real, before _ _ le_rfl, update_self, ← mulVec_mulVec, foldMatrix_mulVec]
  simp only [fold, Pi.add_apply]
  ring

/-- What the final key `k` reads from the pair `a` at the position `p`: the entry if both chains stop, and otherwise
0. -/
def readPair (a : Slot M Copy) (p : ZMod E.n) (z : Block E.n × Labels E M Copy) : F2 :=
  ((z.2.2.2.1 a p).1 + z.1 (p + 1)) * ((z.2.2.2.1 a p).2.1 + z.1 (-p + 1)) *
    ((z.2.2.2.1 a p).2.2 + fold z.1 p + foldedState E (E.finalKey.symm z.1) z.2.1 (z.2.2.1 a) p)

theorem readPair_honest {a : Slot M Copy} {p : ZMod E.n} (served : Serves a.1 p) (Y : ZMod E.n × F2 → M → F2)
    (ω : E.Instance) (P : Slot M Copy → Block E.n) : readPair E a p (E.finalKey ω.1, honest E Y ω P) =
      chi (E.state ω (P a) E.rounds) (p + 1) * chi (E.state ω (P a) E.rounds) (-p + 1) *
        Y (p + 1, E.finalKey ω.1 (p + 1)) a.2.1 := by
  have chain := fold_chi (E.state ω (P a) E.rounds) p
  simp only [readPair, honest, labels, label, foldLast, ite_eq_left served, Equiv.symm_apply_apply, foldedState_eq,
    Cipher.encrypt, Pi.add_apply, add_add_cancel_right]
  generalize E.state ω (P a) E.rounds = u at chain ⊢
  rcases F2.eq_zero_or_one (chi u (p + 1)) with first | first
  · simp only [first, zero_mul]
  rcases F2.eq_zero_or_one (chi u (-p + 1)) with second | second
  · simp only [second, mul_zero, zero_mul]
  simp only [first, second, add_add_cancel_middle, CharTwo.add_self_eq_zero, fold, Pi.add_apply] at chain ⊢
  linear_combination chain + (u p + u (-p) + E.finalKey ω.1 p + E.finalKey ω.1 (-p)) * CharTwo.two_eq_zero (R := F2)

/-- The size of a program that reads one bit of an entry, if the cipher has programs of size `B`. -/
def readerSize (B copies : ℕ) : ℕ := 7 + 3 * (copies * (9 * ((6 * B + 2) * (B + 1)) + 22))

/-- **Lemma 12.1(a).** If the pairs are readable, a short program computes each active bit from the key and the labels.
The chance that they are not is bounded by `pr_not_readable`. -/
theorem exists_reader {c : ℕ} (h : E.Bounded c) (i : ZMod E.n) (m : M) : ∃ read : Block E.n × Labels E M Copy → F2,
    ProgramSize read (readerSize (cipherProgramSize c E.n) (Fintype.card Copy)) ∧
      ∀ Y ω P, Readable E ω P → read (E.finalKey ω.1, honest E Y ω P) = Y (i, E.finalKey ω.1 i) m := by
  obtain ⟨p, rfl⟩ : ∃ p, i = p + 1 := ⟨i - 1, (sub_add_cancel i 1).symm⟩
  obtain ⟨cls, served⟩ | ⟨j, rfl⟩ := serves_or_leftover p
  swap
  · exact ⟨fun z => z.2.2.2.2 j m, (ProgramSize.bit (by fun_prop)).mono (by unfold readerSize; omega),
      fun _ _ _ _ => rfl⟩
  -- take the OR over the copies
  refine ⟨fun z => 1 + ∏ copy, (1 + readPair E (cls, m, copy) p z), ?_, fun Y ω P readable => ?_⟩
  · generalize hB : cipherProgramSize c E.n = B
    have bit {X : Type} [Bits X] {f : X → Block E.n} (h : ProgramSize f (cipherProgramSize c E.n)) (q) :
        ProgramSize (f · q) B := hB ▸ h.apply q
    have state (a) : ProgramSize (fun z : Block E.n × Labels E M Copy =>
        foldedState E (E.finalKey.symm z.1) z.2.1 (z.2.2.1 a) p) ((6 * B + 2) * (B + 1)) :=
      ProgramSize.subst
        (g := fun x : Block E.n × Block E.n × Labels E M Copy => foldedState E x.1 x.2.2.1 (x.2.2.2.1 a) p)
        ((((bit h.programSize_stateOn p).comp_affine (IsAffine.id.fst.prodMk
          (IsAffine.id.snd.snd.fst.prodMk ((IsAffine.apply a).comp IsAffine.id.snd.snd.snd.fst)))).add
          ((bit (h.roundKey E.last.succ).1.programSize (-p)).comp_affine IsAffine.id.fst)).mono (by omega))
        (hB ▸ h.finalKey.2.programSize.comp_affine IsAffine.id.fst)
    have pair (a : Slot M Copy) : ProgramSize (fun z => 1 + readPair E a p z) (9 * ((6 * B + 2) * (B + 1)) + 22) := by
      unfold readPair fold
      exact (ProgramSize.add (.bit (.const 1))
        (.mul (.mul (.bit (by fun_prop)) (.bit (by fun_prop))) (.add (.bit (by fun_prop)) (state a)))).mono (by omega)
    exact ((ProgramSize.bit (.const 1)).add (.prod le_rfl fun copy => pair (cls, m, copy))).mono
      (by unfold readerSize; omega)
  · simp only [readPair_honest E (a := (cls, m, _)) served]
    rcases F2.eq_zero_or_one (Y (p + 1, E.finalKey ω.1 (p + 1)) m) with entry | entry <;> rw [entry]
    · simp [CharTwo.add_self_eq_zero]
    · obtain ⟨copy, stops⟩ := readable cls m p
      rw [Finset.prod_eq_zero (Finset.mem_univ copy), add_zero]
      rw [stops _ (by simp), stops _ (by simp)]
      rfl

end CipherToDecoding.Lock
