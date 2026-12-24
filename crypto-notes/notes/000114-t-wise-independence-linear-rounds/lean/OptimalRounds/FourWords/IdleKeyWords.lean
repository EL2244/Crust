import OptimalRounds.General.LowerBounds

/-!
# Half of each key is wasted (Theorem 9.1(c), (d))

The last two words that leave a round did not enter its product. Adding key words to them is the same as adding those
words before the round, where the previous key absorbs them.
-/

noncomputable section
namespace OptimalRounds.FourWords
open AESIndependence Equiv

section
variable {V : Type} [Fintype V] [AddCommGroup V] {r : ℕ}

theorem ex_last_key (φ : (Fin (r + 1) → V) → ℝ) :
    (unif _).ex φ = (unif (Fin r → V)).ex fun keys => (unif V).ex fun u => φ (Fin.snoc keys u) := by
  rw [unif_fun, Law.iid, Law.pi_finSnoc, Law.ex_bind, unif_fun]
  rfl

/-- The last key absorbs any fixed translation. -/
theorem last_key_absorbs (π : ℕ → Perm V) (r : ℕ) (v : V) (φ : Perm V → ℝ) :
    ((unif _).ex fun keys => φ (addKey v * keyAlternating π r keys)) =
      (unif _).ex fun keys => φ (keyAlternating π r keys) := by
  rw [ex_last_key, ex_last_key]
  refine Law.ex_congr _ fun keys => ?_
  rw [← ex_unif_equiv (.addRight v) fun u => φ (keyAlternating π r (Fin.snoc keys u))]
  refine Law.ex_congr _ fun u => congrArg φ ?_
  ext x
  cases r <;> simp [keyAlternating, addKey, add_assoc, Fin.snoc_zero]

end

variable {F : Type} [Field F] {r : ℕ}

/-- The keys with the last two words set to zero, in all but the first. -/
def halfKeys (keys : Fin (r + 1) → Fin 4 → F) (j : Fin (r + 1)) : Fin 4 → F :=
  if j = 0 then keys j else ![keys j 0, keys j 1, 0, 0]

theorem halfKeys_snoc (keys : Fin (r + 1) → Fin 4 → F) (u : Fin 4 → F) :
    halfKeys (Fin.snoc keys u) = Fin.snoc (halfKeys keys) ![u 0, u 1, 0, 0] := by
  funext j
  induction j using Fin.lastCases <;> simp [halfKeys]

/-- The last two words of a key pass back through the round. -/
theorem key_mul_round (u : Fin 4 → F) :
    addKey u * fourWordRound F = addKey ![u 0, u 1, 0, 0] * fourWordRound F * addKey ![u 3, 0, 0, u 2] := by
  ext x k
  fin_cases k <;> simp [addKey, fourWordRound, add_right_comm, Matrix.vecHead, Matrix.vecTail]

variable [Fintype F]

theorem ex_halfKeys (r : ℕ) (φ : Perm (Fin 4 → F) → ℝ) :
    ((unif _).ex fun keys => φ (keyAlternating (fun _ => fourWordRound F) r keys)) =
      (unif _).ex fun keys => φ (keyAlternating (fun _ => fourWordRound F) r (halfKeys keys)) := by
  induction r generalizing φ with
  | zero => rfl
  | succ r ih =>
    rw [ex_last_key, Law.ex_comm, ex_last_key (r := r + 1), Law.ex_comm (unif (Fin (r + 1) → _))]
    refine Law.ex_congr _ fun u => ?_
    let afterRound (g : Perm (Fin 4 → F)) := φ (addKey ![u 0, u 1, 0, 0] * fourWordRound F * g)
    simp only [keyAlternating, halfKeys_snoc, Fin.snoc_last, Fin.init_snoc, key_mul_round u]
    exact (last_key_absorbs _ r _ afterRound).trans (ih afterRound)

/-- **Theorem 9.1(c).** -/
theorem cipher_eq_halfKeys :
    fourWordCipher F r = law fun keys => ⇑(keyAlternating (fun _ => fourWordRound F) r (halfKeys keys)) :=
  Law.ext' fun φ => ex_halfKeys r fun g => φ g

/-- So the cipher can be run from `4 + 2 r` words of key. -/
theorem exists_short_key :
    ∃ E : (Fin 4 → F) × (Fin r → F × F) → (Fin 4 → F) → Fin 4 → F, fourWordCipher F r = law E := by
  let used : (Fin (r + 1) → Fin 4 → F) →+ (Fin 4 → F) × (Fin r → F × F) :=
    .mk' (fun keys => (keys 0, fun j => (keys j.succ 0, keys j.succ 1))) fun _ _ => rfl
  let pad (key : (Fin 4 → F) × (Fin r → F × F)) : Fin (r + 1) → Fin 4 → F :=
    Fin.cons key.1 fun j => ![(key.2 j).1, (key.2 j).2, 0, 0]
  have pad_used (keys) : pad (used keys) = halfKeys keys := by
    funext j
    induction j using Fin.cases <;> simp [pad, used, halfKeys]
  refine ⟨fun key => keyAlternating (fun _ => fourWordRound F) r (pad key), ?_⟩
  rw [← law_comp (law_of_surjective used fun key => ⟨pad key, by simp [pad, used]⟩), cipher_eq_halfKeys]
  simp only [pad_used]

end OptimalRounds.FourWords
