import OwnKey.Background.Blocks
import OwnKey.Background.Distinguishers
import Shared.Probability.Part

/-! # Finding the key wins the game

An adversary can test a candidate for the key with one more query, for a block w: it accepts if the answer decrypts to
w. The ideal oracle ignores w, so for some w it passes the test with probability at most 2^-n. -/

noncomputable section
namespace OwnKey
open Complexity Cryptography

variable {m n S T Z : ℕ} {ε : ℝ} {ι : Type} [Fintype ι] {E : Key m n → Str n → Str n}

/-- The answers of the real oracle, if its key is k. -/
def answersUnder (E : Key m n → Str n → Str n) (k : Key m n) (Q : ι → Query m n) : Law (Answers Q) :=
  law fun (r : ι → Str n) i => counterMode (E k) ((Q i).plaintext k) (r i)

/-- The queries of an adversary may be indexed by any finite set. -/
theorem CircularSecure.indist (secure : CircularSecure E Z ε) (Q : ι → Query m n) (fits : ∑ i, (Q i).size + S ≤ Z) :
    realAnswers E Q ≈[S, ε] idealAnswers E Q := by
  have number := Fintype.equivFin ι
  obtain ⟨Q, rfl⟩ : ∃ Q' : Fin _ → Query m n, Q = fun i => Q' (number i) := ⟨fun i => Q (number.symm i), by simp⟩
  have numbered := secure _ Q S (by rwa [← number.sum_comp])
  rw [realAnswers, idealAnswers, ← law_restrict (Ω := Str n) number.injective]
  exact numbered.map_proj (f := fun y i => y (number i)) (.pi fun i => .apply (number i))

/-- If counter mode is circular secure, then its answers do not give the key away. -/
theorem CircularSecure.key_is_hard_to_find (secure : CircularSecure E Z ε) (size : HasCirc (Function.uncurry E) T)
    {Q : ι → Query m n} {A : Answers Q → Key m n} (small : HasCirc A S)
    (fits : ∑ i, (Q i).size + S + (T + 8 * n + 1) ≤ Z) :
    ((unif _).ex fun k => (answersUnder E k Q).pr (A · = k)) ≤ ε + 1 / 2 ^ n := by
  -- Ask also for the block w, and decrypt that answer under the candidate.
  let Q' (w : Str n) (o : Option ι) : Query m n := o.elim (.message 1 fun _ => w) Q
  let decrypt (w : Str n) (y : Answers (Q' w)) : Str n :=
    E (A fun i => y (some i)) ((y none).1 ⊞ₙ bin n 1) + (y none).2 (0 : Fin 1)
  obtain ⟨w, ideal⟩ : ∃ w, (idealAnswers E (Q' w)).pr (decrypt w · = w) ≤ 1 / 2 ^ n := by
    obtain ⟨w, rare⟩ := (unif _).exists_le_ex ((idealAnswers E (Q' 0)).map (decrypt 0)).mass
    exact ⟨w, le_of_le_of_eq rare (by simp [ex_unif])⟩
  have real : ((unif _).ex fun k => (answersUnder E k Q).pr (A · = k)) ≤
      (realAnswers E (Q' w)).pr (decrypt w · = w) := by
    refine (unif (Key m n)).ex_mono fun k => ?_
    rw [answersUnder, pr_law, ← pr_unif_comp (law_restrict (Option.some_injective ι))]
    refine (unif (Option ι → Str n)).pr_mono fun r found => ?_
    exact (congrArg (E · _ + _) found).trans (LinearBits.add_add_cancel_left (E k (r none ⊞ₙ bin n 1)) w)
  have circuit : HasCirc (decrypt w) (S + T + 6 * n) := by
    have last : IsProj fun y : Answers (Q' w) => y none := .apply none
    have candidate : HasCirc (fun y : Answers (Q' w) => A fun i => y (some i)) S :=
      small.comp_proj (.pi fun i => .apply (some i))
    have counter := hasCirc_addMod last.fst.wiring (IsProj.const (bin n 1)).wiring
    have block : IsProj fun y : Answers (Q' w) => (y none).2 (0 : Fin 1) := (IsProj.apply _).comp last.snd
    exact ((size.comp₂ candidate counter).add block.wiring).mono (by simp; omega)
  have alike := secure.indist (Q' w) (S := len (Str n) + (S + T + 6 * n))
    (by rw [Fintype.sum_option]; change 1 + 1 * n + ∑ i, (Q i).size + _ ≤ Z; simp; omega)
  linarith [pr_le_of_test alike ((hasCirc_eq_const w).comp circuit)]

end OwnKey
