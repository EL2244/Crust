import Shared.Complexity.Computability.Partrec
import TwoRelators.Balanced
import TwoRelators.Groups.Computing
import TwoRelators.TwoRelatorGroup

/-!
# A Turing machine can write down the words

The words are explicit, so the tactic `computable` has only to follow their definitions, evaluated in the free group on two
letters. `CTime e x` says that `x i` can be computed from the input `e i`. The shared library proves that the functions that
Turing machines compute are Mathlib's computable functions.
-/

noncomputable section

namespace TwoRelators

open Complexity FreeGroup

section
variable {ι : Type} {e : ι → Complexity.Tree} {k : ι → ℕ} {R : ∀ i, List (Word (k i))} {w : ∀ i, Word (k i)}
  {a b ℓ W₀ : ι → FreeGroup (Fin 2)}

@[computable] theorem ctime_conj (ha : CTime e a) (hb : CTime e b) : CTime e fun i => a i ^ᶜ b i := by
  unfold conj; computable

@[computable] theorem ctime_comm (ha : CTime e a) (hb : CTime e b) : CTime e fun i => comm (a i) (b i) := by
  unfold comm; computable

@[computable] theorem ctime_longWord {L : ι → List (FreeGroup (Fin 2) × FreeGroup (Fin 2))} (hℓ : CTime e ℓ)
    (ha : CTime e a) (hb : CTime e b) (hW₀ : CTime e W₀) (hL : CTime e L) :
    CTime e fun i => longWord (ℓ i) (a i) (b i) (W₀ i) (L i) := by
  refine CTime.listRec (F := fun i => longWord (ℓ i) (a i) (b i) (W₀ i))
    (fun i p L W => layer (a i) (b i) p.1 p.2 ^ᶜ p.1⁻¹ ^ᶜ (ℓ i ^ (L.length + 1))⁻¹ * W *
      layer (a i) (b i) p.1 p.2 ^ᶜ p.2⁻¹ ^ᶜ (ℓ i ^ (L.length + 1))) (fun _ _ _ => rfl) hL hW₀ ?_
  unfold layer; computable

@[computable] theorem ctime_letterA {j : ∀ i, Fin (k i + 4)} (hk : CTime e k) (ha : CTime e a) (hb : CTime e b)
    (hj : CTime e j) : CTime e fun i => (twoLetters (k i) (a i) (b i)).A (j i) := by
  simp only [twoLetters, expU]; computable

@[computable] theorem ctime_letterB {j : ∀ i, Fin (k i + 4)} (hk : CTime e k) (ha : CTime e a) (hb : CTime e b)
    (hj : CTime e j) : CTime e fun i => (twoLetters (k i) (a i) (b i)).B (j i) := by
  simp only [twoLetters, expV]; computable

@[computable] theorem ctime_f {j : ∀ i, Fin (k i + 3)} (hk : CTime e k) (ha : CTime e a) (hb : CTime e b)
    (hj : CTime e j) : CTime e fun i => (twoLetters (k i) (a i) (b i)).f (j i) := by
  unfold Letters.f; computable

@[computable] theorem ctime_testWord (hk : CTime e k) (hw : CTime e w) (ha : CTime e a) (hb : CTime e b) :
    CTime e fun i => testWord (w i) (twoLetters (k i) (a i) (b i)).f := by
  unfold testWord evalWord original generators; computable

@[computable] theorem ctime_middleWord (hk : CTime e k) (hw : CTime e w) (ha : CTime e a) (hb : CTime e b) :
    CTime e fun i => middleWord (w i) (a i) (b i) := by
  unfold middleWord Letters.sixConjugates conjProduct expU expV; computable

@[computable] theorem ctime_conjugators (hk : CTime e k) (hR : CTime e R) (ha : CTime e a) (hb : CTime e b) :
    CTime e fun i => conjugators (R i) (a i) (b i) := by
  unfold conjugators Letters.relations productRelators evalWord original generators; computable

end

/-- The number `n` and the word `W` of Theorem 1.2 can be computed from the presentation of `Q` and the word `w`. -/
theorem computable_balancedWord :
    TuringComputable fun x : Σ k, List (Word k) × Word k => (expN x.1, balancedWord x.2.1 x.2.2) := by
  unfold balancedWord encodedWord expN expU expV; computable

/-- Reads a word in `k` generators that is written in plain numbers. Larger numbers are ignored. -/
def Word.read (k : ℕ) (w : List (ℕ × Bool)) : Word k :=
  w.flatMap fun l => ((List.finRange k).filter fun i => i.val = l.1).map fun i => (i, l.2)

@[simp] theorem Word.read_numbered {k : ℕ} (w : Word k) : Word.read k w.numbered = w := by
  simp [read, numbered, List.flatMap_map, Fin.val_inj, List.filter_eq]

/-- The algorithm of Theorem 1.2. Its input is the number of generators, the relators and the word. -/
def balancedAlgorithm (x : ℕ × List (List (ℕ × Bool)) × List (ℕ × Bool)) : ℕ × Word 2 :=
  (expN x.1, balancedWord (x.2.1.map (Word.read x.1)) (Word.read x.1 x.2.2))

theorem balancedAlgorithm_numbered {k : ℕ} (R : List (Word k)) (w : Word k) :
    balancedAlgorithm (k, R.map Word.numbered, w.numbered) = (expN k, balancedWord R w) := by
  simp [balancedAlgorithm, Function.comp_def]

theorem computable_balancedAlgorithm : Computable balancedAlgorithm :=
  TuringComputable.computable <| computable_balancedWord.comp
    (g := fun x : ℕ × List _ × List _ => ⟨x.1, x.2.1.map fun r => Word.read x.1 r, Word.read x.1 x.2.2⟩)
    (by unfold Word.read; computable)

/-- The word `V_w` can be computed from `w`. -/
theorem computable_translatedWord (k : ℕ) : TuringComputable fun w : Word k => translatedWord w := by
  unfold translatedWord lettersAt; computable

/-- The two relators of `P_w`, as a list of words. -/
def testRelators {k : ℕ} (R : List (Word k)) (w : Word k) : List (Word 2) :=
  [(balancedRelators (expN k) (balancedWord R w) 0).toWord, (balancedRelators (expN k) (balancedWord R w) 1).toWord]

theorem computable_balancedRelators {k : ℕ} (R : List (Word k)) (j : Fin 2) :
    TuringComputable fun w => balancedRelators (expN k) (balancedWord R w) j := by
  have : TuringComputable (balancedWord R) := by unfold balancedWord encodedWord; computable
  revert j
  simp only [Fin.forall_fin_two, balancedRelators, Matrix.cons_val_zero, Matrix.cons_val_one, div_eq_mul_inv, lift_mk]
  constructor <;> computable

theorem computable_testRelators {k : ℕ} (R : List (Word k)) : TuringComputable (testRelators R) := by
  unfold testRelators
  computable [computable_balancedRelators R 0, computable_balancedRelators R 1]

end TwoRelators
