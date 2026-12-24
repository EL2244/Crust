import LearningDnf.Definitions

/-! # Public-key encryption if DNF is hard to learn

In the exponents below, m is log N. -/

namespace LearningDnf
open Cryptography BlockCiphers.Standard

/-! ## Uniform examples -/

/-- **Theorem 1.1.** If DNF formulas are not learnable from uniform examples in size N^((log N)^ε), then there is encryption
secure against size 2^((log t)^β), for every β < 1 + ε. -/
def EncryptionFromDnf : Prop :=
  ∀ ε : ℝ, 0 < ε → HardToLearn dnfs uniformOnly (fun m => (m : ℝ) ^ ε) → ∀ β < 1 + ε, PKE β

/-- In particular there is encryption that is secure in the usual sense, against chosen-ciphertext attacks of every
polynomial size. -/
def UsualEncryptionFromDnf : Prop :=
  ∀ ε : ℝ, 0 < ε → HardToLearn dnfs uniformOnly (fun m => (m : ℝ) ^ ε) → CCAEncryptionExists Polynomially

/-- It is enough that decision trees with N leaves are this hard to learn. -/
def EncryptionFromDecisionTrees : Prop :=
  ∀ ε : ℝ, 0 < ε → HardToLearn decisionTrees uniformOnly (fun m => (m : ℝ) ^ ε) → ∀ β < 1 + ε, PKE β

/-- So is the same hardness for functions that depend on log N of the variables. -/
def EncryptionFromLogJuntas : Prop :=
  ∀ ε : ℝ, 0 < ε → HardToLearn (fun N => juntas (Nat.log 2 N) N) uniformOnly (fun m => (m : ℝ) ^ ε) → ∀ β < 1 + ε, PKE β

/-! ## Examples from any distribution -/

/-- **Theorem 4.1.** Let ε > 1/2. If DNF formulas whose terms have at most 4 log N literals are not learnable under all
distributions in size N^((log N)^ε), then the same conclusion holds for every β < (2/3)(1 + ε). -/
def EncryptionFromNarrowDnf : Prop :=
  ∀ ε : ℝ, 1 / 2 < ε → HardToLearn narrowDnfs allDistributions (fun m => (m : ℝ) ^ ε) → ∀ β < 2 / 3 * (1 + ε), PKE β

/-- **Theorem 4.2.** Suppose that for infinitely many K, and all N that are large in terms of K, the K-juntas are not
learnable under all distributions in size N^(K^δ). Then there is encryption secure against chosen plaintexts. -/
def EncryptionFromJuntas : Prop :=
  ∀ δ : ℝ, 0 < δ → {K : ℕ | HardToLearn (juntas K) allDistributions fun _ => (K : ℝ) ^ δ}.Infinite →
    PassiveEncryptionExists

/-! ## Tests of the definitions

The hypotheses above say that no learner exists, so they would be cheap if our learners were too weak, and false if
they could cheat. -/

/-- The known algorithms are learners in our sense: trying all short terms takes size N^O(log N) for DNF formulas, and
N^O(K) for juntas. -/
def TryingAllTermsLearns : Prop := ∃ c : ℕ, ∀ m : ℕ, 0 < m →
  Learnable (dnfs (2 ^ m)) (uniformOnly _) ((2 ^ m) ^ (c * m)) ∧
  Learnable (narrowDnfs (2 ^ m)) (allDistributions _) ((2 ^ m) ^ (c * m)) ∧
  ∀ K, Learnable (juntas K (2 ^ m)) (allDistributions _) ((2 ^ m) ^ (c * (K + 1)))

/-- The learner is not told the function. If it is too small to read the whole point, it cannot even learn one variable. -/
def SmallLearnersFail : Prop := ∀ e : ℝ, e < 1 → HardToLearn (juntas 1) uniformOnly fun _ => e

/-- The two conclusions include the library's usual notions. For `PKE β` this needs β > 1, and each theorem above that
concludes `PKE β` gives such a β. -/
def ConclusionsAreStandard : Prop :=
  (∀ β : ℝ, 1 < β → PKE β → CCAEncryptionExists Polynomially) ∧ (PassiveEncryptionExists → EncryptionExists Polynomially)

end LearningDnf
