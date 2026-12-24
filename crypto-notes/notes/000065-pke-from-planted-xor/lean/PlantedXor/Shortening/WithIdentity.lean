import PlantedXor.Factoring
import PlantedXor.Shortening.Tree

/-!
# The decomposition of `U ⊗ I` (Lemma 13.3)

A secret matrix is linear in the list of its entries, but it has no spare digits with which to shorten that list. So we
factor it. Each factor has many spare digits, and its coefficient vector can be shortened for the whole family at once. Then
we multiply the factors back together, with the spare digits of a small identity matrix.
-/

noncomputable section
namespace PlantedXor
open Complexity Cryptography Filter Finset
open scoped Kronecker

set_option synthInstance.maxSize 2048

variable {D : ℕ} {α : Type} [Setting D α] {J A B R I : α → Type} [∀ a, Coded (J a)] [∀ a, Fintype (J a)] [∀ a, Coded (A a)]
  [∀ a, Fintype (A a)] [∀ a, Coded (B a)] [∀ a, Fintype (B a)] [∀ a, Coded (R a)] [∀ a, Fintype (R a)] [∀ a, Coded (I a)]
  [∀ a, Fintype (I a)] [∀ a, DecidableEq (I a)] {d m σ ι ω r F w g e : ℕ}

/-- One factor, for all members. The old coefficient vector lists the entries of all the small secret matrices. -/
theorem factor_decomposable (hJ : Sized J d) (hR : Sized R σ) (hI : Sized I ι) (long : shorteningCost D * (g + 1) ≤ w)
    (spare : 8 * D * (d + (σ + σ) + w) ≤ ι) (error : σ + ι ≤ e + g) (admissible : d + (σ + σ) + 2 * w + 2 ≤ longest α) :
    Decomposable (fun a (P : J a → Matrix (R a × I a) (R a × I a) F2) (Z : J a → Matrix (R a) (R a) F2) j =>
      P j + Z j ⊗ₖ (1 : Matrix (I a) (I a) F2)) w e := by
  classical
  have members := hJ.listed
  have touched := hR.listed
  have untouched := hI.listed
  refine .add (.linear (fun _ P (_ : Unit) => P) (fun _ _ _ _ => 1) 1 (.of_forall fun a => ?_) (.of_forall (by simp))) ?_
  · rw [Nat.card_unique, one_mul]
    exact Nat.pow_pos (q_pos a)
  · refine ((iterated_shortening (hJ.prod (hR.prod hR)) members hR hR hI long spare error admissible).comap
      (fun a (_ : J a → Matrix (R a × I a) (R a × I a) F2) k j => Matrix.of fun x y => if k = (j, x, y) then 1 else 0)
      fun a _ (Z : J a → Matrix (R a) (R a) F2) k => Z k.1 k.2.1 k.2.2).congr (.of_forall fun a _ Z j => ?_)
    refine congrArg (· ⊗ₖ (1 : Matrix (I a) (I a) F2)) (Matrix.ext fun x y => ?_)
    simp [Matrix.sum_apply]

/-- A whole product of `2 ^ η` factors, for all members. -/
theorem word_decomposable [∀ a, DecidableEq (R a)] {η : ℕ} (hJ : Sized J d) (hA : Listed code A) (hB : Listed code B)
    (hR : Sized R σ) (hI : Sized I ι) (long : shorteningCost D * (g + 1) ≤ w) (spare : 8 * D * (d + (σ + σ) + w) ≤ ι)
    (lent : 8 * D * (w + w + 1 + w) ≤ ω) (error : σ + ι ≤ e + g) (admissible : d + (σ + σ) + 4 * w + 3 ≤ longest α) :
    Decomposable (fun a (words : J a → Word (A a) (B a) (R a × I a) (2 ^ η))
        (Z : J a → Fin (2 ^ η) → Matrix (R a) (R a) F2) j =>
      wordValue (words j) (Z j) ⊗ₖ (1 : Square (q a ^ (ω * η)))) w (e + ω * η) := by
  have members := hJ.listed
  have touched := hR.listed
  have untouched := hI.listed
  have factors (i : Fin (2 ^ η)) := (factor_decomposable hJ hR hI long spare error (by omega)).comap
    (fun a (words : J a → Word (A a) (B a) (R a × I a) (2 ^ η)) j => (words j).2.1 i)
    fun a _ (Z : J a → Fin (2 ^ η) → Matrix (R a) (R a) F2) j => Z j i
  have product := product_along_tree factors members (hR.prod hI) long lent error (by omega) η (List.finRange _)
    List.length_finRange
  refine (product.sandwich (fun _ j => j) (fun a words j => (words j).1 ⊗ₖ (1 : Square (q a ^ (ω * η))))
    fun a words j => (words j).2.2 ⊗ₖ (1 : Square (q a ^ (ω * η)))).congr (.of_forall fun a words Z j => ?_)
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one, wordValue, List.ofFn_eq_map]

/-- The losses of Lemma 13.3 are bounded by this power of the logarithm of the number of digits. -/
def lossExponent (D : ℕ) : ℕ := shorteningCost D * (64 * D ^ 2 + 5) + 2

theorem le_pow_lossExponent (D r : ℕ) : shorteningCost D * ((8 * D * (r + 1)) ^ 2 + 5) ≤ (r + 2) ^ lossExponent D :=
  calc shorteningCost D * ((8 * D * (r + 1)) ^ 2 + 5) ≤ shorteningCost D * ((8 * D * (r + 2)) ^ 2 + 5 * (r + 2) ^ 2) := by
        gcongr
        exacts [one_le_two, Nat.le_mul_of_pos_right _ (by positivity)]
    _ = shorteningCost D * (64 * D ^ 2 + 5) * (r + 2) ^ 2 := by ring
    _ ≤ (r + 2) ^ lossExponent D :=
        (Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)).le).trans_eq (Nat.pow_add (r + 2) _ 2).symm

/-- **Lemma 13.3.** For every family `U` of matrices with `m` digits, `U ⊗ I` has a decomposition with errors of relative
rank `O(q ^ (-g))`. The numbers of digits of its coefficient vector and of `I` exceed `g` only by factors `F` that are
polynomial in `log m`. The family may have a constant fraction of `m` digits. -/
theorem decomposable_with_identity (hJ : Sized J d) (hA : Sized A m) (hB : Sized B m) (hI : Sized I ω) (log : m ≤ 2 ^ r)
    (loss : (r + 2) ^ lossExponent D ≤ F) (long : F * (g + 1) ≤ w) (spare : F * w ≤ ω) (few : 8 * D * d + F * w ≤ m)
    (error : m + ω ≤ e + g) (handles : Handles α m) :
    Decomposable (fun a (_ : Unit) (U : J a → Matrix (A a) (B a) F2) j => U j ⊗ₖ (1 : Matrix (I a) (I a) F2)) w e := by
  obtain ⟨η, ι, levels, larger, waste, factor⟩ := factorization hA hB log handles
  replace loss := (le_pow_lossExponent D r).trans loss
  -- The factors have up to `W + 4` digits more than the matrix, so their errors must be smaller by as many digits.
  generalize (8 * D * (r + 1)) ^ 2 = W at levels waste loss
  have two : 2 ≤ D := Setting.two_le α
  have big : 32 * D * (W + 5) ≤ F := (Nat.mul_le_mul_right _ (le_shorteningCost D)).trans loss
  have pos : 0 < F := lt_of_lt_of_le (Nat.mul_pos (by omega) (by omega)) big
  have g_lt : g + 1 ≤ w := (Nat.le_mul_of_pos_left _ pos).trans long
  have w_le : w ≤ F * w := Nat.le_mul_of_pos_left _ pos
  have within {x : ℕ} (le : x ≤ 4 * w * W + 20 * w) : 8 * D * x ≤ F * w := by linear_combination 8 * D * le + w * big
  have long' : shorteningCost D * (g + W + 4 + 1) ≤ w := by
    grw [← long, ← loss, mul_assoc]
    gcongr
    linarith only [Nat.zero_le (W * g), Nat.zero_le g]
  have spare' : 8 * D * (d + (4 + 4) + w) ≤ ι := by
    have := within (x := 4 + 4 + w) (by omega)
    rw [add_assoc, Nat.mul_add]
    omega
  have lent : 8 * D * (4 * w) * η ≤ ω := by
    have := Nat.mul_le_mul_left (4 * w) levels
    exact (mul_assoc _ _ η).trans_le ((within (by omega)).trans spare)
  have admissible := handles.le_longest (d + 2 * w) (by have := within (x := 2 * w) (by omega); rw [Nat.mul_add]; omega)
  obtain ⟨rest, rfl⟩ := Nat.exists_eq_add_of_le lent
  have words := word_decomposable (η := η) (ω := 8 * D * (4 * w)) (e := m - g) hJ hA.listed hB.listed (.digits 4) (.digits ι)
    long' spare' (Nat.mul_le_mul_left _ (by omega)) (by omega) (by omega)
  have padded := (words.add_spare (e' := e) hJ.listed (hA.prod (.digits _)).listed (hB.prod (.digits _)).listed
    (.digits rest) (by omega)).merge_spare hJ.listed hA.listed hB.listed hI
  exact .after_exact (Masking.pi factor hJ.listed) (fun _ p => p) (fun _ _ U => U)
    (padded.comap (fun _ p => p.2) fun _ _ s => s.2) (.of_forall fun a _ _ _ _ eq j =>
      congrArg (· ⊗ₖ (1 : Matrix (I a) (I a) F2)) (eq j))

end PlantedXor
