import CipherToDecoding.Cipher.Basic
import CipherToDecoding.Lock.Fold
import CipherToDecoding.Scale.Leak
import Shared.LinearAlgebra.Determinant
import Shared.Probability.Triangular

/-!
# Known pairs hide the inactive entries of a table

Lemma 12.1(b). The table `Y` has a string for each position and each value of the key bit there. Each known pair is
assigned in advance to one class of positions and one bit of the strings. At a position `p` of its class, the pair's
folded ciphertext is a one-time pad for the entry whose value is the complement of the ciphertext bit at `p + 1`. This
entry is inactive exactly if the chain of `p` goes on, and then a change of the last matrix flips the pad and nothing
else.
-/

noncomputable section
namespace CipherToDecoding.Lock
open Complexity Function Matrix

/-- Far fewer than `n / 2` uniform blocks are independent after folding. -/
theorem pr_dependent {n : ℕ} [NeZero n] (odd : n % 2 = 1) (A : Type) [Fintype A] [DecidableEq A] :
    ((unif (A → Block n)).pr fun x => ¬∃ Λ : Matrix A (ZMod n) F2, Λ * (foldMatrix n * (of x)ᵀ) = 1) ≤
      2 ^ Fintype.card A / 2 ^ (n / 2) := by
  let place (i : Fin (n / 2)) : ZMod n := (i + 1 : ℕ)
  let half : Block n →+ Fin (n / 2) → F2 := .mk' (fun u i => fold u (place i)) fun u v =>
    funext fun i => add_add_add_comm _ _ _ _
  have onto : Surjective half := fun w => by
    have distinct : Injective place := fun i j h => by
      have := (natCast_inj_of_lt (a := i + 1) (b := j + 1) (by omega) (by omega)).1 h
      omega
    have unmirrored (i) : ¬∃ j, place j = -place i := fun ⟨j, h⟩ => by
      have := congrArg ZMod.val (eq_neg_iff_add_eq_zero.1 h)
      rw [← Nat.cast_add, ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at this
      omega
    exact ⟨extend place w 0, funext fun i => show extend place w 0 (place i) + extend place w 0 (-place i) = w i by
      rw [distinct.extend_apply, extend_apply' _ _ _ (unmirrored i), Pi.zero_apply, add_zero]⟩
  have uniform : (law fun x : A → Block n => (of fun a => half (x a) : Matrix A (Fin (n / 2)) F2)) = unif _ :=
    law_pi_unif (X := fun _ : A => half) fun _ => law_of_surjective half onto
  have rare := pr_not_surjective (R := A) (R' := Fin (n / 2))
  rw [← pr_unif_comp uniform, Fintype.card_fin] at rare
  refine le_trans (Law.pr_mono _ fun x => mt fun spans => ?_) rare
  choose v hv using fun a => spans (Pi.single a 1)
  refine ⟨of v * of fun i => (Pi.single (place i) 1 : Block n), Matrix.ext fun a b => ?_⟩
  rw [Matrix.mul_assoc]
  change v a ⬝ᵥ (fun i => Pi.single (place i) 1 ⬝ᵥ foldMatrix n *ᵥ x b) = _
  simp only [single_dotProduct, one_mul, foldMatrix_mulVec]
  rw [dotProduct_comm]
  exact (congrFun (hv a) b).trans (by simp only [Pi.single_apply, Matrix.one_apply, eq_comm (a := a)])

variable (E : Cipher) (M Copy : Type)

/-- The pairs are indexed by a class of positions, a bit of the strings, and a copy. -/
abbrev Slot : Type := Class × M × Copy

/-- The string `d` of Lemma 12.1. It has the matrices, the last one folded, and the plaintexts. For each pair and each
of its positions it has two ciphertext bits and a padded entry. The active entries at the leftover positions are in the
clear. -/
abbrev Labels : Type := (Fin E.rounds → Matrix (ZMod E.n) (ZMod E.n) F2) × (Slot M Copy → Block E.n) ×
  (Slot M Copy → ZMod E.n → F2 × F2 × F2) × (Class → M → F2)

variable {M Copy}

/-- The matrices, with the last one folded. -/
def foldLast (L : Fin E.rounds → Matrix (ZMod E.n) (ZMod E.n) F2) : Fin E.rounds → Matrix (ZMod E.n) (ZMod E.n) F2 :=
  update L E.last (foldMatrix E.n * L E.last)

/-- What is published about the ciphertext `C` at the position `p`, for a table of single bits. -/
def label {n : ℕ} (Y : ZMod n × F2 → F2) (C : Block n) (p : ZMod n) : F2 × F2 × F2 :=
  (C (p + 1), C (-p + 1), fold C p + Y (p + 1, C (p + 1) + 1))

open Classical in
/-- The labels are computed from the table, the key bits at the leftover positions, the matrices and the pairs. -/
def labels (Y : ZMod E.n × F2 → M → F2) (hint : Class → F2) (L : Fin E.rounds → Matrix (ZMod E.n) (ZMod E.n) F2)
    (P C : Slot M Copy → Block E.n) : Labels E M Copy :=
  (foldLast E L, P, fun a p => if Serves a.1 p then label (Y · a.2.1) (C a) p else 0,
    fun j => Y (leftover E.n j + 1, hint j))

/-- The labels for an instance and given plaintexts. -/
def honest (Y : ZMod E.n × F2 → M → F2) (ω : E.Instance) (P : Slot M Copy → Block E.n) : Labels E M Copy :=
  labels E Y (fun j => E.finalKey ω.1 (leftover E.n j + 1)) (E.entries ω.2) P fun a => E.encrypt ω (P a)

/-- If two tables agree on the entries that the final key `k` makes active, then a flip of the block before the last
step turns the labels of one table into those of the other. -/
theorem exists_flip_label {n : ℕ} (c : Class) (k : Block n) {Y Y' : ZMod n × F2 → F2}
    (active : ∀ i, Y (i, k i) = Y' (i, k i)) : ∃ τ : Block n → Block n, Involutive τ ∧ (∀ u, fold (τ u) = fold u) ∧
      ∀ u p, Serves c p → label Y (chi u + k) p = label Y' (chi (τ u) + k) p := by
  obtain ⟨τ, twice, folded, flips⟩ := exists_flip c fun p => Y (p + 1, k (p + 1) + 1) + Y' (p + 1, k (p + 1) + 1)
  refine ⟨τ, twice, folded, fun u p served => ?_⟩
  obtain ⟨first, second, pad⟩ := flips u p served
  simp only [label, fold, Pi.add_apply, first, second] at pad ⊢
  refine Prod.ext rfl (Prod.ext rfl ?_)
  rcases F2.eq_zero_or_one (chi u (p + 1)) with goes_on | stops
  · rw [goes_on] at pad
    simp only [goes_on, zero_add]
    linear_combination -pad - Y' (p + 1, k (p + 1) + 1) * CharTwo.two_eq_zero (R := F2)
  · rw [stops, CharTwo.add_self_eq_zero] at pad
    simp only [stops, add_add_cancel_middle]
    linear_combination -pad + active (p + 1)

variable {A : Type} [Fintype A] [DecidableEq A]

/-- The outputs of the last matrix on the plaintexts `P` are independent after folding. -/
def Independent (ω : E.Instance) (P : A → Block E.n) : Prop :=
  ∃ Λ : Matrix A (ZMod E.n) F2, Λ * (foldMatrix E.n * (ω.2 E.last).val * (of fun a => E.beforeLast ω (P a))ᵀ) = 1

theorem pr_not_independent (ω : E.Instance) :
    ((unif (A → Block E.n)).pr fun P => ¬Independent E ω P) ≤ 2 ^ Fintype.card A / 2 ^ (E.n / 2) := by
  have invertible := Finite.surjective_iff_bijective.1 (mulVec_surjective_iff_isUnit.2 (ω.2 E.last).isUnit)
  have uniform : (law fun (P : A → Block E.n) a => (ω.2 E.last).val *ᵥ E.beforeLast ω (P a)) = unif _ :=
    law_pi_unif (X := fun _ P => (ω.2 E.last).val *ᵥ E.beforeLast ω P) fun _ =>
      law_bijective (invertible.comp (E.beforeLast_bijective _))
  have rare := pr_dependent (n := E.n) (by have := E.n_mod_six; omega) A
  rw [← pr_unif_comp uniform] at rare
  refine le_trans (Law.pr_mono _ fun P => mt fun ⟨Λ, left⟩ => ⟨Λ, ?_⟩) rare
  rw [Matrix.mul_assoc]
  exact left

/-- Flips that keep the folded blocks can be made, for all the plaintexts at once, by a change of the last matrix.
It keeps the folded form of that matrix, and the distribution of the matrices. -/
theorem exists_change_of_matrices (𝓛 : E.Ensemble) (K : Block E.n) (P : A → Block E.n) {τ : A → Block E.n → Block E.n}
    (twice : ∀ a, Involutive (τ a)) (folded : ∀ a u, fold (τ a u) = fold u) :
    ∃ Ψ : E.Matrices → E.Matrices, 𝓛.matrices.map Ψ = 𝓛.matrices ∧
      ∀ L, foldLast E (E.entries (Ψ L)) = foldLast E (E.entries L) ∧
        (Independent E (K, L) P → ∀ a, ∃ u, E.encrypt (K, L) (P a) = chi u + E.finalKey K ∧
          E.encrypt (K, Ψ L) (P a) = chi (τ a u) + E.finalKey K) := by
  let k' := E.roundKey E.last.succ K
  choose Φ involutive spec using fun G : A → Block E.n => exists_matrix_involution (foldMatrix E.n) (of G)ᵀ
    (T := fun X => (of fun a => τ a (Xᵀ a + k') + k')ᵀ)
    (fun X => Matrix.ext fun i a => congrFun (show τ a (τ a (Xᵀ a + k') + k' + k') + k' = Xᵀ a by
      rw [add_add_cancel_right, twice, add_add_cancel_right]) i)
    fun X => Matrix.ext fun i a => congrFun (show foldMatrix E.n *ᵥ (τ a (Xᵀ a + k') + k') = foldMatrix E.n *ᵥ Xᵀ a by
      rw [mulVec_add, foldMatrix_mulVec (τ a _), folded, ← foldMatrix_mulVec, ← mulVec_add, add_add_cancel_right]) i
  let G (L : E.Matrices) (a) := E.beforeLast (K, L) (P a)
  have same (L X) : G (update L E.last X) = G L := funext fun a =>
    congrArg sboxes (E.state_congr K (P a) fun j hj => update_of_ne (Fin.ne_of_lt hj) _ _)
  refine ⟨fun L => update L E.last (Φ (G L) (L E.last)),
    𝓛.map_update_last (fun L => (involutive (G L)).bijective) fun L X => congrArg Φ (same L X),
    fun L => ⟨funext fun i => ?_, fun independent a => ⟨(L E.last).val *ᵥ G L a + k', ?_, ?_⟩⟩⟩
  · by_cases last : i = E.last
    · simp only [foldLast, Cipher.entries, last, update_self, (spec _ _).1]
    · simp only [foldLast, Cipher.entries, update_of_ne last]
  · simpa only [update_eq_self] using E.encrypt_update_last K (P a) L (L E.last)
  · have column : (Φ (G L) (L E.last)).val *ᵥ G L a = τ a ((L E.last).val *ᵥ G L a + k') + k' :=
      funext fun i => congrFun (congrFun ((spec (G L) (L E.last)).2 independent) i) a
    rw [← add_add_cancel_right (τ a _) k', ← column]
    exact E.encrypt_update_last K (P a) L _

/-- **Lemma 12.1(b).** For every key, the labels hardly depend on the inactive entries. -/
theorem close_honest [Fintype M] [Fintype Copy] (𝓛 : E.Ensemble) (K : Block E.n) {Y Y' : ZMod E.n × F2 → M → F2}
    (active : ∀ i, Y (i, E.finalKey K i) = Y' (i, E.finalKey K i)) :
    Close (2 ^ Fintype.card (Slot M Copy) / 2 ^ (E.n / 2))
      ((𝓛.matrices.prod (unif (Slot M Copy → Block E.n))).map fun r => honest E Y (K, r.1) r.2)
      ((𝓛.matrices.prod (unif (Slot M Copy → Block E.n))).map fun r => honest E Y' (K, r.1) r.2) := by
  classical
  choose τ twice folded flips using fun a : Slot M Copy =>
    exists_flip_label a.1 (E.finalKey K) (Y := (Y · a.2.1)) (Y' := (Y' · a.2.1)) fun i => congrFun (active i) _
  choose Ψ invariant spec using fun P => exists_change_of_matrices E 𝓛 K P twice folded
  have change : ((𝓛.matrices.prod (unif _)).map fun r => honest E Y' (K, Ψ r.2 r.1) r.2) =
      (𝓛.matrices.prod (unif _)).map fun r => honest E Y' (K, r.1) r.2 := Law.ext' fun φ => by
    simp only [Law.ex_map, Law.ex_prod']
    exact Law.ex_congr _ fun P => by rw [← Law.ex_map _ (Ψ P) fun L => φ (honest E Y' (K, L) P), invariant]
  rw [← change]
  refine (close_map_map _ _ _).mono <|
    le_trans (Law.pr_mono _ (E' := fun r => ¬Independent E (K, r.1) r.2) fun r => mt fun independent => ?_) ?_
  · obtain ⟨kept, acts⟩ := spec r.2 r.1
    simp only [honest, labels, kept, active, Prod.mk.injEq, true_and, and_true]
    funext a p
    obtain ⟨u, old, new⟩ := acts independent a
    rw [old, new]
    exact ite_congr rfl (flips a u p) fun _ => rfl
  · rw [Law.pr_prod]
    exact Law.ex_le_const _ fun L => pr_not_independent E (K, L)

end CipherToDecoding.Lock
