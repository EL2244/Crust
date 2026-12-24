import PlantedXor.Shortening.Halving

/-!
# Iterated shortening (Lemma 13.2)

Take the square root of the length again and again. The spare digits that this needs form a geometric series.
-/

noncomputable section
namespace PlantedXor
open Complexity Cryptography Filter Finset
open scoped Kronecker

variable {D : ℕ} {α : Type} [Setting D α] {P S K J A B I : α → Type} [∀ a, Coded (P a)] [∀ a, Coded (S a)]
  [∀ a, Coded (K a)] [∀ a, Fintype (K a)] [∀ a, Coded (J a)] [∀ a, Fintype (J a)] [∀ a, Coded (A a)] [∀ a, Fintype (A a)]
  [∀ a, Coded (B a)] [∀ a, Fintype (B a)] [∀ a, Coded (I a)] [∀ a, Fintype (I a)] [∀ a, DecidableEq (I a)]
  {κ m ι w g e : ℕ}

/-- **Lemma 13.2.** A coefficient vector of any number `κ` of digits becomes one of `w` digits, given `O(κ + w)` spare
digits. The error has relative rank `O(q ^ (-g))`, with `g` proportional to `w`. -/
theorem iterated_shortening (hK : Sized K κ) (hJ : Listed code J) (hA : Sized A m) (hB : Sized B m) (hI : Sized I ι)
    (long : shorteningCost D * (g + 1) ≤ w) (spare : 8 * D * (κ + w) ≤ ι) (error : m + ι ≤ e + g)
    (admissible : κ + 2 * w + 2 ≤ longest α) :
    Decomposable (fun a (Γ : K a → J a → Matrix (A a) (B a) F2) (key : K a → F2) j =>
      (∑ k, key k • Γ k j) ⊗ₖ (1 : Matrix (I a) (I a) F2)) w e := by
  have two : 2 ≤ D := Setting.two_le α
  have big : 64 * (g + 1) ≤ w := (Nat.mul_le_mul_right _ (le_trans (by omega) (le_shorteningCost D))).trans long
  induction κ using Nat.strongRecOn generalizing K A B I m ι with | _ κ ih
  -- One halving leads to `v` digits. It takes `4 D (v + 1)` of the spare digits, and leaves `rest`.
  obtain ⟨v, hv⟩ : ∃ v, v = max w (κ / 2) := ⟨_, rfl⟩
  have enough {x : ℕ} (le : v + 1 + 2 * x ≤ 2 * (κ + w)) : 4 * D * (v + 1) + 8 * D * x ≤ ι := by
    linear_combination 4 * D * le + spare
  obtain ⟨rest, rfl⟩ : ∃ rest, ι = 4 * D * (v + 1) + rest :=
    Nat.exists_eq_add_of_le (le_trans (Nat.le_add_right _ _) (enough (x := 0) (by omega)))
  have used : v + 1 ≤ 4 * D * (v + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have first := halving (w := v) (e := m + 4 * D * (v + 1) - g) (hK.mono (by omega)) hJ hA hB (.digits _)
    (long.trans (by omega)) (by omega) (by omega)
  have rows := hA.prod (.digits (4 * D * (v + 1)))
  have columns := hB.prod (.digits (4 * D * (v + 1)))
  refine .merge_spare ?_ hJ hA.listed hB.listed hI
  by_cases done : v = w
  · subst done
    exact Decomposable.add_spare first hJ rows.listed columns.listed (.digits rest) (by omega)
  · have left := enough (x := v + 1 + w) (by omega)
    exact Decomposable.shorten_by first (.digits rest) (by omega) fun L =>
      ih (v + 1) (by omega) (.const_mul L v) rows columns (.digits rest) (by omega) (by omega) (by omega)

/-- The same for a family that already has an error. -/
theorem Decomposable.shorten {M : ∀ a, P a → S a → J a → Matrix (A a) (B a) F2} (h : Decomposable M κ e) (hJ : Listed code J)
    (hA : Sized A m) (hB : Sized B m) (hI : Sized I ι) (long : shorteningCost D * (g + 1) ≤ w)
    (spare : 8 * D * (κ + 1 + w) ≤ ι) (error : m ≤ e + g) (admissible : κ + 2 * w + 3 ≤ longest α) :
    Decomposable (fun a p s j => M a p s j ⊗ₖ (1 : Matrix (I a) (I a) F2)) w (e + ι) :=
  h.shorten_by hI le_rfl fun L => iterated_shortening (.const_mul L κ) hJ hA hB hI long spare (by omega) (by omega)

end PlantedXor
