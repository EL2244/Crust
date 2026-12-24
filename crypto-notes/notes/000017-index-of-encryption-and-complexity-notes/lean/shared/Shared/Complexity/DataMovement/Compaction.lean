import Shared.Complexity.DataMovement.Concentrator
import Shared.Complexity.DataMovement.UnequalSteps

/-!
# Compaction

The few marked items of a long list are moved into a short one, by halving the list again and again. The costs form a
geometric series, so items of at least logarithmic length are moved with a constant number of gates for each bit.
-/

noncomputable section
namespace Complexity
set_option synthInstance.maxSize 1024

/-- The list `y` consists of items of `x`, contains all the marked ones, and has as many marks. -/
structure KeepsMarked {I J Y : Type} [Fintype I] [Fintype J] (x : I → Bool × Y) (y : J → Bool × Y) : Prop where
  genuine : ∀ j, ∃ i, (y j).2 = (x i).2
  complete : ∀ i, (x i).1 → ∃ j, y j = x i
  marks_eq : (marks fun j => (y j).1) = marks fun i => (x i).1

namespace Compaction
variable {I J K Y : Type}

/-- Move the items through a concentrator. -/
def halve [DecidableEq J] (C : Concentrator I J) (x : I → Bool × Y) (j : J) : Bool × Y :=
  (C.occupied (fun i => (x i).1) j, (x (C.source (fun i => (x i).1) j)).2)

theorem keepsMarked_halve [Fintype I] [Fintype J] [Fintype K] [DecidableEq K] {x : I → Bool × Y} {y : J → Bool × Y}
    {C : Concentrator J K} (keeps : KeepsMarked x y) (works : C.Works fun j => (y j).1) : KeepsMarked x (halve C y) where
  genuine _ := keeps.genuine _
  complete i marked := by
    obtain ⟨j, eq⟩ := keeps.complete i marked
    rw [← eq] at marked ⊢
    exact ⟨C.target _ j, Prod.ext ((works.occupied_target marked).trans marked.symm) (congrArg (y · |>.2) (works j marked))⟩
  marks_eq := works.marks_occupied.trans keeps.marks_eq

/-- Place number `i` of a list of length `2 ^ r`, counted cyclically. -/
def wrap (r i : ℕ) : Fin (2 ^ r) := ⟨i % 2 ^ r, Nat.mod_lt _ (Nat.two_pow_pos r)⟩

/-- A list cut down, or repeated, to the length `2 ^ t`. -/
def fit {r : ℕ} (t : ℕ) (x : Fin (2 ^ r) → Y) (j : Fin (2 ^ t)) : Y := x (wrap r j)

theorem fit_self {r : ℕ} (x : Fin (2 ^ r) → Y) : fit r x = x := funext fun j => congrArg x (Fin.ext (Nat.mod_eq_of_lt j.2))

theorem fit_fit {r t : ℕ} (le : t ≤ r) (x : Fin (2 ^ t) → Y) : fit t (fit r x) = x :=
  funext fun j => congrArg x <| Fin.ext <| by
    simp [wrap, Nat.mod_eq_of_lt (j.2.trans_le (Nat.pow_le_pow_right two_pos le)), Nat.mod_eq_of_lt j.2]

variable (C : ∀ r, Concentrator (Fin (2 ^ (r + 1))) (Fin (2 ^ r)))

/-- The list after `i` halvings. It keeps its length, but only the first `2 ^ (r - i)` places matter. -/
def halvings (r : ℕ) : ℕ → (Fin (2 ^ r) → Bool × Y) → Fin (2 ^ r) → Bool × Y
  | 0, x => x
  | i + 1, x => fit r (halve (C (r - (i + 1))) (fit _ (halvings r i x)))

variable {C} {c : ℕ}

theorem keepsMarked_halvings (halving : IsHalving C c) {r i t : ℕ} (x : Fin (2 ^ r) → Bool × Y) (sum : i + t = r)
    (few : i = 0 ∨ c * (marks fun j => (x j).1) ≤ 2 ^ t) : KeepsMarked x (fit t (halvings C r i x)) := by
  induction i generalizing t with
  | zero =>
    obtain rfl : t = r := by omega
    rw [halvings, fit_self]
    exact ⟨fun j => ⟨j, rfl⟩, fun j _ => ⟨j, rfl⟩, rfl⟩
  | succ i ih =>
    obtain rfl : t = r - (i + 1) := by omega
    replace few := few.resolve_left i.succ_ne_zero
    have keeps := ih (t := r - (i + 1) + 1) (by omega) (.inr (few.trans (Nat.pow_le_pow_right two_pos (Nat.le_succ _))))
    rw [halvings, fit_fit (Nat.sub_le ..)]
    exact keepsMarked_halve keeps (halving.works _ _ (keeps.marks_eq ▸ few))

theorem sum_halves {r n : ℕ} (le : n ≤ r) : ∑ i : Fin n, 2 ^ (r - (i + 1)) + 2 ^ (r - n) = 2 ^ r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← ih (by omega), Fin.sum_univ_castSucc, show r - n = r - (n + 1) + 1 by omega, pow_succ]
    simp only [Fin.val_castSucc, Fin.val_last]
    omega

end Compaction

open Compaction
variable {α : Type} {e : α → Tree} {r t : α → ℕ} {Y : α → Type} [∀ a, Bits (Y a)] [∀ a, Coded (Idx (Y a))]
  {C : ∀ r, Concentrator (Fin (2 ^ (r + 1))) (Fin (2 ^ r))} {c : ℕ}

theorem IsHalving.uCircO_halve (halving : IsHalving C c) (hr : PTime e r) (small : PBound e fun a => 2 ^ r a)
    (hY : Listed e fun a => Idx (Y a)) :
    UCircO e (fun a => halve (Y := Y a) (C (r a))) fun a => 2 ^ r a * (r a + 1 + len (Y a)) := by
  obtain ⟨target, source⟩ := halving.steers hr small
  have newMarks := (UCircO.occupied (.powNat (.const 2) hr small) hr (fun _ => le_rfl) target source).mono
    fun a => Nat.mul_le_mul_left (2 ^ r a) (Nat.le_add_right (r a + 1) (len (Y a)))
  exact (((newMarks.inputs _ UProj.id.fst).prodMk (source Y hY)).inputs
    (fun a (x : Fin (2 ^ (r a + 1)) → Bool × Y a) => (fun i => (x i).1, fun i => (x i).2)) (by ptime)).outputs
    (fun a y j => (y.1 j, y.2 j)) (by ptime)

theorem UProj.fit (hr : PTime e r) (small : PBound e fun a => 2 ^ r a) : UProj e fun a => fit (Y := Y a) (r := r a) (t a) := by
  unfold Compaction.fit wrap
  ptime

theorem IsHalving.uCircO_halvings (halving : IsHalving C c) (hr : PTime e r) (ht : PTime e t) (small : PBound e fun a => 2 ^ r a)
    (hY : Listed e fun a => Idx (Y a)) :
    UCircO e (fun a => halvings (Y := Y a) C (r a) (r a - t a)) fun a => 2 ^ r a * (r a + 1 + len (Y a)) := by
  have hρ : PTime (ext e fun a => Fin (r a - t a)) fun p => r p.1 - (p.2 + 1) := by ptime
  have small' : PBound (ext e fun a => Fin (r a - t a)) fun p => 2 ^ r p.1 := small.pull _ ptree_ext
  have smaller : PBound (ext e fun a => Fin (r a - t a)) fun p => 2 ^ (r p.1 - (p.2 + 1)) :=
    small'.two_pow_of_le fun _ => Nat.sub_le ..
  obtain ⟨K, step⟩ := ((halving.uCircO_halve hρ smaller (hY.pull _ ptree_ext)).inputs _ (.fit hr.weaken small')).outputs _
    (.fit (t := fun p => r p.1) hρ smaller)
  refine (UCirc.iterate_sum (hr.subNat ht) (by ptime) (fun a => halvings (Y := Y a) C (r a)) step (fun _ _ => rfl)
    fun _ _ _ => rfl).bigO.of_le_mul (2 * K) fun a => ?_
  calc ∑ i : Fin (r a - t a), K * (2 ^ (r a - (i + 1)) * (r a - (i + 1) + 1 + len (Y a)) + 1)
      ≤ ∑ i : Fin (r a - t a), 2 * K * (2 ^ (r a - (i + 1)) * (r a + 1 + len (Y a))) := Finset.sum_le_sum fun i _ => by
        have pos : 0 < 2 ^ (r a - (i + 1)) * (r a + 1 + len (Y a)) := by positivity
        have le : 2 ^ (r a - (i + 1)) * (r a - (i + 1) + 1 + len (Y a)) ≤ 2 ^ (r a - (i + 1)) * (r a + 1 + len (Y a)) :=
          Nat.mul_le_mul_left _ (by omega)
        rw [mul_comm 2 K, mul_assoc K]
        exact Nat.mul_le_mul_left K (by omega)
    _ ≤ 2 * K * (2 ^ r a * (r a + 1 + len (Y a))) := by
      rw [← Finset.mul_sum, ← Finset.sum_mul]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le.intro (sum_halves (Nat.sub_le ..))))

/-- **Compaction.** A list of length `2 ^ r` with at most `2 ^ t / c` marks is shortened to the length `2 ^ t`. -/
theorem exists_compaction : ∃ c : ℕ, ∀ {α : Type} {e : α → Tree} {r t : α → ℕ} (Y : α → Type) [∀ a, Bits (Y a)]
    [∀ a, Coded (Idx (Y a))], PTime e r → PTime e t → (PBound e fun a => 2 ^ r a) → (Listed e fun a => Idx (Y a)) →
    ∃ compact : ∀ a, (Fin (2 ^ r a) → Bool × Y a) → Fin (2 ^ t a) → Bool × Y a,
      (UCircO e compact fun a => 2 ^ r a * (r a + 1 + len (Y a))) ∧
      ∀ a x, t a = r a ∨ t a ≤ r a ∧ c * (marks fun i => (x i).1) ≤ 2 ^ t a → KeepsMarked x (compact a x) := by
  obtain ⟨C, c, halving⟩ := exists_isHalving
  exact ⟨c, fun {α e r t} Y _ _ hr ht small hY =>
    ⟨_, (halving.uCircO_halvings hr ht small hY).outputs _ (.fit (t := t) hr small),
      fun a x few => keepsMarked_halvings halving x (by omega) (by omega)⟩⟩

end Complexity
