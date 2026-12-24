import PRFDepth.Constructions.Tree
import Shared.Probability.RandomLinear
/-!
# A universal hash function with a short key

To fit in one of the generator's seeds, the key may have only as many bits as the input. A Toeplitz matrix beside an identity
matrix is small enough.
-/
noncomputable section
namespace PRFDepth
open Complexity Cryptography

section
variable {n t : ℕ}

/-- The row `i` of the Toeplitz matrix, applied to the bits of `x` from `t` on. -/
def toeplitz (t : ℕ) (key x : Str n) (i : ℕ) : F2 := ∑ j : Fin n, orZero key (j - i) * if t ≤ j then x j else 0

theorem toeplitz_add (key key' x : Str n) (i : ℕ) :
    toeplitz t (key + key') x i = toeplitz t key x i + toeplitz t key' x i := by
  have add (j : ℕ) : orZero (key + key') j = orZero key j + orZero key' j := by unfold orZero; split <;> simp
  simp only [toeplitz, add, add_mul, Finset.sum_add_distrib]

theorem toeplitz_sub (key x y : Str n) (i : ℕ) : toeplitz t key (x - y) i = toeplitz t key x i - toeplitz t key y i := by
  simp only [toeplitz, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by split <;> simp [mul_sub]

/-- If the first of these bits to be set is `j`, then the bit `j - i` of the key controls the row `i` and leaves the
earlier rows alone. So the rows are uniform. -/
theorem law_toeplitz {x : Str n} (set : ∃ j, t ≤ j ∧ orZero x j ≠ 0) :
    (law fun key (i : Fin t) => toeplitz t key x i) = unif _ := by
  obtain ⟨j, ⟨late, set⟩, first⟩ : ∃ j, (t ≤ j ∧ orZero x j ≠ 0) ∧ ∀ j' < j, ¬(t ≤ j' ∧ orZero x j' ≠ 0) :=
    ⟨_, Nat.find_spec set, fun _ => Nat.find_min set⟩
  have inside : j < n := not_not.1 fun h => set (dite_eq_right h)
  have one : x ⟨j, inside⟩ = 1 := (by decide : ∀ v : F2, v ≠ 0 → v = 1) _ (by simpa [orZero, inside] using set)
  have control (s i : ℕ) (v : F2) (le : i ≤ s) (lt : s < t) :
      toeplitz t (fun u => if u.val = j - s then v else 0) x i = if i = s then v else 0 := by
    rw [toeplitz, Finset.sum_eq_single (⟨j, inside⟩ : Fin n) (fun u _ ne => ?_) (by simp)]
    · simp only [orZero, late, one, ite_true, mul_one]
      grind
    · have := first u
      simp only [orZero, u.2, dite_true] at this ⊢
      split_ifs <;> first | simp only [mul_zero, zero_mul] | grind
  have rows (target : ℕ → F2) (s : ℕ) (hs : s ≤ t) : ∃ key, ∀ i < s, toeplitz t key x i = target i := by
    induction s with
    | zero => simp
    | succ s ih =>
      obtain ⟨key, earlier⟩ := ih (by omega)
      refine ⟨key + fun u => if u.val = j - s then target s - toeplitz t key x s else 0, fun i hi => ?_⟩
      rw [toeplitz_add, control s i _ (by omega) hs]
      split_ifs with last
      exacts [by simp [last], by simpa using earlier i (by omega)]
  exact law_of_surjective
    (AddMonoidHom.mk' (fun key (i : Fin t) => toeplitz t key x i) fun _ _ => funext fun _ => toeplitz_add ..)
    fun target => (rows (orZero target) t le_rfl).imp fun key h => funext fun i => (h i i.2).trans (dite_eq_left i.2)

/-- The bit `i` of a hash value of `t` bits. -/
def hashBit (t : ℕ) (key x : Str n) (i : ℕ) : F2 := orZero x i + toeplitz t key x i

theorem pr_hashBit_eq_le {x y : Str n} (ne : x ≠ y) :
    ((unif (Str n)).pr fun key => ∀ i < t, hashBit t key x i = hashBit t key y i) ≤ 1 / 2 ^ t := by
  have collide (key i) : hashBit t key x i = hashBit t key y i ↔ toeplitz t key (x - y) i = orZero y i - orZero x i := by
    rw [toeplitz_sub, sub_eq_sub_iff_add_eq_add, add_comm, hashBit, hashBit]
  simp only [collide]
  by_cases set : ∃ j, t ≤ j ∧ orZero (x - y) j ≠ 0
  · calc _ ≤ (law fun key (i : Fin t) => toeplitz t key (x - y) i).pr (· = fun i : Fin t => orZero y i - orZero x i) :=
          (unif (Str n)).pr_mono fun key h => funext fun i : Fin t => h i i.2
      _ = _ := by rw [law_toeplitz set, ← card_str, ← mass_unif fun i : Fin t => orZero y i - orZero x i]; rfl
  -- Otherwise the inputs differ only in their first `t` bits, and so do the hash values.
  have tail (j : Fin n) (late : t ≤ j) : (x - y) j = 0 := not_not.1 fun h => set ⟨j, late, by simpa [orZero] using h⟩
  refine (Law.pr_mono _ (E' := fun _ => False) fun key h => ne (funext fun j => ?_)).trans (by simp)
  rcases lt_or_ge j.val t with early | late
  · refine (sub_eq_zero.1 (Eq.symm ?_)).symm
    simpa +contextual [toeplitz, tail, orZero, -Pi.sub_apply] using h j early
  · exact sub_eq_zero.1 (tail j late)

/-- The path of `r` steps that a hash value of `r b` bits chooses, in a tree of arity `2 ^ b`. -/
def hashPath (b r : ℕ) (key x : Str n) (i : ℕ) : Fin (2 ^ b) :=
  numbering (D := Str b) (by simp) fun u => hashBit (r * b) key x (u + b * i)

theorem card_leaves (b r : ℕ) : (Nat.card (Fin r → Fin (2 ^ b)) : ℝ) = 2 ^ (r * b) := by simp [← pow_mul, mul_comm]

theorem hashPath_universal (n b r : ℕ) : (law fun key x : Str n => nodeAt r (hashPath b r key x)).IsUniversalHash := by
  intro x y ne
  rw [pr_law, card_leaves]
  refine (Law.pr_mono _ fun key same i hi => ?_).trans (pr_hashBit_eq_le ne)
  have bit := congrFun ((numbering _).injective (congrFun same (Fin.divNat ⟨i, hi⟩))) (Fin.modNat ⟨i, hi⟩)
  rwa [← Nat.mod_add_div i b]

end

@[ptime] theorem ptime_hashPath {α : Type} {e : α → Tree} {n b r i : α → ℕ} {key x : ∀ a, Str (n a)} (hn : PTime e n)
    (arity : PTime e fun a => 2 ^ b a) (hr : PTime e r) (hkey : PTime e key) (hx : PTime e x) (hi : PTime e i) :
    PTime e fun a => hashPath (b a) (r a) (key a) (x a) (i a) := by
  have hb : PTime e b := arity.log2.congr fun a => Nat.log2_two_pow.symm
  have children : Listed e fun a => Str (b a) := .words hb arity.pbound
  unfold hashPath hashBit toeplitz
  ptime

end PRFDepth
