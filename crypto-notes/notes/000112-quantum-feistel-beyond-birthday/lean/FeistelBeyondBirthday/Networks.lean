import FeistelBeyondBirthday.Degree.Bias
import Shared.Probability.Basic

/-! # Networks, round by round

A network with independent tables is its first rounds followed by an independent network of the other rounds. -/

noncomputable section
namespace FeistelBeyondBirthday
open Equiv Finset Function

section
variable {Table V : Type} {r s : ℕ} (round : Table → Perm V)

@[simp] theorem firstRounds_zero (key : Fin r → Table) : firstRounds round key 0 = 1 := rfl

theorem firstRounds_succ (key : Fin r → Table) {h : ℕ} (hr : h < r) :
    firstRounds round key (h + 1) = round (key ⟨h, hr⟩) * firstRounds round key h := by
  rw [firstRounds, dite_eq_left hr]

/-- The first `h` rounds depend only on the first `h` tables. -/
theorem firstRounds_congr {key key' : Fin r → Table} {h : ℕ} (same : ∀ i : Fin r, i.val < h → key i = key' i) :
    firstRounds round key h = firstRounds round key' h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [firstRounds, firstRounds, ih fun i hi => same i (by omega)]
    split_ifs with hr
    · rw [same ⟨h, hr⟩ h.lt_succ_self]
    · rfl

theorem firstRounds_tail (key : Fin (r + 1) → Table) (h : ℕ) :
    firstRounds round key (h + 1) = firstRounds round (Fin.tail key) h * round (key 0) := by
  induction h with
  | zero => simp [firstRounds]
  | succ h ih =>
    rw [firstRounds, ih, ← mul_assoc]
    simp only [firstRounds, Nat.add_lt_add_iff_right]
    rfl

theorem firstRounds_castAdd (key : Fin (r + s) → Table) {h : ℕ} (hr : h ≤ r) :
    firstRounds round (fun i => key (Fin.castAdd s i)) h = firstRounds round key h := by
  induction h with
  | zero => rfl
  | succ h ih => rw [firstRounds_succ _ _ hr, firstRounds_succ _ _ (by omega : h < r + s), ih (by omega)]; rfl

theorem firstRounds_add (key : Fin (r + s) → Table) {h : ℕ} (hs : h ≤ s) :
    firstRounds round key (r + h) = firstRounds round (fun i => key (Fin.natAdd r i)) h * firstRounds round key r := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [← add_assoc, firstRounds_succ _ _ hs, firstRounds_succ _ _ (by omega : r + h < r + s), ih (by omega), mul_assoc]; rfl

theorem network_add (key : Fin (r + s) → Table) :
    network round key = network round (fun i => key (Fin.natAdd r i)) * network round fun i => key (Fin.castAdd s i) := by
  simp only [network, firstRounds_add round key le_rfl, firstRounds_castAdd round key le_rfl]

/-- The first `r` tables of a key are independent of the last `s`. -/
theorem pi_map_split (tables : Fin (r + s) → Law Table) :
    ((Law.pi tables).map fun key => (fun i => key (Fin.castAdd s i), fun i => key (Fin.natAdd r i))) =
      (Law.pi fun i => tables (Fin.castAdd s i)).prod (Law.pi fun i => tables (Fin.natAdd r i)) := by
  refine (Law.eq_map_of_mass_equiv (Fin.appendEquiv r s).symm fun key => ?_).symm
  simp only [Law.mass_prod, Law.mass_pi, Fin.prod_univ_add]; rfl

theorem pi_map_network_add (tables : Fin (r + s) → Law Table) :
    (Law.pi tables).map (network round) =
      andThen ((Law.pi fun i => tables (Fin.castAdd s i)).map (network round))
        ((Law.pi fun i => tables (Fin.natAdd r i)).map (network round)) := by
  have := congrArg (Law.map · fun keys => network round keys.2 * network round keys.1) (pi_map_split tables)
  simp only [Law.map_map, ← network_add] at this
  exact this

end

theorem balanced_add (b r s : ℕ) : balanced b (r + s) = andThen (balanced b r) (balanced b s) := by
  simp only [balanced, unif_fun (Fin _) (Word b → Word b)]
  exact pi_map_network_add feistelRound _

end FeistelBeyondBirthday
