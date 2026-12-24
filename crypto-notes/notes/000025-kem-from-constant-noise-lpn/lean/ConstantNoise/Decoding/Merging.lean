import ConstantNoise.Decoding.Guessing
import ConstantNoise.Decoding.Variance
import Shared.Probability.Triangular

/-!
# Making a group of rows equal, and the coins of the solver

A linear map that uses up `g` columns makes a group of `g + 1` rows equal. Subtracting one of them is then the same as
subtracting any other, so it is enough to guess that some row of the group is hidden.
-/

noncomputable section
namespace ConstantNoise.Decoding
open Complexity Finset
variable {n k e L g J m c w N : ℕ}

/-- The parts that the rows of the instance play. The group consists of the first row and `g` others. -/
abbrev Role (g J m : ℕ) : Type := Fin g ⊕ Place J m

/-- A linear map onto `c` bits that sends `g` given rows to zero. Elimination finds it. -/
def annihilator : (Fin g → Str (c + g)) → Fin (c + g) → Str c := (exists_annihilator g rfl).choose

/-- The map that sends the differences within the group to zero. -/
def groupMap (H : Role g J m → Str (c + g)) : Fin (c + g) → Str c := annihilator fun i => H (.inl i) + H (.inr first)

/-- The images of the rows, with one row for the whole group. -/
def mergedRows (H : Role g J m → Str (c + g)) : Place J m → Str c := fun p => combine (H (.inr p)) (groupMap H)

/-- The instance after the map. -/
def merged (H : Role g J m → Str (c + g)) (y : Str (c + g)) : (Place J m → Str c) × Str c :=
  (mergedRows H, combine y (groupMap H))

/-- Its first row is hidden if an odd number of the rows of the group were. -/
def mergedSet (x : Role g J m → F2) : Place J m → F2 := (fun p => x (.inr p)) + (∑ i, x (.inl i)) • Pi.single first 1

@[simp] theorem mergedSet_first (x : Role g J m → F2) : mergedSet x first = x (.inr first) + ∑ i, x (.inl i) := by
  simp [mergedSet]

@[simp] theorem mergedSet_inr (x : Role g J m → F2) (p : Fin J ⊕ Fin m) : mergedSet x (.inr p) = x (.inr (.inr p)) := by
  simp [mergedSet]

/-- The merged instance is an instance again, with the hidden rows `mergedSet x`. -/
theorem merged_combine (x : Role g J m → F2) (H : Role g J m → Str (c + g)) :
    merged H (combine x H) = (mergedRows H, combine (mergedSet x) (mergedRows H)) := by
  have equal (i) : combine (H (.inl i)) (groupMap H) = mergedRows H first :=
    LinearBits.add_eq_zero.1 ((add_combine _ _ _).symm.trans
      (((exists_annihilator g rfl).choose_spec.2 fun i => H (.inl i) + H (.inr first)).1 i))
  refine Prod.ext rfl ?_
  show combine (combine x H) _ = combine (mergedSet x) _
  rw [combine_combine, mergedSet, add_combine, smul_combine, single_combine, combine_eq_sum, Fintype.sum_sum_type,
    add_comm, sum_smul]
  simp only [equal]
  rfl

/-- The map depends only on the differences within the group, and is onto. So the merged rows are uniform. -/
theorem law_mergedRows : law (mergedRows (g := g) (J := J) (m := m) (c := c)) = unif _ := by
  let rows (p : (Fin g → Str (c + g)) × (Place J m → Str (c + g))) : Role g J m → Str (c + g) :=
    Sum.elim (fun i => p.1 i + p.2 first) p.2
  have bijective : Function.Bijective rows := Function.bijective_iff_has_inverse.2
    ⟨fun H => (fun i => H (.inl i) + H (.inr first), fun p => H (.inr p)),
      fun p => Prod.ext (funext fun i => LinearBits.add_add_cancel_right (p.1 i) _) rfl,
      fun H => funext fun | .inl i => LinearBits.add_add_cancel_right (H (.inl i)) _ | .inr _ => rfl⟩
  rw [← law_comp (law_bijective bijective)]
  refine law_prod_const fun D => ?_
  have fixed (R) : groupMap (rows (D, R)) = annihilator D :=
    congrArg annihilator (funext fun i => LinearBits.add_add_cancel_right (D i) _)
  unfold mergedRows
  simp only [fixed]
  exact law_pi_unif (X := fun _ z => combine z (annihilator D)) fun _ =>
    law_of_surjective (.mk' (combine · (annihilator D)) fun y z => add_combine y z _)
      ((exists_annihilator g rfl).choose_spec.2 D).2

/-- A toss of the coin for a merged instance and the equation `(r, b)`. -/
def toss (w : ℕ) (E : (Fin (n + L) → Str k) → Law Bool) (data : (Place J m → Str (k + e)) × Str (k + e))
    (r : Fin m → F2) (b : F2) : Law Bool :=
  (unif (Fin e → Str k)).bind fun B => ask w E r b (fun p => refresh B (data.1 p)) (refresh B data.2)

/-- **The probability of a coin hardly depends on the instance.** Here `ρ` gives the row that plays each role. -/
theorem toss_variance (E : (Fin (n + L) → Str k) → Law Bool) (x : Str N) {ρ : Role g J m → Fin N} (hρ : ρ.Bijective)
    (r : Fin m → F2) (b : F2) (result : Bool) :
    let ideal := (idealCoin w E (mergedSet fun s => x (ρ s)) r b).mass result
    ((unif (Fin N → Str (k + e + g))).ex fun H =>
      ((toss w E (merged (fun s => H (ρ s)) (combine x H)) r b).mass result - ideal) ^ 2) ≤ 1 / 2 ^ e * ideal := by
  have sum (H : Fin N → Str (k + e + g)) : combine x H = combine (fun s => x (ρ s)) fun s => H (ρ s) :=
    (hρ.sum_comp fun i => x i • H i).symm
  have uniform : (law fun H : Fin N → Str (k + e + g) => mergedRows fun s => H (ρ s)) = unif _ :=
    (law_comp (law_restrict hρ.1) mergedRows).trans law_mergedRows
  have := refresh_variance (e := e) (fun X => (ask w E r b X (combine (mergedSet fun s => x (ρ s)) X)).mass result)
    (fun _ => Law.mass_nonneg _ _) fun _ => Law.mass_le_one _ _
  rw [← ex_unif_comp uniform] at this
  simp only [sum, merged_combine, toss, refresh_combine]
  exact this

end ConstantNoise.Decoding
