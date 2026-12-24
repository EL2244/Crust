import BranchingTimeSpace.Box
import BranchingTimeSpace.Product
import Shared.Complexity.Math.F2

/-!
# A flipped bit hides its location (Steps 3 and 4 of Proposition 3.3)

This is the central idea of the paper, and no program occurs in it. Red has blind spots in the first two blocks and blue in
the next two. They may depend on the input in any way, provided that a player's blind spots do not move when the input
changes only there. We write the input as a public string `w` plus four lists of random flips. The event that all flips
land in blind spots is then a product of four checks, each of which ignores one list, so that Lemma 3.2 applies.
-/

noncomputable section

namespace BranchingTimeSpace

open Finset

/-- The two players: red is `true` and blue is `false`. -/
abbrev Color := Bool

/-- The player who is to miss the flips in block `j`. -/
def owner (j : Fin 4) : Color := j < 2

/-- The other block of the same player. -/
def partner : Fin 4 → Fin 4 := ![1, 0, 3, 2]

variable {N m : ℕ}

/-- The sets `U j x`, of positions in block `j`, are blind spots: they stay the same if the input `x` is changed only in
the blind spots of their owner. -/
def AreBlindSpots (U : Fin 4 → Input N → Finset (Fin N)) : Prop :=
  ∀ j x y, (∀ q, (∀ j', owner j' = owner j → ∀ i ∈ U j' x, q ≠ (j'.castSucc, i)) → y q = x q) → U j y = U j x

/-- The flips in the two blocks of the player `c`. -/
def flipsOf (c : Color) (u : Fin 4 → Fin m → Fin N) : Input N := ∑ j with owner j = c, flips j (u j)

theorem sum_flips (c : Color) (u : Fin 4 → Fin m → Fin N) : ∑ j, flips j (u j) = flipsOf (!c) u + flipsOf c u := by
  rw [← sum_filter_not_add_sum_filter univ (owner · = c)]
  simp only [flipsOf, Bool.eq_not]

section Checks

variable (U : Fin 4 → Input N → Finset (Fin N))

/-- Both lists of the player `c` lie in its blind spots on the input `x`. -/
def Lucky (c : Color) (u : Fin 4 → Fin m → Fin N) (x : Input N) : Prop := ∀ j, owner j = c → ∀ t, u j t ∈ U j x

/-- Check `j` finds the blind spots of the owner of block `j` from the public string and the other player's flips alone,
and compares them with the owner's other list. -/
def check (w : Input N) (j : Fin 4) (u : Fin 4 → Fin m → Fin N) : ℝ :=
  if ∀ t, u (partner j) t ∈ U (partner j) (w + flipsOf (!owner j) u) then 1 else 0

theorem abs_check_le (w : Input N) (j : Fin 4) (u : Fin 4 → Fin m → Fin N) : |check U w j u| ≤ 1 := by
  unfold check
  split_ifs <;> simp

/-- Check `j` ignores list `j`. -/
theorem dependsOn_check (w : Input N) (j : Fin 4) : DependsOn (check (m := m) U w j) {j}ᶜ := by
  intro u v agree
  have others : flipsOf (!owner j) u = flipsOf (!owner j) v :=
    sum_congr rfl fun j' h => by rw [agree j' (by rintro rfl; simp at h)]
  simp only [check, others, agree (partner j) ((by decide : ∀ j, partner j ≠ j) j)]

variable {U}

/-- A player cannot tell whether the flips in its blind spots have been made. -/
theorem AreBlindSpots.lucky_add_iff (blind : AreBlindSpots U) {c : Color} {u : Fin 4 → Fin m → Fin N} {x : Input N} :
    Lucky U c u (x + flipsOf c u) ↔ Lucky U c u x := by
  have flip (x) (lucky : Lucky U c u x) : Lucky U c u (x + flipsOf c u) := by
    rintro j rfl
    rw [blind j x _ fun q outside => ?_]
    · exact lucky j rfl
    rw [Pi.add_apply, flipsOf, Finset.sum_apply, sum_eq_zero, add_zero]
    intro j' mem
    have same := (mem_filter.1 mem).2
    exact flips_apply_eq_zero fun t => outside j' same _ (lucky j' same t)
  exact ⟨fun h => by simpa only [add_assoc, ZModModule.add_self, add_zero] using flip _ h, flip x⟩

/-- **Step 4.** The four checks together say that every flip has landed in a blind spot of the finished input. -/
theorem AreBlindSpots.prod_check (blind : AreBlindSpots U) (w : Input N) (u : Fin 4 → Fin m → Fin N) :
    ∏ j, check U w j u = if ∀ j t, u j t ∈ U j (w + ∑ j, flips j (u j)) then 1 else 0 := by
  have view (c) : Lucky U c u (w + ∑ j, flips j (u j)) ↔ Lucky U c u (w + flipsOf (!c) u) := by
    rw [sum_flips c, ← add_assoc, blind.lucky_add_iff]
  have pairs : ∀ j, owner (partner j) = owner j ∧ partner (partner j) = j := by decide
  have all : (∀ j t, u (partner j) t ∈ U (partner j) (w + flipsOf (!owner j) u)) ↔ ∀ j t, u j t ∈ U j (w + ∑ j, flips j (u j)) :=
    ⟨fun h j => (view (owner j)).2 (fun j' same => by simpa only [pairs, same] using h (partner j')) j rfl,
      fun h j => (view (owner j)).1 (fun j _ => h j) _ (pairs j).1⟩
  simp only [check, Fintype.prod_boole, all]

end Checks

variable [NeZero N]

/-- Two versions of a list of `m` flips differ by `2m` flips, so `Δ` is the right side of Lemma 3.2, averaged over the public
string. -/
theorem Δ_eq_ex_boxMean (m : ℕ) (f : Input N → Bit) : Δ m f = (unif (Input N)).ex fun w =>
    boxMean (fun _ => unif (Fin m → Fin N)) fun u => bitSign (f (w + ∑ j, flips j (u j))) := by
  have e : Bit × Fin m ≃ Fin (2 * m) := Fintype.equivOfCardEq (by simp)
  let halves : (Fin 4 → Fin (2 * m) → Fin N) ≃ (Fin 4 → Bit → Fin m → Fin N) :=
    ⟨fun u j b t => u j (e (b, t)), fun u j s => u j (e.symm s).1 (e.symm s).2, fun u => by simp, fun u => by simp⟩
  have corner (u j) (b : Bit) : flips j (halves u j 0) + b • flips j (u j) = flips j (halves u j b) := by
    have split : flips j (u j) = flips j (halves u j 0) + flips j (halves u j 1) := by
      rw [flips, ← e.sum_comp, Fintype.sum_prod_type]
      exact Fin.sum_univ_two _
    obtain rfl | rfl := Complexity.F2.eq_zero_or_one b
    · rw [zero_smul, add_zero]
    · rw [one_smul, split, ← add_assoc, ZModModule.add_self, zero_add]
  simp only [boxMean, Law.iid, ← unif_pi]
  rw [Law.ex_comm, ← ex_unif_equiv halves]
  refine Law.ex_congr _ fun u => ?_
  rw [← ex_unif_comp (law_add_right (∑ j, flips j (halves u j 0)))]
  simp only [add_assoc, ← sum_add_distrib, corner]

/-- **Steps 3 and 4.** Weight each input by the chance that four random lists land in its blind spots. Under this weight
the bias of `f` is at most the sixteenth root of `Δ`. -/
theorem AreBlindSpots.pow_bias_le {U : Fin 4 → Input N → Finset (Fin N)} (blind : AreBlindSpots U) (m : ℕ) (f : Input N → Bit) :
    ((unif (Input N)).ex fun x => bitSign (f x) * ∏ j, (#(U j x) / N : ℝ) ^ m) ^ 16 ≤ Δ m f := by
  let inputs := unif (Input N)
  let lists := Law.pi fun _ : Fin 4 => unif (Fin m → Fin N)
  have luck (x) : ∏ j, (#(U j x) / N : ℝ) ^ m = lists.ex fun u => if ∀ j t, u j t ∈ U j x then 1 else 0 := by
    rw [← Law.pr_eq, Law.pr_pi_forall _ fun j (v : Fin m → Fin N) => ∀ t, v t ∈ U j x]
    exact prod_congr rfl fun j _ => by rw [pr_unif_forall (· ∈ U j x), pr_unif_mem, Fintype.card_fin, Fintype.card_fin]
  have checks : (inputs.ex fun x => bitSign (f x) * ∏ j, (#(U j x) / N : ℝ) ^ m) =
      inputs.ex fun w => lists.ex fun u => bitSign (f (w + ∑ j, flips j (u j))) * ∏ j, check U w j u := by
    simp only [luck, ← Law.ex_const_mul, blind.prod_check]
    rw [inputs.ex_comm, inputs.ex_comm]
    exact lists.ex_congr fun u => (ex_unif_comp (law_add_right (∑ j, flips j (u j))) _).symm
  rw [checks, Δ_eq_ex_boxMean]
  exact (inputs.jensen_even_pow _ (by decide)).trans
    (inputs.ex_mono fun w => pow_ex_le_boxMean _ _ (check U w) (abs_check_le U w) (dependsOn_check U w))

theorem Δ_nonneg (m : ℕ) (f : Input N → Bit) : 0 ≤ Δ m f :=
  (Even.pow_nonneg (by decide) _).trans (AreBlindSpots.pow_bias_le (U := fun _ _ => ∅) (fun _ _ _ _ => rfl) m f)

theorem abs_le_root_Δ {a : ℝ} {f : Input N → Bit} (h : a ^ 16 ≤ Δ m f) : |a| ≤ Δ m f ^ (1 / 16 : ℝ) := by
  rwa [one_div, Real.le_rpow_inv_iff_of_pos (abs_nonneg a) (Δ_nonneg m f) (by norm_num), Real.rpow_ofNat, Even.pow_abs (by decide)]

end BranchingTimeSpace
