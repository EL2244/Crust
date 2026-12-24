import RingLPN.Ring.Basic

/-! # Uniform elements of a given parity -/

noncomputable section
namespace RingLPN.Cyclic
open Complexity

variable {n : ℕ} [NeZero n]

theorem pr_parity (β : F2) : (unif (R n)).pr (·.parity = β) = 1 / 2 := by
  have uniform : law (R.parity : R n → F2) = unif F2 :=
    law_of_surjective (.mk' (R.parity (n := n)) (by simp)) fun b => ⟨b • 1, by simp⟩
  simpa using pr_eq_of_unif uniform β

/-- To draw a uniform element of parity `β`, draw any element and correct its parity with a fixed `u` of odd weight. -/
theorem withParity_eq_law {u : R n} (odd : u.parity = 1) (β : F2) :
    withParity n β = law fun x : R n => x + (x.parity + β) • u := Law.ext' fun g => by
  let part (x : R n) : ℝ := if x.parity = β then g x else 0
  have split (x : R n) : g (x + (x.parity + β) • u) = part x + part (x + u) := by
    obtain h | h := F2.eq_zero_or_one x.parity <;> obtain rfl | rfl := F2.eq_zero_or_one β <;> simp [part, h, odd]
  rw [ex_law, Law.ex_congr _ split, Law.ex_add, ex_unif_comp (law_add_right u) part, withParity,
    Law.ex_cond (by rw [pr_parity]; norm_num), pr_parity]
  ring

end RingLPN.Cyclic
