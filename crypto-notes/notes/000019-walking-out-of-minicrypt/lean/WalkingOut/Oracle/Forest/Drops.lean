import WalkingOut.Oracle.Forest.Heights

/-!
# Nobody carries a string far down

On a given path, the letters that would lower the height by `d` bits are all correct with probability `2^(-d)`. Both
halves of the theorem rest on this. A distinguisher cannot bring a string from the top down to where heights can be
read. Nor can a party do so, in one turn, with a string that is too high for Eve.
-/

namespace WalkingOut.Oracle.Forest
variable {W : Forest}

/-- A fresh correctness bit is independent of the path above it. -/
theorem pr_height_and_correct_le {P : W.Cell × Bool → Prop} {c : W.Cell} (fresh : ¬P (c, true)) (x₀ : W.Config)
    (Λ : W.Label → ℕ → Prop) (K : W.Cell → Prop) (t : ℕ) :
    ((unif W.Config).pr fun z => HeightVia Λ K (mix P x₀ z) (W.parent c) t ∧ IsCorrect (mix P x₀ z) c) ≤
      ((unif W.Config).pr fun z => HeightVia Λ K (mix P x₀ z) (W.parent c) t) * (1 / 2 ^ W.drop c) := by
  classical
  refine (pr_fresh fresh x₀ (E := fun x => HeightVia Λ K x (W.parent c) t ∧ IsCorrect x c)
    (b := fun x => if HeightVia Λ K x (W.parent c) t then 1 / 2 ^ W.drop c else 0) fun x => ?_).trans_eq
    (by rw [Law.ex_ite, mul_zero, add_zero])
  split_ifs with above
  · exact (Law.pr_mono _ fun v both => (isCorrect_update v).1 both.2).trans (W.pr_correct_le c)
  · exact (Law.pr_eq_zero _ fun v both => above (both.1.of_update le_rfl)).le

/-- **Drops are rare.** Let the cells `R` have known, distinct children and fresh correctness bits. A path through `R`
that starts at height `a` reaches the label `h` at height `t` with probability at most `2^(t - a)`. -/
theorem drops_are_rare (P : W.Cell × Bool → Prop) (x₀ : W.Config) (R : W.Cell → Prop)
    (known : ∀ c, R c → P (c, false)) (fresh : ∀ c, R c → ¬P (c, true))
    (distinct : ∀ c c', R c → R c' → child x₀ c = child x₀ c' → c = c') (a : ℕ) (h : W.Label) (t : ℕ) :
    ((unif W.Config).pr fun z => FallsFrom a R (mix P x₀ z) h t) ≤ 2 ^ t / 2 ^ a := by
  induction h using (measure W.clock).wf.induction generalizing t with | _ h earlier
  obtain high | low := le_or_gt a t
  · exact (Law.pr_le_one _ _).trans ((one_le_div (by positivity)).2 (pow_le_pow_right₀ one_le_two high))
  -- The path is not empty, so it has a last cell. At most one cell of `R` leads to `h`.
  have last_cell {z} (path : FallsFrom a R (mix P x₀ z) h t) : ∃ c, (R c ∧ child x₀ c = h) ∧
      FallsFrom a R (mix P x₀ z) (W.parent c) (t + W.drop c) ∧ IsCorrect (mix P x₀ z) c := by
    obtain ⟨s, start, le⟩ | ⟨c, mem, leads, rest⟩ := path.inv
    · omega
    · exact ⟨c, ⟨mem, (child_congr (mix_pos (known c mem))).symm.trans leads⟩, rest⟩
  by_cases some : ∃ c, R c ∧ child x₀ c = h
  swap
  · exact (Law.pr_eq_zero _ fun z path => some ((last_cell path).imp fun _ => And.left)).trans_le (by positivity)
  obtain ⟨c, mem, rfl⟩ := some
  calc _ ≤ ((unif W.Config).pr fun z => FallsFrom a R (mix P x₀ z) (W.parent c) (t + W.drop c)) *
          (1 / 2 ^ W.drop c) := by
        refine le_trans (Law.pr_mono _ fun z path => ?_) (pr_height_and_correct_le (fresh c mem) ..)
        obtain ⟨c', ⟨mem', leads⟩, rest⟩ := last_cell path
        rwa [distinct c' c mem' mem leads] at rest
    _ ≤ 2 ^ (t + W.drop c) / 2 ^ a * (1 / 2 ^ W.drop c) := by
        gcongr
        exact earlier _ (clock_parent_lt x₀ c) _
    _ = 2 ^ t / 2 ^ a := by rw [pow_add]; field_simp

end WalkingOut.Oracle.Forest
