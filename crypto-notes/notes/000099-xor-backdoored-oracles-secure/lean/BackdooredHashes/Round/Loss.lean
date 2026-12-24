import BackdooredHashes.Analysis.Fixing

/-!
# The loss in a round

The two worlds differ a little at each position that is fixed. The `loss` of a state adds up these differences over the
rest of its chain reaction. The mean is taken in a hybrid experiment, in which the two tables stay independent (Section
8.1).
-/

noncomputable section
namespace BackdooredHashes

variable {I : Type} [DecidableEq I] (P : Parameters)

/-- The cost of fixing position `j`, plus the mean of what is lost `later`. If the distinguisher has not read `j`, the
cost is proportional to `aⱼ² bⱼ²`. If it has, the cost is `2 η + |aⱼ bⱼ|`, and we allow for either reading. -/
def stepLoss (σ : State I) (S : Finset I) (j : I) (later : Symbols → ℝ) : ℝ :=
  if j ∈ S then 2 * P.η + |σ.xorBias j| + max (σ.meanRead P j 0 later) (σ.meanRead P j 1 later)
  else σ.xorBias j ^ 2 / P.c + σ.meanUnread P j later

/-- Exchange the two tables. -/
def State.swap (σ : State I) : State I := ⟨σ.Y, σ.X, σ.U, σ.budget⟩

theorem stepLoss_swap (σ : State I) (S : Finset I) (j : I) (later : Symbols → ℝ) :
    stepLoss P σ.swap S j (fun s => later s.swap) = stepLoss P σ S j later := by
  have bias : σ.swap.xorBias j = σ.xorBias j := mul_comm _ _
  have unread : (σ.swap.meanUnread P j fun s => later s.swap) = σ.meanUnread P j later := Law.ex_comm _ _ _
  have read (b) : (σ.swap.meanRead P j b fun s => later s.swap) = σ.meanRead P j b later := by
    rw [State.meanRead, State.meanRead, State.pairs, State.pairs, Law.ex_prod', Law.ex_prod]
    simp only [State.swap, Prod.swap, add_comm]
  simp only [stepLoss, bias, unread, read]

variable [Fintype I]

/-- The expected cost of the chain reaction from `σ`, when the distinguisher has read the free positions `S`. No more
than `1` can be lost. At the end we set aside `3 η` for each read position that a later round may fix. -/
def loss (σ : State I) (S : Finset I) : ℝ :=
  match _h : σ.next P with
  | none => 3 * P.η * S.card
  | some j => min 1 (stepLoss P σ S j fun s => loss (σ.fix j s) (S.erase j))
termination_by σ.U.card
decreasing_by exact State.card_fix_lt _h s

section
variable {P} {σ : State I} {j : I}

theorem loss_of_none (h : σ.next P = none) (S : Finset I) : loss P σ S = 3 * P.η * S.card := by
  rw [loss]; split <;> simp_all

theorem loss_of_some (h : σ.next P = some j) (S : Finset I) :
    loss P σ S = min 1 (stepLoss P σ S j fun s => loss P (σ.fix j s) (S.erase j)) := by
  rw [loss]; split <;> simp_all

end

theorem loss_nonneg (σ : State I) (S : Finset I) : 0 ≤ loss P σ S := by
  induction σ using State.chain_induction (I := I) P generalizing S with
  | ended σ h => rw [loss_of_none h]; positivity
  | fixing σ j h ih =>
    rw [loss_of_some h, stepLoss]
    refine le_min zero_le_one ?_
    split_ifs
    · exact add_nonneg (by positivity) (le_max_of_le_left (σ.meanRead_nonneg P j 0 fun s => ih s _))
    · exact add_nonneg (by positivity) (Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ fun _ => ih _ _)

positivity_lemma loss_nonneg

theorem loss_le_one (σ : State I) {S : Finset I} (few : S.card ≤ P.n) : loss P σ S ≤ 1 := by
  cases h : σ.next P with
  | none => linarith [loss_of_none h S, P.mul_η_le few, P.ε_le]
  | some j => exact loss_of_some h S ▸ min_le_left _ _

/-- The loss treats the two tables alike. -/
theorem loss_swap (σ : State I) (S : Finset I) : loss P σ.swap S = loss P σ S := by
  have next_swap (σ : State I) : σ.swap.next P = σ.next P := by
    simp only [State.next, State.predictable, State.swap, max_comm]
  induction σ using State.chain_induction (I := I) P generalizing S with
  | ended σ h => rw [loss_of_none h, loss_of_none ((next_swap σ).trans h)]
  | fixing σ j h ih =>
    rw [loss_of_some h, loss_of_some ((next_swap σ).trans h), ← stepLoss_swap P σ]
    exact congrArg _ (congrArg _ (funext fun s => ih s.swap _))

end BackdooredHashes
