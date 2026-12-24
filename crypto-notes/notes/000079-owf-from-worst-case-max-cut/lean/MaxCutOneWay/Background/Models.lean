import MaxCutOneWay.Background.Bits
import MaxCutOneWay.Background.Broken
import MerklePuzzles.Graphs.WithoutCoins
import MerklePuzzles.Models.BothModels

/-!
# From any model to circuits and programs

A reduction that works in every model proves both parts of a theorem. For circuits, the coins are then removed by a
majority vote.
-/

noncomputable section
namespace MaxCutOneWay
open MerklePuzzles Filter

/-- If the coins of a circuit make no difference, they can be set to zero. -/
theorem solvedWithoutCoins_of_pure {P : Problem} {f : P.Input → P.Output} {S : ℝ}
    (h : InSize (fun x => Law.pure (f x)) S) (correct : ∀ x, P.valid x → P.correct x (f x)) :
    P.SolvedWithoutCoins S := by
  obtain ⟨C, ⟨r, -, g, circuit, coins⟩, same⟩ := h
  refine ⟨fun s => g (s, 0), circuit.comp_proj (Complexity.IsProj.id.prodMk (.const _)),
    fun x valid => ⟨f x, ?_, correct x valid⟩⟩
  have possible : g (wires x, 0) ∈ (C (wires x)).support := coins _ ▸ mem_support_law.2 ⟨0, rfl⟩
  rw [same] at possible
  simpa using possible

/-- Every input is valid, and has at most one correct output. -/
def Unambiguous (P : Problem) : Prop := ∀ x, P.valid x ∧ ∀ y y', P.correct x y → P.correct x y' → y = y'

/-- Adleman's theorem, for such a problem. -/
theorem Unambiguous.without_coins {P : Problem} (unique : Unambiguous P) {A : P.Input → Law P.Output} {S S' : ℝ}
    (small : InSize A S) (solves : P.SolvedBy A) (one : 1 ≤ S)
    (larger : Adleman.price (Written.length P.Input + Written.length P.Output + 1) * S ≤ S') :
    P.SolvedWithoutCoins S' := by
  choose f correct using fun x => (A x).exists_of_pr_pos (lt_of_lt_of_le (by norm_num) (solves x (unique x).1))
  have likely (x) : 2 / 3 ≤ (A x).pr (· = f x) :=
    (solves x (unique x).1).trans ((A x).pr_mono fun y hy => (unique x).2 _ _ hy (correct x))
  obtain ⟨circuit, size, computes⟩ := small.without_coins likely one larger
  exact ⟨circuit, size, fun x _ => ⟨f x, computes x, correct x⟩⟩

variable [Scale] {P : ℕ → Problem} {e e' x x' s t τ : ℝ}

/-- The coins of a circuit cost a fixed power of the length of its input and output. -/
theorem eventually_without_coins (unique : ∀ N, Unambiguous (P N))
    (lengths : Grows (fun N => Written.length (P N).Input + Written.length (P N).Output) s) (nonneg : 0 ≤ t)
    (lt : t + 4 * s < τ) : ∀ᶠ N in atTop,
      (∃ A, InSize A ((scale N : ℝ) ^ t) ∧ (P N).SolvedBy A) → (P N).SolvedWithoutCoins ((scale N : ℝ) ^ τ) := by
  have price (L : ℕ → ℕ) (h : Grows L s) : Grows (fun N => Adleman.price (L N + 1)) (4 * s) := by
    have := h.nonneg
    unfold Adleman.price
    exact .infer
  filter_upwards [(price _ lengths).le (τ - t) (by linarith), eventually_one_le_scale]
    with N cheap one ⟨A, small, solves⟩
  refine (unique N).without_coins small solves (Real.one_le_rpow one nonneg)
    ((mul_le_mul_of_nonneg_right cheap (by positivity)).trans ?_)
  rw [← Real.rpow_add (by linarith), sub_add_cancel]

variable {X Y : ℕ → Type} [∀ N, Stored (X N)] [∀ N, Written (X N)] [∀ N, Stored (Y N)] [∀ N, Written (Y N)]
  [∀ N, Finite (X N)] [∀ N, Nonempty (X N)] [∀ N, AllBits (X N)] {f : ∀ N, X N → Y N}

/-- Suppose that in every model, an attacker of cost `n ^ e'` and success `n ^ (-x')` solves the problem at the cost
`n ^ t`. Then slightly better circuits and programs solve it at a slightly higher cost, at each large length at which
they succeed. -/
theorem secure_of_reduction (unique : ∀ N, Unambiguous (P N))
    (lengths : Grows (fun N => Written.length (P N).Input + Written.length (P N).Output) s)
    (cost : 0 ≤ e ∧ e < e') (success : 0 ≤ x ∧ x < x') (time : 0 ≤ t ∧ t + 4 * s < τ)
    (reduction : ∀ model : Model, circuitsAndPrograms ≤ model →
      Passable X e' ∧ Passable Y e' ∧ ∀ good ≤ atTop, Broken f good e' x' → Solvable good t P) :
    (∀ᶠ N in atTop, ¬ (P N).SolvedWithoutCoins ((scale N : ℝ) ^ τ) →
      ∀ A, InSize A ((scale N : ℝ) ^ e) → inversion (f N) A < (scale N : ℝ) ^ (-x)) ∧
    InvertersGiveSolvers scale f (fun N => (scale N : ℝ) ^ e) (fun N => (scale N : ℝ) ^ (-x)) P
      fun N => (scale N : ℝ) ^ τ := by
  have secure {τ : ℝ} (lt : t < τ) : SecureUnder scale P (fun N => (scale N : ℝ) ^ τ) (fun N => inversion (f N))
      (fun N => (scale N : ℝ) ^ e) fun N => (scale N : ℝ) ^ (-x) :=
    secureUnder_of_reduction cost.1 cost.2 lt fun model larger =>
      have ⟨inputs, outputs, solvable⟩ := reduction model larger
      ⟨outputs.readable.known, inputs.readable.known, fun attacker cheap good large succeeds => solvable good large
        ⟨attacker, samples_of_realized cheap outputs inputs, .of_rpow large success.1 success.2 succeeds⟩⟩
  obtain ⟨t', slower, faster⟩ := exists_between (lt_sub_iff_add_lt.2 time.2)
  refine ⟨?_, (secure (by linarith [lengths.nonneg])).programs⟩
  filter_upwards [(secure slower).circuits,
    eventually_without_coins unique lengths (time.1.trans slower.le) (lt_sub_iff_add_lt.1 faster)]
    with N secure deterministic hard using secure (mt deterministic hard)

end MaxCutOneWay
