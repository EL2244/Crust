import NoQuantumKEM.BlackBox.Inversion
import Shared.LinearAlgebra.Growth

/-!
# A reduction with an adversary is an inverter

If the adversary makes polynomially many queries, then the output of the two together has polynomial degree in the
values of `F`.
-/

noncomputable section
namespace NoQuantumKEM
open Matrix Shared Shared.Quantum

variable {Challenge : ℕ → Register} {κ d : ℕ} {A : LengthPreserving → ∀ κ, Op (Challenge κ) → Op Bool}

theorem isChannel_callAdversary {A : ∀ κ, Op (Challenge κ) → Op Bool} {N : ℕ} (h : ∀ κ : Fin N, IsChannel (A κ)) :
    IsChannel (callAdversary A (N := N)) :=
  isChannel_iff.2 ⟨.sum fun κ => (h κ).hasKraus.comp (hasKraus_submatrix _), fun ρ => by
    rw [callAdversary, trace_sum, Finset.sum_congr rfl fun κ _ => (h κ).trace_eq _]
    exact (Fintype.sum_sigma fun c => ρ c c).symm⟩

theorem channelOfDegree_callAdversary {N : ℕ} (h : ∀ κ : Fin N, ChannelOfDegree d fun F => A F κ) :
    ChannelOfDegree d fun F => callAdversary (A F) (N := N) where
  isChannel F := isChannel_callAdversary fun κ => (h κ).isChannel F
  degree input := .sum fun κ _ => (h κ).degree <| .matrix fun c c' => input.matrix_apply ⟨κ, c⟩ ⟨κ, c'⟩

/-- The reduction, run with an adversary that has the oracle too. -/
def Reduction.inverter (R : Reduction Challenge κ) (A : LengthPreserving → ∀ κ, Op (Challenge κ) → Op Bool) :
    Inverter κ := fun y F =>
  R.finish.run (oracleOf F) <| R.rounds.foldl (fun ρ round => onLeft (callAdversary (A F)) (round.run (oracleOf F) ρ))
    (ketbra (ket (false, R.start y)) (ket (false, R.start y)))

theorem Reduction.inverter_ofDegree (R : Reduction Challenge κ)
    (h : ∀ κ' : Fin (R.largestParameter + 1), ChannelOfDegree d fun F => A F κ') (y : BitString κ) :
    StateOfDegree ((d + 2) * R.cost) (R.inverter A y) := by
  have rounds : ∀ {e : ℕ} {first : LengthPreserving → Op (Bool × R.Memory)}, StateOfDegree e first →
      StateOfDegree ((d + 2) * (R.rounds.map fun round => round.queries + 1).sum + e) fun F =>
        R.rounds.foldl (fun ρ round => onLeft (callAdversary (A F)) (round.run (oracleOf F) ρ)) (first F) := by
    induction R.rounds with
    | nil => exact fun first => first.mono (by simp)
    | cons round rest ih =>
      refine fun first => (ih <| ((channelOfDegree_callAdversary h).onLeft R.Memory).apply <|
        (channelOfDegree_queries (le_refl round.queries)).apply first).mono ?_
      rw [List.map_cons, List.sum_cons]
      linarith [Nat.zero_le (d * round.queries)]
  refine ((channelOfDegree_queries (le_refl R.finish.queries)).apply (rounds (stateOfDegree_ket _))).mono ?_
  unfold Reduction.cost
  linarith [Nat.zero_le (d * R.finish.queries), Nat.zero_le ((d + 2) * R.largestParameter)]

theorem Reduction.hasPolynomialDegree {R : ∀ κ, Reduction Challenge κ} (cheap : PolyBounded fun κ => (R κ).cost)
    {L : ℕ → ℕ} {A : ∀ κ, QueryChannel (QueryUpTo (L κ)) (Challenge κ) Bool}
    (few : PolyBounded fun κ => (A κ).queries) :
    HasPolynomialDegree fun κ => (R κ).inverter fun F κ' => (A κ').run (oracleOf F) := by
  obtain ⟨q, polynomial, monotone, queries⟩ := few.exists_monotone
  refine ⟨fun κ => (2 * q (R κ).cost + 2) * (R κ).cost,
    (((PolyBounded.const 2).mul (polynomial.comp cheap)).add (.const 2)).mul cheap,
    fun κ => (R κ).inverter_ofDegree fun κ' => channelOfDegree_queries ((queries κ').trans (monotone ?_))⟩
  exact κ'.is_le.trans (Nat.le_add_left _ _)

end NoQuantumKEM
