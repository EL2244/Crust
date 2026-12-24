import SpnFromLpn.Feistel.IdealRound
import SpnFromLpn.Feistel.Laps
import Shared.Cryptography.Pseudorandom.LazyCircuits
import SpnFromLpn.Feistel.Losses

/-!
# The Feistel network is secure (Section 9.2)

The proof has two steps. The round functions are replaced by ideal ones (`exists_ideal_round`), which an attacker does not
notice (`Hybrid.oracleIndist`). And with ideal round functions, the network is secure against any attacker with few
queries (`IsIdeal.queryIndist`).

The paper follows an adaptive attacker through three lists of steps. Here the network is cut in two halves, and each half is
analyzed for fixed queries only, which takes one more lap. The round function is a palindrome, so that the analysis of the
first half also serves for the second.
-/

noncomputable section
namespace SpnFromLpn
open Complexity Cryptography Equiv

namespace Feistel
variable {ν : ℕ} {P : Type} {Φ : KeyedCircuit (P ⊕ P)}

/-- The wires of the registers `r` and `r + 1`. -/
def neighbors (P : Type) (two : 2 ≤ ν) (r : ZMod ν) : P ⊕ P ↪ ZMod ν × P :=
  ⟨Sum.elim (Prod.mk r) (Prod.mk (r + 1)), (Prod.mk_right_injective _).sumElim (Prod.mk_right_injective _) fun _ _ h => by
    have : Fact (1 < ν) := ⟨two⟩
    simpa using congrArg Prod.fst h⟩

theorem length_le_length_network (some : Φ ≠ []) (steps : List (Step ν P)) : steps.length ≤ (network Φ steps).length := by
  induction steps with
  | nil => exact Nat.zero_le _
  | cons step steps ih =>
    have one : 0 < (step.circuit Φ).length := by cases step <;> simp [Step.circuit, List.length_pos_iff, some]
    rw [network] at ih
    rw [network, List.flatMap_cons, List.length_append, List.length_cons]
    omega

/-- Every round function in the network is replaced. -/
theorem hybrid_network [NeZero ν] [Fintype P] {V : Type} [Fintype V] {S n : ℕ} {ε : ℝ}
    {F : ZMod ν → Law (Perm (ZMod ν × P → F2))} (round : ∀ r, Hybrid V S ε n (run ((Step.scramble r).circuit Φ)) (F r))
    (two : 2 ≤ n) (steps : List (Step ν P)) :
    Hybrid V S ε (steps.length * n) (run (network Φ steps)) (idealNetwork F steps) := by
  induction steps with
  | nil => exact .same .one
  | cons step steps ih =>
    rw [network, List.flatMap_cons, run_append, List.length_cons, Nat.succ_mul]
    obtain r | ⟨r, g⟩ := step
    · exact ih.mul (round r)
    · have cheap := (alwaysCheap_run [g.map (Prod.mk r)]).mono two
      rw [Step.circuit]
      rw [run_singleton] at cheap ⊢
      exact ih.mul (.same cheap)

end Feistel

open Feistel in
/-- **One good shuffle is enough.** Suppose that one of the trees shuffles its deck by a pseudorandom function of the
address wires `A`, and that the others only permute their addresses. Then `2 ν` laps make a strong pseudorandom
permutation, up to the chance that two queries share an address. -/
theorem network_isStrong : ∃ C : ℕ, ∀ {k ν : ℕ} [NeZero ν] {trees : List (KeyedCircuit (Register k ⊕ Fin 4))} {A : Type}
    [Fintype A] (e : A ↪ Register k) {Ω : KeyedCircuit (A ⊕ Fin 4)} {steps : List (Step ν (Register k))} {s : ℕ} {ε : ℝ},
    (∀ tree ∈ trees, KeepsAddress tree) → relabel (Sum.map e id) Ω ∈ trees → IsLaps (2 * ν) steps →
    1 ≤ k → k ≤ s → 2 ≤ ν → ν ≤ s → (network (roundFunction trees) steps).length ≤ s →
    ShufflesDeck Ω ((s * 2 ^ Fintype.card A) ^ C) ε →
    IsStrong (run (network (roundFunction trees) steps)) s (s ^ C * (ε + 1 / 2 ^ Fintype.card A)) := by
  refine ⟨25, ?_⟩
  intro k ν _ trees A _ e Ω steps s ε keeps mem laps hk narrow two few short good
  have fewSteps := (length_le_length_network (roundFunction_ne_nil hk (List.ne_nil_of_mem mem)) steps).trans short
  have shortRound : (roundFunction trees).length ≤ s := (length_relabel ..).ge.trans <|
    (sublist_flatMap (Step.circuit (roundFunction trees)) (laps.scramble_mem (by omega) 0)).length_le.trans short
  -- Make the round functions ideal.
  choose F round scrambles symmetric using fun r => exists_ideal_round (neighbors _ two r) e hk keeps mem good
  have hybrid := (hybrid_network (n := 26 * (s * s)) (fun r => (round r).mono (by gcongr)) (by nlinarith) steps).mono
    (Nat.mul_le_mul_right _ fewSteps)
  have unnoticed := hybrid.oracleIndist (s := s) (Indist.nonneg good) <| by
    rw [lookupCost, Fintype.card_sum, Fintype.card_fin]
    exact size_le (by omega) (by simp only [Fintype.card_prod, Fintype.card_fin, ZMod.card]; gcongr)
  -- The ideal network is secure.
  have ideal : IsIdeal ((3 * k : ℕ) / 2 ^ Fintype.card A) F :=
    { scrambles r := by rw [← range_eq_register, ← range_eq_register]; exact scrambles r
      symmetric
      wide := div_le_div₀ (by positivity) (by exact_mod_cast (by omega : 1 ≤ 3 * k)) (by positivity)
        (pow_le_pow_right₀ one_le_two (Fintype.card_le_of_embedding e)) }
  refine (unnoticed.trans (ideal.queryIndist laps fewSteps s).oracleIndist).mono le_rfl
    (advantage_le (Indist.nonneg good) (by omega) narrow ?_)
  rw [Fintype.card_fun, ZMod.card]
  exact Nat.pow_le_pow_right Nat.two_pos (Fintype.card_le_of_embedding (e.trans (.sectR 0 _)))

end SpnFromLpn
