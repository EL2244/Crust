import QuantumSponge.Parties.Queries
import Shared.Quantum.Algorithms.Oracles

/-! # Answering a simulator's hash queries from another oracle -/

noncomputable section
namespace QuantumSponge
open Matrix Shared.Quantum
variable {Q Msg J X Y : Type} [Fintype Q] [DecidableEq Q] [DecidableEq Msg] {length : Msg → ℕ∞}

/-- If a hash query takes `c` queries to `G`, then a call with at most `n` hash queries takes `c n`. -/
theorem Simulator.call_of_oracle [Fintype X] [DecidableEq X] [Nonempty X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
    (S : Simulator Q length) {t n c : ℕ} (few : S.queries t ≤ n) {H : J → Hash Msg} {G : J → X → Y}
    (h : QueryImplements (fun j => standardOracle (G j)) (fun j => hashQuery length (H j) (S.requests t)) c) :
    QueryImplements (fun j => standardOracle (G j)) (fun j => S.call (H j) t) (c * n) :=
  (((S.usesQueries t).queryImplements.comp H).substitute (h.either_one Unit)).mono (Nat.mul_le_mul_left c few)

/-- A kind of hash query serves for every smaller kind. -/
theorem hashQuery_of_subset (length : Msg → ℕ∞) {T T' : Finset (Msg × ℕ)} (sub : T ⊆ T') :
    QueryImplements (fun H => hashQuery length H T') (fun H => hashQuery length H T) 1 :=
  (QueryImplements.affine _ (fun u : T => (⟨u.1, sub u.2⟩ : T'))
    (fun _ (y : Word (T'.sup Prod.snd)) (i : Fin (T.sup Prod.snd)) => y (i.castLE (Finset.sup_mono sub))) (fun _ _ _ => rfl)
    fun _ => 0).congr fun _ => congrArg standardOracle (funext fun _ => add_zero _)

end QuantumSponge
