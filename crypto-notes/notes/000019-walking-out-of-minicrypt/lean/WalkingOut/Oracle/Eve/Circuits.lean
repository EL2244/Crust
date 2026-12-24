import WalkingOut.Oracle.Construction.Helper
import WalkingOut.Oracle.Construction.SmallTables
import WalkingOut.Oracle.Eve.AllProtocols
import WalkingOut.Oracle.Eve.NoAgreement

/-!
# Eve as a circuit (Theorem 10.3(b))

Against `k` messages Eve makes `N = n^O(k)` composite queries. Her cut-off has to fall by `O(log N)` bits with each
turn, so it starts at `O(k log N)`, and her gates have `N^O(k) = n^O(k²)` inputs. This is where the exponent `k²` comes
from. The helper function does her computation between the queries, so the size of her circuit is polynomial in their
number, their length and the length of her advice.
-/

noncomputable section
namespace WalkingOut.Oracle
open Complexity Cryptography Filter Forest
variable {n k : ℕ}

/-- One bound `N^O(k)` for the number of Eve's gates, their length, and the length of her advice. -/
def gateBudget (n k : ℕ) : ℕ := budget n (k + 2) ^ (30 * (k + 2))

theorem gateBudget_eq (n k : ℕ) : gateBudget n k = n ^ (360 * (k + 2) ^ 2) := by
  rw [gateBudget, budget]
  ring

theorem sq_le_gateBudget (pos : 1 ≤ n) (k : ℕ) : n ^ 2 ≤ gateBudget n k :=
  (pow_le_budget pos (Nat.succ_pos _)).trans (Nat.le_self_pow (by omega) _)

/-- It covers `N` queries with Eve's largest cut-off. -/
theorem queries_le_gateBudget (large : 5 ≤ n) (k : ℕ) :
    budget n (k + 2) * (4 * n + 2 ^ (Nat.log 2 n + (k + 2) * gap n (k + 2))) ≤ gateBudget n k := by
  have many : n ^ 2 ≤ budget n (k + 2) := pow_le_budget (by omega) (by omega)
  rw [gateBudget, gap, pow_add, pow_mul']
  generalize budget n (k + 2) = N at many
  have pos : 0 < N := by nlinarith
  have power : 1 ≤ (N ^ 2) ^ (k + 2) := Nat.pos_of_ne_zero (by positivity)
  calc _ ≤ N * (4 * n + n * (N ^ 2) ^ (k + 2)) := by
        gcongr N * (4 * n + ?_ * ?_ ^ _) <;> exact Nat.pow_log_le_self 2 (by positivity)
    _ ≤ N * (5 * n * (N ^ 2) ^ (k + 2)) := by gcongr; nlinarith
    _ ≤ N * (N * (N ^ 2) ^ (k + 2)) := by gcongr; nlinarith
    _ = N ^ (2 * k + 6) := by ring
    _ ≤ _ := Nat.pow_le_pow_right pos (by omega)

/-- A circuit that is cubic in this bound has size `n^O(k²)`. -/
theorem circuit_le (large : 56 ≤ n) (nonempty : 1 ≤ k) : 7 * (gateBudget n k + 1) ^ 3 ≤ n ^ (10000 * k ^ 2) :=
  have pos : 1 ≤ gateBudget n k := gateBudget_eq n k ▸ Nat.pow_pos (by omega)
  calc _ ≤ 7 * (2 * gateBudget n k) ^ 3 := by gcongr; omega
    _ = n ^ (1080 * (k + 2) ^ 2) * 56 := by rw [gateBudget_eq]; ring
    _ ≤ n ^ (1080 * (k + 2) ^ 2 + 1) := Nat.mul_le_mul_left _ large
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by nlinarith)

namespace Forests
variable (F : Forests) (H : BitList → F2)

/-- What is wired into Eve's circuit: the protocol, a restriction and the small tables. -/
abbrev Wiring (n k : ℕ) : Type := Script n k × (F.reached n k).Advice (budget n (k + 2) ^ 2)

instance : Finite (F.Wiring n k) := @Finite.instProd _ _ inferInstance inferInstance

/-- Her guess, as a function of the forests and the transcript. -/
def guess (wiring : F.Wiring n k) (x : F.Config) : (Fin k → Str n) → Bool :=
  Turns.guessBit ((F.turns H wiring.1).attack n wiring.2).eve (answer (F.join n _ x))

/-- Eve's guess takes few elementary gates. -/
theorem byQueries_guess (large : 5 ≤ n) (short : k ≤ n) (wiring : F.Wiring n k) (view : Fin k → Str n) :
    ByQueries F.elementary (·.length = gateBudget n k) (gateBudget n k) fun x => F.guess H wiring x view := by
  have cost := queries_le_gateBudget large k
  set θ := Nat.log 2 n + (k + 2) * gap n (k + 2)
  have composite : ByQueries (fun x => answer (F.join n _ x)) (CutOff θ) (budget n (k + 2)) fun x =>
      (((F.turns H wiring.1).attack n wiring.2).eve (.ofFn view ++ [0, 0])).run (answer (F.join n _ x)) :=
    ⟨_, Turns.atMost_eve _ (by omega) (F.ofSize_turns H short _) _,
      Turns.within_eve (T := F.turns H wiring.1) _ _, fun _ => rfl⟩
  refine (F.queries_to_gates (composite.map fun key => decide (key = 1)) ?_).mono (le_trans ?_ cost)
  · exact (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))).trans cost
  · exact Nat.mul_le_mul_left _ (by have := θ.lt_two_pow_self; omega)

/-- Her wiring can be written down in few bits. -/
theorem card_wiring_le : ∀ᶠ n in atTop, ∀ k ≤ n, Nat.card (F.Wiring n k) ≤ 2 ^ gateBudget n k := by
  have bits : ∀ᶠ N : ℕ in atTop, 2 * N ^ (60 * N ^ 2) * 2 ^ (7 * (N + 1) ^ 2 * (N ^ 2 + (N ^ 7) ^ 8)) ≤ 2 ^ N ^ 60 := by
    growth
  filter_upwards [eventually_forall_ge_atTop.2 bits, eventually_ge_atTop 3] with n bits large k short
  have many : n ≤ budget n (k + 2) := (pow_one n).ge.trans (pow_le_budget (by omega) (by omega))
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Script n k)]
  refine (Nat.mul_le_mul (card_script_le large short) (F.count_restrictions ..)).trans <|
    le_trans (by gcongr <;> omega) ((bits _ many).trans ?_)
  exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right (by omega) (by omega))

/-- With a suitable helper function, each of Eve's guesses has a circuit of size `n^O(k²)`. -/
theorem exists_circuits : ∃ H, ∀ᶠ n in atTop, ∀ k, 1 ≤ k ∧ k ≤ n → ∀ (wiring : F.Wiring n k) x,
    HasCircWith (F.oracle x H).gates (F.guess (trunc n H) wiring x) (n ^ (10000 * k ^ 2)) := by
  obtain ⟨H, free⟩ := F.computation_is_free fun H n k (wiring : F.Wiring n k) view x =>
    if F.guess H wiring x view then 1 else 0
  refine ⟨H, ?_⟩
  filter_upwards [F.card_wiring_le, eventually_ge_atTop 56] with n few large k ⟨nonempty, short⟩ wiring x
  have room := sq_le_gateBudget (by omega : 1 ≤ n) k
  have transcript : len (Fin k → Str n) = k * n := by simp
  have circuit := free n k (gateBudget n k) wiring (by nlinarith) (by nlinarith) (by nlinarith) (few k short)
    (fun view => (F.byQueries_guess _ (by omega) short wiring view).map fun bit => if bit then (1 : F2) else 0) x
  exact circuit.mono (circuit_le large nonempty)

/-- If Eve breaks every script, then one of her guesses finds the chosen key of a given protocol. -/
theorem AllBroken.exists_guess {F : Forests} {H : BitList → F2} {x : F.Config} (broken : F.AllBroken (trunc n H) n x)
    {P : BitProtocol n} (size : HasSize (F.oracle x H).gates P n) (first : Bool) : ∃ wiring : F.Wiring n P.messages,
    1 - P.error - 1 / n ≤
      (execution P).pr fun o => F.guess (trunc n H) wiring x o.view = if first then o.bob else o.alice := by
  obtain ⟨script, plays⟩ := F.exists_script H size first
  obtain ⟨U, few, close⟩ := broken _ size.messages.2 script
  exact ⟨(script, ⟨(U, _), few, F.join n _ x, rfl⟩), sub_le_comm.1 ((plays _).trans close.le)⟩

/-- **Theorem 10.3(b).** With a suitable helper function, almost every oracle lets Eve break all protocols of every
large size. -/
theorem ae_broken : ∃ H c, ∀ᵐ x ∂F.measure, ∀ᶠ n in atTop, BrokenAt (F.oracle x H).gates c n := by
  obtain ⟨H, circuits⟩ := F.exists_circuits
  refine ⟨H, 10000, ?_⟩
  filter_upwards [ae_eventually_of_le_inv_sq (F.all_protocols.mono fun n rare => rare (trunc n H))] with x broken
  filter_upwards [broken, circuits] with n broken circuits P size
  have finds (first : Bool) : ∃ E, HasCircWith (F.oracle x H).gates E (n ^ (10000 * P.messages ^ 2)) ∧
      1 - P.error - 1 / n ≤ (execution P).pr fun o => E o.view = if first then o.bob else o.alice :=
    let ⟨wiring, succeeds⟩ := broken.exists_guess size first
    ⟨_, circuits _ size.messages wiring x, succeeds⟩
  exact List.forall_mem_cons.2 ⟨finds false, List.forall_mem_singleton.2 (finds true)⟩

end Forests
end WalkingOut.Oracle
