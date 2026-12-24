import EKEM.ChosenCiphertexts.Games.Late
import EKEM.ChosenCiphertexts.Repetition
import EKEM.Hashing.Revealing

/-! # Queries that contain a used pair (Step 4)

Exchange the random key of each challenge with the real one on its page. The games for the two values of the hidden bit
then give the same challenges, and both agree with the simulation on every query that contains no used pair. So their
difference is bounded by the chance that a run of the simulation is interrupted. -/

noncomputable section
namespace EKEM

attribute [local irreducible] first

variable {U Q : ℕ}

/-- The sum, over the keys, of the probability that one of `m` runs is interrupted at a challenge of that key. -/
def Attacker.interruptions (A : Attacker Q) (m : ℕ) (S : Simulation U) : ℝ :=
  ∑ i, atLeastOnce m (A.weight S.world S.marks (S.marksFor i))

namespace Keys
variable (k : Keys U) (A : Attacker Q) (f : Hash) (T : Pair → Page) (ω : Index U → Draw × Page)

open Classical in
/-- Exchanges the random key of a challenge with the key that its page gives for the digest `d`. -/
def exchangeAt (d : Chunk 2176) (e : Draw × Page) : Draw × Page :=
  ((e.1.1, e.2.2.2 d), e.2.1, e.2.2.1, Function.update e.2.2.2 d e.1.2)

/-- Exchanges the random key of a challenge with its real key. -/
def exchange (i : Fin U) (e : Draw × Page) : Draw × Page :=
  exchangeAt (.of (padded (digest k.base (k.sk i).pk ((k.encrypt i e.1.1 e.2).getD [])))) e

theorem encrypt_exchangeAt (i : Fin U) (d e) :
    k.encrypt i (exchangeAt d e).1.1 (exchangeAt d e).2 = k.encrypt i e.1.1 e.2 := by
  simp only [encrypt, PublicKey.encryptOn, exchangeAt, Page.coins, Page.tag]

theorem exchange_exchange (i : Fin U) (e : Draw × Page) : k.exchange i (k.exchange i e) = e := by
  have twice (d) : exchangeAt d (exchangeAt d e) = e := by
    simp only [exchangeAt, Function.update_self, Function.update_idem, Function.update_eq_self]
  rw [exchange, exchange, encrypt_exchangeAt, twice]

theorem challenge_exchange (i : Fin U) (e : Draw × Page) :
    k.challenge true i (k.exchange i e).1 (k.exchange i e).2 = k.challenge false i e.1 e.2 := by
  have key (d) : (exchangeAt d e).2.key d = e.1.2 := by simp only [exchangeAt, Page.key, Function.update_self]
  rw [challenge, challenge, exchange, encrypt_exchangeAt]
  cases k.encrypt i e.1.1 e.2 <;> simp [PublicKey.keyOn, key]

def simulation (message : Index U → Message) (challenge : Index U → Option (List Bool)) : Simulation U :=
  ⟨revealingTags f (withPages k.base T), f, fun i => (k.sk i).pk, message, challenge⟩

theorem late_agree_simulation (b : Bool) :
    let S := k.simulation f T (fun c => (ω c).1.1) fun c => k.challenge b c.1 (ω c).1 (ω c).2
    (k.lateGame b (revealing f T) ω).AgreeOff S.world S.marks := by
  intro S s kind x unmarked
  have hash : S.hash = withPages k.base (revealing f T) := revealingTags_withPages ..
  simp only [Simulation.marks, Simulation.marksFor, hash, keyId_withPages] at unmarked
  rw [S.world_eq]
  refine gameWorld_response ?_ (fun _ _ _ => rfl) ?_
  · rintro rfl
    rw [hash]
    refine withPages_congr _ ((k.programmed_cases ..).resolve_left fun ⟨c, used, pair, _⟩ => ?_).2
    exact unmarked ⟨c.1, c.2, used, by rw [Simulation.pairOf, ← toList_pairAt, ← pair, PublicKey.toList_pair]; rfl⟩
  rintro rfl i hi
  have fresh {K} (hK : encodeMessage K = extract f (keyId k.base (k.sk i).pk) (x.drop 32)) (j) (used : s.Used (i, j)) :
      (ω (i, j)).1.1 ≠ K := by
    rintro rfl
    refine unmarked ⟨i, j, used, ?_⟩
    simp only [Simulation.pairOf, ← hi, dite_eq_left i.2, hash, keyId_withPages]
    simp only [S, simulation, hK]
  simp only [Simulation.decaps, hash, keyId_withPages, sharedKey_withPages, show S.pk i = (k.sk i).pk from rfl,
    (k.honest i).encrypt_eq]
  cases extracted : solution fun K => encodeMessage K = extract S.f (keyId k.base (k.sk i).pk) (x.drop 32) with
  | none => exact solution_eq_none.2 fun _ ⟨K, _, eq, _⟩ => solution_eq_none.1 extracted K ((k.honest i).extract_eq eq)
  | some K =>
    have hK := solution_spec (a := K) extracted
    have unique {K'} (eq : k.encrypt i K' (revealing f T (k.pair i K')) = some (x.drop 32)) : K' = K :=
      encodeMessage_injective (((k.honest i).extract_eq eq).trans hK.symm)
    rw [Option.bind_some]
    split_ifs with eq
    · exact solution_eq_some ⟨K, fresh hK, eq, trivial, rfl⟩ fun _ ⟨K', _, eq', _, key⟩ => unique eq' ▸ key.symm
    · exact solution_eq_none.2 fun _ ⟨K', _, eq', _⟩ => eq (unique eq' ▸ eq')

variable {q m : ℕ} {l : ℝ}

theorem late_sub_late_le (asks : A.tree.Asks 0 q) (hm : 1 ≤ m) (hl : 0 < l) :
    |(unif _).ex (fun ω => A.prob (k.lateGame true (revealing f T) ω)) -
      (unif _).ex fun ω => A.prob (k.lateGame false (revealing f T) ω)| ≤
        (unif (Index U → Draw × Page)).ex fun ω => min 1 (q * l + (1 + 1 / (m * l)) *
          A.interruptions m (k.simulation f T (fun c => (ω c).1.1) fun c =>
            k.challenge false c.1 (ω c).1 (ω c).2)) := by
  have swap : Function.Involutive fun (ω : Index U → Draw × Page) c => k.exchange c.1 (ω c) :=
    fun ω => funext fun c => k.exchange_exchange ..
  rw [← ex_unif_comp (law_bijective swap.bijective) fun ω => A.prob (k.lateGame true (revealing f T) ω)]
  refine Law.abs_ex_sub_le _ fun ω => ?_
  have real := k.late_agree_simulation f T (fun c => k.exchange c.1 (ω c)) true
  simp only [challenge_exchange] at real
  have le_one (W W' : World) : |A.prob W - A.prob W'| ≤ 1 :=
    abs_le.2 ⟨by linarith [(A.prob_mem W).1, (A.prob_mem W').2], by linarith [(A.prob_mem W).2, (A.prob_mem W').1]⟩
  refine le_min (le_one ..) ((le_of_repeated hm hl q.cast_nonneg (A.weight_mem fun _ _ _ => id) (le_one ..) fun l hl =>
    A.oneWayToHiding real (k.late_agree_simulation f T ω false) asks hl).trans ?_)
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact atLeastOnce_le_sum m (A.weight_mem fun _ _ _ => id) (fun i => ⟨A.tree.weight_nonneg ..,
    A.weight_mono fun _ _ _ h => ⟨i, h⟩⟩) (A.tree.weight_le_sum _ _ fun _ _ _ => id)

end Keys

end EKEM
