import QuantumLubyRackoff.Pseudorandom.Hybrids
import QuantumLubyRackoff.Corollaries
import Shared.Cryptography.EfficientIndependence
import Shared.Cryptography.Spaces

/-! # Other ways to key the rounds

With a key for each round, we replace the rounds one at a time. The reduction then has to play the rounds that are already
uniform. It cannot draw their values as they are needed, because the queries are in superposition. So it uses 2q-wise
independent functions, which make no difference at all to the attacker, as in the proof of Corollary 13.2.

With XOR-universal outer rounds there is only one function to replace, and then Theorem 1.2 applies as it stands. -/

noncomputable section
namespace QuantumLubyRackoff
open Equiv Function Shared.Quantum Reduction
open Complexity (IsProj PolyTime)
open Cryptography (Efficient HasOracleCirc)
variable {gates : Set QGate} {F : ∀ n, Law (Word n → Word n)} {r : ℕ}

/-- A keyed function that takes polynomial time has small circuits. -/
theorem SmallCircuits.of_efficient {m : ℕ → ℕ} (short : PolyTime m) {f : ∀ n, Word (m n) → Word n → Word n}
    (fast : Efficient fun n => uncurry (f n)) : SmallCircuits fun n => law (f n) := by
  have := Complexity.polyTime_iff_ptime.1 short
  obtain ⟨s, ⟨c, le⟩, circuit⟩ := fast.polySize
  refine ⟨c, fun n _ mem => ?_⟩
  obtain ⟨k, rfl⟩ := mem_support_law.1 mem
  exact ((circuit n).comp_proj ((IsProj.const k).prodMk .id)).mono (le n)

namespace Reduction

theorem exists_kWiseUniform (c : ℕ) : ∃ H, SmallCircuits H ∧ ∀ n, (H n).KWiseUniform (2 * n ^ c) := by
  obtain ⟨m, h, short, fast, uniform⟩ := Cryptography.exists_ptime_kWiseUniform (e := Complexity.enc) (Q := Word)
    (k := fun n => 2 * n ^ c) (n := fun n => n) (by ptime) (by ptime) (by ptime)
  exact ⟨_, .of_efficient (f := h) (Complexity.polyTime_iff_ptime.2 short) (Cryptography.efficient_iff.2 fast), uniform⟩

/-- The rounds in `S` use `F`, and the others use `H`. -/
def hybrid {n : ℕ} (S : Finset (Fin r)) (F H : Law (Word n → Word n)) (i : Fin r) : Law (Word n → Word n) :=
  if i ∈ S then F else H

variable (hG : IsGateSet gates)
include hG

/-- One more round is replaced. -/
theorem lookAlike_hybrid (small : SmallCircuits F) (secure : QuantumSecure gates fun n => prfAdvantage (F n))
    {S : Finset (Fin r)} {i : Fin r} (new : i ∉ S) :
    LookAlike gates (fun n => (network (hybrid (insert i S) (F n) random)).map bothWays)
      fun n => (network (hybrid S (F n) random)).map bothWays := fun c => by
  obtain ⟨a, circuitF⟩ := small
  obtain ⟨H, ⟨b, circuitH⟩, limited⟩ := exists_kWiseUniform c
  obtain ⟨d, le⟩ : Shared.PolyBounded fun n => n ^ a + a + (n ^ b + b) := by fun_prop
  -- The reduction puts its oracle in round `i`, and has all the other round functions wired in.
  have reduction := lookAlike_network hG secure (fun n => Law.pi (hybrid S (F n) (H n))) (fun _ k O => update k i O) d
    (fun n k mem j => by
      have le := le n
      rcases eq_or_ne j i with rfl | other
      · simpa only [update_self] using HasOracleCirc.query.mono (by simp)
      have mem := Law.mem_support_pi.1 mem j
      simp only [update_of_ne other, hybrid] at mem le ⊢
      split_ifs at mem
      exacts [(circuitF n _ mem).hasOracleCirc.mono (by omega), (circuitH n _ mem).hasOracleCirc.mono (by omega)])
    (by simp; fun_prop)
  filter_upwards [reduction c] with n bound D size
  -- It makes no difference to the attacker that `H` stands in for the uniform rounds.
  obtain ⟨A, queries, agree⟩ := exists_attacker hG toBools_bool_prod_surjective D
  have few : A.queries ≤ n ^ c := queries ▸ (queries_le_size D).trans size
  have enough : (H n).KWiseUniform (2 * A.queries) := (limited n).mono (by omega)
  have same (R : Law (Word n → Word n)) (S' : Finset (Fin r)) (here : hybrid S' (F n) random i = R)
      (elsewhere : ∀ j ≠ i, j ∈ S' ↔ j ∈ S) : accepts A ((network (hybrid S' (F n) random)).map bothWays) =
        accepts A ((Law.pi (hybrid S (F n) (H n))).bind fun k => R.map fun O => bothWays (feistel (update k i O))) := by
    refine (accepts_network_eq A id (f := update (hybrid S (F n) (H n)) i R) fun j => ?_).symm.trans
      (by rw [network, Law.pi_update]; rfl)
    rcases eq_or_ne j i with rfl | other
    · exact .inl (by rw [update_self, here])
    · by_cases mem : j ∈ S <;> simp [hybrid, other, elsewhere j other, mem, enough]
  refine le_of_eq_of_le ?_ (bound D size)
  rw [agree]
  exact congrArg₂ (|· - ·|) (same (F n) _ (by simp [hybrid]) (by simp +contextual)) (same random S (ite_eq_right new) (by simp))

/-- Any number of rounds with independent keys look like as many uniform rounds. -/
theorem lookAlike_rounds (small : SmallCircuits F) (secure : QuantumSecure gates fun n => prfAdvantage (F n)) (r : ℕ) :
    LookAlike gates (fun n => (network fun _ : Fin r => F n).map bothWays)
      fun n => (network fun _ : Fin r => random (G := Word n)).map bothWays := by
  suffices all : ∀ S : Finset (Fin r), LookAlike gates (fun n => (network (hybrid S (F n) random)).map bothWays)
      fun n => (network (hybrid (∅ : Finset (Fin r)) (F n) random)).map bothWays by
    unfold hybrid at all
    simpa only [Finset.mem_univ, Finset.notMem_empty, ite_true, ite_false] using all .univ
  intro S
  induction S using Finset.induction with
  | empty => exact .refl _
  | insert i S new ih => exact (lookAlike_hybrid hG small secure new).trans ih

end Reduction

theorem independent_round_keys : IndependentRoundKeys := fun _ hG _ small secure =>
  ⟨(lookAlike_rounds hG small secure 5).trans <| .of_bound hG (fun _ => toBools_bool_prod_surjective) fun n A =>
      (five_or_more_rounds n 5 le_rfl A).trans (fiveRoundBound_le _ _),
    ((lookAlike_rounds hG small secure 4).forward hG).trans <| .of_bound hG (fun _ => toBools_surjective) fun n A =>
      (four_rounds n A).trans (fourRoundBound_le _ _)⟩

/-- The reduction has the two outer functions wired in, and calls its oracle for the three inner ones. -/
theorem universal_outer_rounds : UniversalOuterRounds := by
  rintro gates hG H ⟨c, circuit⟩ universal F secure
  refine LookAlike.trans (lookAlike_network hG secure (fun n => (H n).prod (H n))
    (fun _ k f => ![k.1, f.curry 0, f.curry 1, f.curry 2, k.2]) c (fun n k mem => ?_) (by simp; fun_prop))
    (.of_bound hG (fun _ => toBools_bool_prod_surjective) fun n A => ?_)
  · have outer {h} (mem : h ∈ (H n).support) : HasOracleCirc (fun _ : Fin 3 × Word n → Word n => h) (n ^ c + c + n) :=
      (circuit n h mem).hasOracleCirc.mono (by omega)
    have inner (i : Fin 3) : HasOracleCirc (fun f : Fin 3 × Word n → Word n => f.curry i) (n ^ c + c + n) :=
      (HasOracleCirc.query.comp_proj ((IsProj.const i).prodMk .id)).mono (by simp)
    obtain ⟨first, last⟩ := Law.mem_support_prod.1 mem
    exact fun | 0 => outer first | 1 => inner 0 | 2 => inner 1 | 3 => inner 2 | 4 => outer last
  · have bound := (five_rounds n _ _ (universal n) (universal n) A).trans (fiveRoundBound_le _ _)
    -- This is the claim, except that it has other names for the three inner rounds.
    let names : Fin 3 ≃ InnerRound := ⟨![side false, middle, side true], fun | side false => 0 | middle => 1 | side true => 2,
      by decide, by rintro ((_ | _) | _) <;> rfl⟩
    simp only [Five.network_eq, ← law_equiv ((names.prodCongr (.refl (Word n))).arrowCongr (.refl (Word n)))] at bound
    exact bound

end QuantumLubyRackoff
