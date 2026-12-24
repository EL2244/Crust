import ShannonKEM.Quantum.Games.Stages
import ShannonKEM.Quantum.Programs.Basic
import ShannonKEM.Quantum.Reprogramming.Similar
/-!
# What a program sees on two stages that differ only in their oracles
-/
noncomputable section
namespace ShannonKEM.KEM

/-- A number between 0 and 1. -/
def Reprogramming.IsProbability (p : ℝ) : Prop := 0 ≤ p ∧ p ≤ 1

open Reprogramming

theorem Reprogramming.IsProbability.ex {α : Type} {μ : Law α} {p : α → ℝ}
    (h : ∀ a, IsProbability (p a)) : IsProbability (μ.ex p) :=
  ⟨μ.const_le_ex fun a => (h a).1, μ.ex_le_const fun a => (h a).2⟩

theorem QuantumProgram.isProbability {I In} (E : QuantumProgram I In Unit) (O x) :
    IsProbability (E.accepts O x) := ⟨E.accepts_nonneg O x, E.accepts_le_one O x⟩

theorem IsProgramWithin.isProbability {L : QuantumLevel} {S r} {f : L.Observer S}
    (hf : IsProgramWithin r f) (X focus real st) : IsProbability (play X f focus real st) := by
  obtain ⟨E, -, eq⟩ := hf
  simp only [play, eq]
  exact .ex fun _ => .ex fun _ => E.isProbability ..

theorem Similar.near' {ε p q : ℝ} (h : Similar ε p q) (hp : IsProbability p) (hq : IsProbability q) :
    Near √(2 * ε) p q := h.near hp.1 hp.2 hq.1 hq.2

theorem Similar.of_probabilities' {p q : ℝ} (hp : IsProbability p) (hq : IsProbability q) :
    Similar 2 p q := .of_probabilities hp.1 hp.2 hq.1 hq.2

namespace Params.Stage
open Classical
variable {L : QuantumLevel} {S : ℕ} (X : L.params.Implementation) (st st' : L.params.Stage S)
  (final : L.params.Hash) (focus : Focus S)

/-- The oracles with their flags. -/
def flaggedOracles : (L.queries.flagged 3).Oracles := withFlags (st.oracles X final) (st.flags X focus)

/-- The input, with the real keys or with the strings `random`. -/
def inputWith (real : Bool) (random : Fin S → Bits (Fin L.params.keyLength)) :
    Bits (L.params.Challenge S) :=
  st.input X fun s => if real then X.derive final st.pk (st.preKey s) (st.challenge s) else random s

/-- The stages agree except in the hash function and the rule for decapsulation. -/
def SameChallenges : Prop := st' = { st with hash := st'.hash, recover := st'.recover }

variable {st st'}

theorem input_congr {key key'} (pk : st'.pk = st.pk) (ζ : st'.ζ = st.ζ)
    (challenge : st'.challenge = st.challenge) (keys : key' = key) :
    st'.input X key' = st.input X key := by
  simp only [input, pk, ζ, challenge, keys]

theorem oracles_hash_eq {final final' : L.params.Hash} {q : Bits L.params.HashInput}
    (h : final' q = final q) (same : st'.hash q = st.hash q) :
    st'.oracles X final' .hash q = st.oracles X final .hash q := by
  simp only [oracles]
  rw [h, same]

theorem flaggedOracles_eq {k q} (answer : st'.oracles X final k q = st.oracles X final k q)
    (key : ∀ s, st'.usesPreKey X s k q ↔ st.usesPreKey X s k q)
    (salt : ∀ s, st'.usesSalt s k q ↔ st.usesSalt s k q) :
    st'.flaggedOracles X final focus k q = st.flaggedOracles X final focus k q := by
  have same (i) : st'.flags X focus i k q ↔ st.flags X focus i k q := by
    cases focus <;> fin_cases i
    exacts [Iff.refl False, Iff.refl False, Iff.refl False, exists_congr key, Iff.refl False,
      Iff.refl False, key _, and_congr (exists_congr key) (not_congr (key _)), salt _]
  simp only [flaggedOracles, withFlags, answer, same]

variable (h : SameChallenges st st')
include h

theorem SameChallenges.input_eq (real random) :
    st'.inputWith X final real random = st.inputWith X final real random := by
  rw [show st' = _ from h]
  rfl

theorem SameChallenges.hash_eq {q : Bits L.params.HashInput} (same : st'.hash q = st.hash q) :
    st'.flaggedOracles X final focus .hash q = st.flaggedOracles X final focus .hash q := by
  rw [show st' = _ from h]
  refine flaggedOracles_eq X final focus (oracles_hash_eq X rfl ?_) (fun _ => ?_) fun _ => ?_
  exacts [same, by simp only [usesPreKey], by simp only [usesSalt]]

theorem SameChallenges.decaps_eq {ct : L.params.Ciphertext}
    (same : (∀ s, st.challenge s ≠ X.relabel st.pk ct) →
      st'.recover (X.relabel st.pk ct) = st.recover (X.relabel st.pk ct)) :
    st'.flaggedOracles X final focus .decaps ct = st.flaggedOracles X final focus .decaps ct := by
  rw [show st' = _ from h]
  have accepted : Stage.accepted X { st with hash := st'.hash, recover := st'.recover } ct =
      st.accepted X ct := by
    by_cases old : ∃ s, st.challenge s = X.relabel st.pk ct
    · exact (ite_eq_left old).trans (ite_eq_left old).symm
    · exact (ite_eq_right old).trans ((same (not_exists.1 old)).trans (ite_eq_right old).symm)
  exact flaggedOracles_eq X final focus (by simp only [oracles, accepted])
    (fun _ => by simp only [usesPreKey, accepted]) fun _ => by simp only [usesSalt]

end Params.Stage
end ShannonKEM.KEM
