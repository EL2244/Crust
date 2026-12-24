import Shared.Cryptography.Pseudorandom.LazyCircuits
import Shared.Quantum.Interactive.Controlled

/-!
# Lazy sampling beside a quantum state

An experiment has an oracle with independent answers, classical data and a quantum state. To play it without the oracle, a
circuit keeps a classical log of the queries so far, and takes one fresh sample for each query, which it uses if the query is
new. We build experiments from the last step backward: each rule puts one more step in front of an experiment.
-/

noncomputable section
namespace PermutablePRP.LazySampling
open Complexity Cryptography Matrix Shared.Quantum Shared.Quantum.Interactive

variable {gates : Set QGate} {Q R X Y : Type} [DecidableEq Q] [Bits Q] [Bits R] [Bits X] [Bits Y] {n w t t' k k' c : ℕ}

/-- The answer to `q`: the oldest one in the log, or else the fresh sample `r`. The newest entry of the log comes first. -/
def replay : ∀ {j : ℕ}, (Fin j → Q × R) → Q → R → R
  | 0, _, _, r => r
  | _ + 1, log, q, r => replay (Fin.tail log) q (if q = (log 0).1 then (log 0).2 else r)

theorem hasCirc_replay [Faithful Q] :
    ∀ j, HasCirc (fun p : (Fin j → Q × R) × Q × R => replay p.1 p.2.1 p.2.2) (j * (2 * len Q + 3 * len R))
  | 0 => IsProj.id.snd.snd.hasCirc
  | j + 1 => by
    have newest : IsProj fun p : (Fin (j + 1) → Q × R) × Q × R => p.1 0 := by fun_prop
    have select := ((IsProj.id.snd.fst.hasCirc (s := 0)).eqTest (newest.fst.hasCirc (s := 0))).ite
      (newest.snd.hasCirc (s := 0)) (IsProj.id.snd.snd.hasCirc (s := 0))
    refine ((select.share ((hasCirc_replay j).comp_proj (f := fun p => (Fin.tail p.1.1, p.1.2.1, p.2))
      (IsProj.id.fst.fst.tail.prodMk (IsProj.id.fst.snd.fst.prodMk IsProj.id.snd)))).congr fun p => ?_).mono
      (by rw [Nat.succ_mul j]; omega)
    by_cases same : p.2.1 = (p.1 0).1 <;> simp [replay, same]

variable [Finite Q]

/-- `F O x ψ` is the probability that an experiment accepts, given its oracle, its data and its quantum state. From any log that
leaves room, a circuit plays the experiment with `t` samples and `k` steps, each of size `O(w)`. -/
def Plays (gates : Set QGate) (w : ℕ) (F : (Q → R) → X → Ket (Fin n → Bool) → ℝ) (t k : ℕ) : Prop :=
  ∀ j, (j + t) * (2 * len Q + 3 * len R) ≤ w →
    ∃ F' : X × (Fin j → Q × R) × (Fin t → R) → Ket (Fin n → Bool) → ℝ, IsControlledTest gates F' (22 * w * k) ∧
      ∀ (μ : Law R) x log ψ,
        ((μ.iid Q).ex fun O => F (fun q => replay log q (O q)) x ψ) = (μ.iid (Fin t)).ex fun r => F' (x, log, r) ψ

omit [DecidableEq Q] [Finite Q] in
theorem len_log_le (j t : ℕ) : len ((Fin j → Q × R) × (Fin t → R)) ≤ (j + t) * (2 * len Q + 3 * len R) := by
  simp only [len_prod, len_fun, Fintype.card_fin, Nat.add_mul j]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))

namespace Plays
variable {F : (Q → R) → X → Ket (Fin n → Bool) → ℝ}

theorem mono (h : Plays gates w F t k) (le : k ≤ k') : Plays gates w F t k' := fun j room =>
  (h j room).imp fun _ h => ⟨h.1.mono (Nat.mul_le_mul_left _ le), h.2⟩

/-- Measure one qubit. -/
theorem qubit (out : Fin n) : Plays gates w (fun (_ : Q → R) (_ : X) ψ => outcomeProb ψ fun z => z out = true) 0 0 :=
  fun _ _ => ⟨_, (IsTest.qubit out).controlled, by simp⟩

/-- Apply a gate first. -/
theorem gate (h : Plays gates w F t k) (pos : 0 < w) (g : PlacedGate gates (Fin n)) :
    Plays gates w (fun O x ψ => F O x (g.op *ᵥ ψ)) t (k + 1) := fun j room =>
  let ⟨_, test, same⟩ := h j room
  ⟨_, (test.gate g).mono (by rw [Nat.mul_succ _ k]; omega), fun μ x log _ => same μ x log _⟩

variable (contains : toffoliHadamard ⊆ gates)
include contains

/-- First write some of the data to qubits. -/
theorem write (h : Plays gates w F t k) (few : n ≤ w) (place : Idx Y ↪ Fin n) {f : X → Y} (hf : IsProj f) :
    Plays gates w (fun O x ψ => F O x (writeBits place (f x) *ᵥ ψ)) t (k + 1) := fun j room =>
  let ⟨_, test, same⟩ := h j room
  ⟨_, (test.write contains place ((hf.comp IsProj.id.fst).hasCirc (s := 0))).mono (by rw [Nat.mul_succ _ k]; omega),
    fun μ x log _ => same μ x log _⟩

/-- First compute the data from other data. -/
theorem compute (h : Plays gates w F t k) (short : len X ≤ w) {f : Y → X} (hf : HasCirc f w) :
    Plays gates w (fun O y => F O (f y)) t (k + 1) := fun j room =>
  let ⟨_, test, same⟩ := h j room
  ⟨_, (test.comp contains ((hf.comp_proj IsProj.id.fst).prodMk (IsProj.id.snd.hasCirc (s := 0)))).mono
    (by have := (len_log_le j t).trans room; rw [Nat.mul_succ _ k, len_prod]; omega), fun μ y => same μ (f y)⟩

/-- First obtain the data by a measurement. -/
theorem measure {q : ℕ} {F : (Q → R) → Str q → Ket (Fin n → Bool) → ℝ} (h : Plays gates w F t k) (short : q ≤ w)
    (place : Fin q → Fin n) : Plays gates w (fun O (_ : X) ψ => measureBits place ψ (F O)) t (k + 1) := fun j room => by
  obtain ⟨F', test, same⟩ := h j room
  refine ⟨_, (test.measure contains place (Y := X × _) ((IsProj.id.snd.prodMk IsProj.id.fst.snd).hasCirc (s := 0))).mono ?_,
    fun μ x log ψ => by simp only [measureBits_eq, Law.ex_sum, same]⟩
  have := (len_log_le j t).trans room
  rw [Nat.mul_succ _ k, len_prod, len_fun, len_F2, Fintype.card_fin]
  omega

variable [Faithful Q]

/-- First ask the oracle. The answer at this one point may be drawn before all the others, and that is the first sample. -/
theorem ask {F : (Q → R) → X × R → Ket (Fin n → Bool) → ℝ} (h : Plays gates w F t k) (short : len X + len R ≤ w) {q : X → Q}
    (hq : HasCirc q w) : Plays gates w (fun O x => F O (x, O (q x))) (t + 1) (k + 1) := fun j room => by
  rw [Nat.add_comm t, ← Nat.add_assoc] at room
  obtain ⟨F', test, same⟩ := h (j + 1) room
  let Data := X × (Fin j → Q × R) × (Fin (t + 1) → R)
  have answer := (hasCirc_replay j).comp_proj (f := fun p : Data × Q => (p.1.2.1, p.2, p.1.2.2 0))
    (by unfold Data; fun_prop)
  have record : IsProj fun p : (Data × Q) × R =>
      ((p.1.1.1, p.2), (Fin.cons (p.1.2, p.1.1.2.2 0) p.1.1.2.1 : Fin (j + 1) → Q × R), Fin.tail p.1.1.2.2) := by
    unfold Data
    exact .prodMk (by fun_prop) (.prodMk (.cons (by fun_prop) (by fun_prop)) (.tail (by fun_prop)))
  refine ⟨_, (test.comp contains ((hq.comp_proj (IsProj.id (α := Data)).fst).share
    (answer.share (record.hasCirc (s := 0))))).mono ?_, fun μ x log ψ => ?_⟩
  · have := (len_log_le (j + 1) t).trans room
    have := (Nat.mul_le_mul_right (2 * len Q + 3 * len R) (by omega : j ≤ j + 1 + t)).trans room
    rw [Nat.mul_succ _ k, len_prod, len_prod]
    omega
  · conv_rhs => rw [Law.iid, Law.pi_finCons]
    rw [Law.iid, Law.ex_pi_update _ (q x), Law.ex_comm]
    refine μ.ex_congr fun r => ?_
    simp only [Function.update_self]
    simp only [Function.update_apply]
    exact same μ (x, replay log (q x) r) (Fin.cons (q x, r) log) ψ

/-- First run a Boolean circuit that asks the oracle `t'` times. -/
theorem stepwise {F : (Q → R) → Y → Ket (Fin n → Bool) → ℝ} (h : Plays gates w F t k) (short : len Y ≤ w)
    {T : X → QueryAlg Q R Y} (hT : Stepwise w t' X T) (room : len X + t' * len R ≤ w) :
    Plays gates w (fun O x => F O ((T x).run O)) (t + t') (k + 1 + t') := by
  induction hT with
  | ret hf => exact h.compute contains short hf
  | ask hq _ ih =>
    rw [Nat.succ_mul] at room
    exact (ih (by rw [len_prod]; omega)).ask contains (by omega) hq

end Plays
end PermutablePRP.LazySampling
