import EquivalenceEncryption.Computers.Measurement
import EquivalenceEncryption.Definitions.Security
import Shared.Cryptography.Efficient

/-! # Quantum attackers and quantum algorithms

An attacker pauses for the challenge with its qubits in superposition, whereas an algorithm runs one circuit from start to end.
Each can be made into the other: an algorithm can play both sides of the IND-CPA experiment, and an attacker can run an algorithm
before it guesses. -/

noncomputable section
namespace EquivalenceEncryption
open Matrix Complexity Cryptography Shared.Quantum Circuits

theorem pSample_fairBool {α : Type} {e : α → Tree} : PSample e fun _ => unif Bool :=
  PSample.congr (ν := fun _ => law fun b : F2 => decide (b = 1)) (by ptime) fun _ => (law_bijective (by decide)).symm

/-- Suppose that two processes each announce a message `m` and then receive a reply `c`. If their payoffs agree for each `m` and
each fixed `c`, then they also agree when the reply is drawn after the message is known. -/
theorem ex_reply_eq_sum {X U M C : Type} [Fintype U] [DecidableEq M] (μ : Law X) (say : X → M) (pay : X → C → ℝ) (say' : U → M)
    (pay' : U → C → ℝ) (reply : M → Law C)
    (h : ∀ m c, (μ.ex fun x => if say x = m then pay x c else 0) = ∑ u, if say' u = m then pay' u c else 0) :
    (μ.ex fun x => (reply (say x)).ex (pay x)) = ∑ u, (reply (say' u)).ex (pay' u) := by
  obtain ⟨said, left, right⟩ : ∃ said : Finset M, (∀ x ∈ μ.support, say x ∈ said) ∧ ∀ u, say' u ∈ said :=
    ⟨μ.support.image say ∪ Finset.univ.image say', fun x hx => Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx), by simp⟩
  have split {m₀ : M} (mem : m₀ ∈ said) (φ : C → ℝ) :
      (reply m₀).ex φ = ∑ m ∈ said, (reply m).ex fun c => if m₀ = m then φ c else 0 := by
    rw [Finset.sum_eq_single_of_mem m₀ mem fun m _ ne => by simp [ne.symm]]
    simp
  rw [μ.ex_congr_support fun x hx => split (left x hx) _, Finset.sum_congr rfl fun u _ => split (right u) _, Law.ex_sum,
    Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ => by rw [Law.ex_comm, ← Law.ex_sum]; exact Law.ex_congr _ (h m)

namespace QuantumAttacker
variable {α : Type} {C X Y : α → Type} (P : QuantumAttacker α C) (a : α)

/-! ## The branches of a run -/

/-- What is left after the first measurement gave `u`. Its squared length is the probability of `u`. -/
def collapsed (u : Fin (P.measured a) → Bool) : Ket (Fin (P.kept a + P.measured a) → Bool) :=
  proj (fun z => z ∘ Fin.natAdd (P.kept a) = u) *ᵥ codeOp numberedGate _ (P.first a) *ᵥ zeros

/-- The probability that the first measurement gives `u` and that, on the challenge `c`, the guess then lies in `E`. -/
def branch (u : Fin (P.measured a) → Bool) (c : C a) (E : Bool → Prop) : ℝ :=
  outcomeProb (codeOp numberedGate _ (P.second a (.ofFn u, c)) *ᵥ P.collapsed a u) fun z => E (P.guess a ((.ofFn u, c), .ofFn z))

theorem prob_eq_sum (c : C a) (E : Messages × Bool → Prop) :
    P.prob a c E = ∑ u, P.branch a u c fun g => E (P.messages a (.ofFn u), g) := rfl

variable {P} {S : ∀ a, Strategy (C a)}

/-- The challenge may depend on the messages. -/
theorem Plays.ex_reply (h : P.Plays S) (a : α) (reply : Messages → Law (C a)) (E : Bool → Prop) :
    ((S a).ex fun x => (reply x.1).ex fun c => (x.2 c).pr E) =
      ∑ u, (reply (P.messages a (.ofFn u))).ex fun c => P.branch a u c E := by
  refine ex_reply_eq_sum _ _ _ _ _ reply fun m c => ?_
  have fixed := h a c fun y => y.1 = m ∧ E y.2
  rw [prob_eq_sum, Law.pr_bind] at fixed
  refine (Law.ex_congr _ fun x => ?_).trans (fixed.trans (Finset.sum_congr rfl fun u _ => ?_))
  · split_ifs with same <;> simp [same]
  · split_ifs with same <;> simp [same, branch]

/-- The messages always come from some outcome of the measurement. -/
theorem Plays.exists_outcome (h : P.Plays S) {a : α} [Nonempty (C a)] {x : Messages × (C a → Law Bool)}
    (possible : x ∈ (S a).support) : ∃ u : Fin (P.measured a) → Bool, P.messages a (.ofFn u) = x.1 := by
  obtain ⟨c⟩ := ‹Nonempty (C a)›
  obtain ⟨g, hg⟩ := (x.2 c).support_nonempty
  by_contra! never
  have zero : P.prob a c (·.1 = x.1) = 0 := by simp [prob_eq_sum, branch, never]
  rw [← h, Law.pr_eq_zero_iff] at zero
  exact zero (x.1, g) (Law.mem_support_bind.2 ⟨x, possible, Law.mem_support_map.2 ⟨g, hg, rfl⟩⟩) rfl

variable [Coded α] [∀ a, Coded (C a)] [∀ a, Coded (X a)] [∀ a, Coded (Y a)]

/-! ## From an attacker to an algorithm -/

/-- One algorithm plays the attacker against a deterministic challenger, whose own input is `x`. -/
theorem IsPolyTime.exists_qSample (h : P.IsPolyTime) {challenge : ∀ a, X a → (Fin (P.measured a) → Bool) → C a}
    (fast : PTime (ext (ext enc X) fun x => Fin (P.measured x.1) → Bool) fun y => challenge y.1.1 y.1.2 y.2) :
    ∃ guess : (Σ a, X a) → Law Bool, QSample (ext enc X) guess ∧
      ∀ x E, (guess x).pr E = ∑ u, P.branch x.1 u (challenge x.1 x.2 u) E := by
  have input : PTime (ext enc X) fun x => x.1 := PTime.self.weaken
  have kept := h.kept.ptime
  have measured := h.measured.ptime
  have qubits : PTime (ext enc X) fun x => P.kept x.1 + P.measured x.1 := by ptime
  have second : PTime (ext (ext enc X) fun x => Fin (P.measured x.1) → Bool) fun y =>
      P.second y.1.1 (.ofFn y.2, challenge y.1.1 y.1.2 y.2) := by ptime [h.second.call]
  exact QSample.exists_of_measurement (e := ext enc X) (κ := fun x => Fin (P.measured x.1))
    (ι := fun x => Fin (P.kept x.1 + P.measured x.1)) (w := fun x => Fin.natAdd (P.kept x.1))
    (V := fun x u => codeOp numberedGate _ (P.second x.1 (.ofFn u, challenge x.1 x.2 u)))
    (read := fun x u z => P.guess x.1 ((.ofFn u, challenge x.1 x.2 u), .ofFn z))
    (.fin measured.weaken) (.fin qubits) (.of_code qubits (h.first.call input)) (by ptime) (.of_code qubits.weaken second)
    (by ptime [h.guess.call])

/-- **The whole IND-CPA experiment is a quantum algorithm.** It tosses the challenger's coins first. -/
theorem Plays.qSample_wins (h : P.Plays S) (fast : P.IsPolyTime) {encrypt : ∀ a, List Bool → Law (C a)} (henc : PPT encrypt) :
    QSample enc fun a => wins (S a) (encrypt a) := by
  let reply (a : α) (b : Bool) (m : Messages) := encrypt a (if b then m.val.2 else m.val.1)
  have measured := fast.measured.ptime
  obtain ⟨r, challenge, hr, computed, coins⟩ := PSample.common (e := enc) (Z := fun a _ => C a)
    (f := fun a (x : Bool × (Fin (P.measured a) → Bool)) => reply a x.1 (P.messages a (.ofFn x.2)))
    (henc.call PTime.self.weaken (by ptime [fast.messages.call])) (by ptime)
  obtain ⟨guess, quantum, branches⟩ := fast.exists_qSample (X := fun a => Bool × Str (r a))
    (challenge := fun a x u => challenge a (x.1, u) x.2) (by ptime)
  have toss : Samplable fun a => (unif Bool).prod (unif (Str (r a))) := samplable_iff.2 (pSample_fairBool.prod (by ptime))
  refine ((qSamplable_iff.1 toss.qSamplable).bind (f := fun a x => (guess ⟨a, x⟩).map fun g => decide (g = x.1))
    (quantum.map (g := fun x g => decide (g = x.2.1)) (by ptime))).congr fun a => Law.ext_pr fun won => ?_
  have sameGuess (b : Bool) (E : Bool → Prop) := calc
    ((S a).ex fun x => (reply a b x.1).ex fun c => (x.2 c).pr E)
      = ∑ u, (reply a b (P.messages a (.ofFn u))).ex fun c => P.branch a u c E := h.ex_reply a (reply a b) E
    _ = ∑ u, (unif (Str (r a))).ex fun ρ => P.branch a u (challenge a (b, u) ρ) E :=
      Finset.sum_congr rfl fun u _ => by rw [coins a (b, u), ex_law]
    _ = (unif (Str (r a))).ex fun ρ => (guess ⟨a, b, ρ⟩).pr E :=
      (Law.ex_sum ..).symm.trans (Law.ex_congr _ fun ρ => (branches ⟨a, b, ρ⟩ E).symm)
  exact (Law.ex_comm (S a) (unif Bool) _).trans (Law.ex_congr _ fun b => sameGuess b fun g => decide (g = b) = won)

/-! ## From an algorithm to an attacker -/

/-- An attacker can choose fixed messages, run a quantum algorithm on a short part of the challenge, and compute its guess from the
result. The part has to be short because the attacker's qubits are counted before it sees the challenge. -/
theorem exists_of_qSample {f : ∀ a, X a → Law (Y a)} (h : QSample (ext enc X) fun x => f x.1 x.2) (short : Bounded enc X)
    (m : Messages) {part : ∀ a, C a → X a} {guess : ∀ a, Y a × C a → Bool} (hpart : Efficient part) (hguess : Efficient guess) :
    ∃ P : QuantumAttacker α C, P.IsPolyTime ∧
      P.Plays fun a => .pure (m, fun c => (f a (part a c)).map fun y => guess a (y, c)) := by
  obtain ⟨q, hq, U, read, hU, fast, eq⟩ := h.common short
  obtain ⟨code, hcode, operator⟩ := hU.exists_code
  refine ⟨⟨q, fun _ => 0, fun _ => [], fun _ _ => m, fun a x => code ⟨a, part a x.2⟩,
    fun a x => guess a (read ⟨a, part a x.1.2⟩ fun i => x.2.getD i.val false, x.1.2)⟩,
    ⟨hq.polyTime, (PTime.const 0).polyTime, (PTime.const []).polyTime, (PTime.const m).polyTime, ?_, ?_⟩, fun a c E => ?_⟩
  · exact efficient_iff.2 (by dsimp only; ptime [hpart.call])
  · exact efficient_iff.2 (by dsimp only; ptime [hpart.call, hguess.call])
  have unmeasured (u : Fin 0 → Bool) (ψ : Ket (Fin (q a + 0) → Bool)) : proj (fun z => z ∘ Fin.natAdd (q a) = u) *ᵥ ψ = ψ :=
    funext fun z => (proj_mulVec ..).trans (ite_eq_left (Subsingleton.elim _ _))
  refine (eq ⟨a, part a c⟩ fun y => E (m, guess a (y, c))).trans ?_
  dsimp only [prob]
  rw [Fintype.sum_unique, unmeasured, codeOp, one_mulVec, ← operator]
  exact outcomeProb_congr _ fun z _ => by simp

end QuantumAttacker
end EquivalenceEncryption
