import ThreeXors.PostQuantum.PuncturedKeys
import ThreeXors.PostQuantum.TwoDefinitionsOfGates
import ThreeXors.PostQuantum.FixingAnswers.Definitions
import ThreeXors.PostQuantum.ChosenCiphertexts.RealView
import Bridges.ThreeXors.Encryption

/-! # A good simulation resists quantum attackers

The simulations of `PuncturedKeys` are written with lists of outcomes, and against circuits with extra gates. Here they
are read as distributions. Both views are sampled by small circuits, so quantum circuits cannot tell them apart
either. -/

noncomputable section
namespace ThreeXors.PostQuantum
open Complexity Cryptography Shared.Quantum Bridges
open AgainstGates (Challenger Simulation)

variable {G : GateSet} {Q : Set QGate} {advice : Advice} {p k c S T : ℕ}

/-- The probability of the output 1 against a fixed challenger. -/
def playChallenger (A : CCAAttacker Q p c) (b : F2) (x : Challenger p c) : ℝ :=
  A.playWith b x.1 x.2.1 fun y => answer (x.2.2 y)

/-- Decryption with the punctured key of a simulation. -/
def puncturedDecryption (σ : Simulation p c) (key : Str σ.keyLen) (y : Str c) : Option F2 :=
  answer (σ.dec (Sum.elim key y))

/-- Playing against the challenger of a simulation is playing against its view. -/
theorem playChallenger_simulation (A : CCAAttacker Q p c) (b : F2) (σ : Simulation p c) (v : View p σ.keyLen c) :
    playChallenger A b (σ.challenger v) = playView A (puncturedDecryption σ) b v := by
  have branch {P : Prop} {d d' : Decidable P} {x y : Str (1 + 1)} {x' y' : Option F2} (hx : answer x = x')
      (hy : answer y = y') : answer (@ite _ P d x y) = @ite _ P d' x' y' := by
    split_ifs <;> assumption
  exact congrArg (A.playWith b v.1.1 v.2) (funext fun y => branch rfl (branch rfl rfl))

/-- Decryption with a punctured key needs two more gates when its result is written as an optional bit. -/
theorem hasCirc_puncturedDecryption {σ : Simulation p c} {w : ℕ} (h : HasCircuit σ.dec w) :
    HasCirc (fun x : Str σ.keyLen × Str c => puncturedDecryption σ x.1 x.2) (2 + w) := by
  have translate : HasCirc answer (len (Option F2) * 1) := .of_bits fun j =>
    let ⟨op, a, b, e⟩ := bit_answer j
    (IsProj.op op (IsProj.apply (δ := fun _ => F2) a) (IsProj.apply (δ := fun _ => F2) b)).congr e
  have join : IsProj fun x : Str σ.keyLen × Str c => Sum.elim x.1 x.2 := .sumElim IsProj.id.fst IsProj.id.snd
  exact (translate.mono (t := 2) (by simp)).comp (((hasCircuit_iff (κ := Fin (1 + 1)) σ.dec).1 h).comp_proj join)

/-- A view, from the string of all its bits. -/
def View.ofFlat (x : (Fin p ⊕ Fin k) ⊕ Fin 2 × Fin c → F2) : View p k c :=
  ((fun i => x (.inl (.inl i)), fun i => x (.inl (.inr i))), fun m i => x (.inr (m, i)))

theorem View.isProj_ofFlat : IsProj (View.ofFlat (p := p) (k := k) (c := c)) :=
  ((IsProj.pi fun _ => .apply _).prodMk (.pi fun _ => .apply _)).prodMk (.pi fun _ => .pi fun _ => .apply _)

/-- The circuit for a view of a simulation is a small sampler, as `Simulates` requires. -/
theorem hasSampler_view {r w W : ℕ} {draw : Str r → View p k c}
    (h : HasCircuit (ι := Fin r) (fun ω => AgainstGates.View.flat (p := p) (k := k) (c := c) (draw ω)) w)
    (short : p + c + r + k < w) (large : 2 * w ≤ W) : HasSampler (law draw) W :=
  ⟨by rw [len_view]; omega, r, by omega, draw,
    (View.isProj_ofFlat.comp_circ ((hasCircuit_iff _).1 h)).mono (by omega), rfl⟩

/-- Against the real view of a good simulation, a quantum attacker of size S has advantage at most 1/(4S). -/
theorem good_simulation_is_secure (hQ : IsUniversal Q) (simulates : Simulates G Q advice) {σ : Simulation p c}
    (good : σ.Good G T) (hS : 0 < S) (hT : 10000 * S ^ 2 ≤ T) (A : CCAAttacker Q p c) (size : A.size ≤ S)
    (allowed : advice.Allows A.start) :
    |((unif (Str σ.coins)).ex fun ω => playChallenger A 0 (σ.challenger (σ.real ω))) -
      (unif (Str σ.coins)).ex fun ω => playChallenger A 1 (σ.challenger (σ.real ω))| ≤ 1 / S / 4 := by
  obtain ⟨⟨w, short, realCircuit, idealCircuit, decCircuit, fools⟩, symmetric, hidden⟩ := good
  let real : Str σ.coins → View p σ.keyLen c := σ.real
  let ideal : Str σ.coins → View p σ.keyLen c := σ.ideal
  have coins := describes_bits σ.coins
  -- W is the size of the attacker and the challenger together.
  obtain ⟨W, hW⟩ : ∃ W, W = 128 * S ^ 2 * (13 * (3 * w)) := ⟨_, rfl⟩
  have square : S ≤ S ^ 2 := Nat.le_self_pow two_ne_zero S
  obtain ⟨large, larger, affordable⟩ : 2 * w ≤ W ∧ S * 64 ≤ W ∧ 2 * W ≤ T * w := by
    have : W = 4992 * (S ^ 2 * w) := by rw [hW]; ring
    have : w ≤ S ^ 2 * w := Nat.le_mul_of_pos_left w (by omega)
    have : S ^ 2 ≤ S ^ 2 * w := Nat.le_mul_of_pos_right _ (by omega)
    have : 10000 * (S ^ 2 * w) ≤ T * w := mul_assoc 10000 (S ^ 2) w ▸ Nat.mul_le_mul_right w hT
    omega
  -- The gates cannot tell the real view from the ideal one, so neither can quantum circuits of size W.
  have withGates : IndistWith G (T * w) (1 / T) (law real) (law ideal) :=
    ((fools_iff coins coins _ _).1 fools).map_proj View.isProj_ofFlat
  have quantum : QIndist Q advice W (1 / T + 1 / W) (law real) (law ideal) :=
    simulates (by omega) (hasSampler_view realCircuit short large) (hasSampler_view idealCircuit short large)
      (withGates.mono affordable le_rfl)
  -- Restate the two properties of the ideal view for distributions.
  have interchangeable : ((law ideal).map fun v => (v.1, fun m => v.2 (m + 1))) = law ideal := Law.ext_pr fun v =>
    (coins.prob_eq _).symm.trans ((congrArg Rat.cast (symmetric (· = v))).trans (coins.prob_eq _))
  have unguessable (guess : (Str p × Str σ.keyLen) × Str c → Str c) :
      ((law ideal).pr fun v => guess (v.1, v.2 0) = v.2 1) ≤ 1 / T :=
    le_of_le_of_eq ((coins.prob_le_iff _ _).1 (hidden fun keys y => guess (keys, y))) (by push_cast; rfl)
  have secure := real_view_is_secure hQ A size hS allowed (w := 3 * w) (ε := 1 / T + 1 / W)
    (dec := puncturedDecryption σ) (real := law real) ((hasCirc_puncturedDecryption decCircuit).mono (by omega))
    (by omega) (by rw [← hW]; exact quantum) interchangeable unguessable
  have plays (b : F2) : ((unif (Str σ.coins)).ex fun ω => playChallenger A b (σ.challenger (σ.real ω))) =
      (law real).ex (playView A (puncturedDecryption σ) b) :=
    Law.ex_congr (unif (Str σ.coins)) fun ω => playChallenger_simulation A b σ (real ω)
  -- Each of the three kinds of loss is at most 1/(64S).
  have small {x y : ℕ} (le : x * (S * 64) ≤ y) (pos : 0 < y) : (x / y : ℝ) ≤ 1 / S / 64 := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast le
  have loss₁ := small (x := 1) (y := T) (by omega) (by omega)
  have loss₂ := small (x := 1) (y := W) (by omega) (by omega)
  have loss₃ := small (x := S) (y := T) (by rw [← mul_assoc, ← sq]; omega) (by omega)
  rw [Nat.cast_one] at loss₁ loss₂
  rw [mul_one_div] at secure
  rw [plays, plays]
  linarith

end ThreeXors.PostQuantum
