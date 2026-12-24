import LossyFunctions.OneShot.Primitives
import LossyFunctions.Hybrids.Hardness
import LossyFunctions.Hybrids.Pseudorandom
import LossyFunctions.Setting.Obfuscation
import LossyFunctions.Setting.Permutations
import LossyFunctions.Setting.Passage
import Shared.Quantum.Circuits.Indist

/-!
# The assumptions, against quantum circuits

Quantum circuits with classical inputs and outputs are a class of attackers. Each run has its own copy of the advice. So
all the hybrid arguments apply to them as they stand.
-/

noncomputable section
namespace LossyFunctions
open Complexity Cryptography Filter Function Regime Shared.Quantum

namespace QuantumModel

theorem abs_accept_sub_le {M : QuantumModel} {X : Type} [Bits X] {μ ν : Law X} {S : ℕ} {ε : ℝ} (h : M.Indist μ ν S ε)
    {A : X → Law Bool} (runs : M.Runs A S) : |(μ.bind A).pr (· = true) - (ν.bind A).pr (· = true)| ≤ ε :=
  le_trans (le_of_eq (by simp [advantage])) (h (fun x => (A x).map fun b => if b then 1 else 0)
    (HasQCirc.select runs _ (fun _ => ()) (fun _ _ _ => rfl) fun _ _ => rfl))

variable [Regime] (M : QuantumModel) {u s t : Scale}

/-- Quantum circuits of size `poly(T)`. -/
@[reducible] def attackers : Attackers where
  Feasible {X Y} _ _ A := Short ⊤ X ∧ Short ⊤ Y ∧ ∃ p, Poly ⊤ p ∧ ∀* i, M.Runs (A i) (p i)
  short h := ⟨h.1, h.2.1⟩
  circuit {X Y _ _ _ _ m f} h := by
    obtain ⟨p, hp, circ⟩ := h.circuit
    have runs := circ.mono fun i c =>
      HasRandomCirc.hasQCirc (advice := M.advice) (f := fun x => law (f i x)) M.universal
        ⟨m i, Nat.le_add_left _ (p i), _, c.mono (Nat.le_add_right _ _), fun _ => rfl⟩
    exact ⟨by small, h.cod, _, by small, runs⟩
  comp := by
    rintro X Y Z _ _ _ _ _ _ A f ⟨-, hZ, p, hp, hA⟩ hf
    obtain ⟨c, hc, circ⟩ := hf.circuit
    have runs := (hA.and circ).mono fun _ h => HasQCirc.comp M.universal h.1 h.2
    exact ⟨hf.dom, hZ, _, by small, runs⟩
  bind := by
    rintro X Y Z _ _ _ _ _ _ A B ⟨hX, hY, p, hp, hA⟩ ⟨-, hZ, c, hc, hB⟩
    have runs := (hA.and hB).mono fun _ h => HasQCirc.bind_withInput M.universal h.1 h.2
    exact ⟨hX, hZ, _, by small, runs⟩
  iid := by
    rintro X Y _ _ _ _ A m ⟨hX, hY, p, hp, hA⟩ hm
    have runs := hA.mono fun i h => HasQCirc.pi M.universal fun _ : Fin (m i) => h
    simp only [Fintype.card_fin] at runs
    exact ⟨hX, by small, _, by small, runs⟩

variable {M}

theorem hidden {X : Index → Type} [∀ i, Bits (X i)] {μ ν : ∀ i, Law (X i)}
    (h : ∀ f, Exp s f → ∀* i, M.Indist (μ i) (ν i) (f i) (1 / (f i + 1))) : letI := M.attackers; Hidden s μ ν := by
  rintro A ⟨-, -, p, hp, runs⟩ f hf
  filter_upwards [h (fun i => f i + p i) (by small), runs] with i h runs
  have := abs_accept_sub_le h (HasQCirc.mono runs (Nat.le_add_left _ _))
  refine (mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)).trans ?_
  rw [mul_one_div, div_le_one (by positivity)]
  exact_mod_cast (by omega : f i ≤ f i + p i + 1)

theorem obfuscator_hides {O : PerfectObfuscator} (h : O.SecureAgainst M) : letI := M.attackers; O.Hides := by
  intro s size fits C C' same
  refine hidden fun f hf => ?_
  filter_upwards [of_subexponentially h (fun _ _ _ _ _ h le le' C C' e => (h C C' e).mono le le') fits
    (.of_forall fun _ => le_rfl) hf, same] with i h same using h _ _ same

theorem permutations_hide {P : PermutableFamily} (h : P.SecureAgainst M) : letI := M.attackers; P.Hides := by
  intro s k m sk y y' next
  refine hidden fun f hf => ?_
  filter_upwards [of_subexponentially h (fun _ _ _ _ _ h le le' m hm y y' e => (h m hm y y' e).mono le le') sk
    (.of_forall fun _ => le_rfl) hf, next] with i h next using h _ next.1 _ _ next.2

theorem generator_hidden {G : ∀ n, Str n → Str n × Str n} (h : Subexponentially fun n => M.Indist (law (G n)) (unif _))
    (st : s ≪ t) {k : Index → ℕ} (long : ∀* i, t i ≤ k i) :
    letI := M.attackers; Hidden s (fun i => law (G (k i))) fun _ => unif _ :=
  hidden fun _ hf => of_subexponentially h (fun _ _ _ _ _ h le le' => QIndist.mono h le le') st long hf

theorem hasGenerator (h : M.GeneratorExists) : letI := M.attackers; HasGenerator := by
  obtain ⟨G, fast, secure⟩ := h
  let _ := M.attackers
  exact ⟨fun k st long hk =>
    ⟨fun i => G (k i), .of_efficient fast (by ptime) (by ptime) k (by small), generator_hidden secure st long⟩⟩

theorem hardAt {α : Type} [Coded α] {A : PromiseProblem α} (h : M.HardInWorstCase A) (hu : u.BoundsAttacker) :
    letI := M.attackers; HardAt u A := by
  rintro D ⟨-, -, p, ⟨e, hp⟩, runs⟩
  filter_upwards [hu _ fun c => h (c * e), hp, runs, u.two_le] with i ⟨c, le, hard⟩ hp runs two
  obtain ⟨a, short, errs⟩ :=
    hard (D i) (HasQCirc.mono runs (hp.trans (by rw [pow_mul]; exact Nat.pow_le_pow_left le e)))
  have : (1 : ℝ) / 2 ^ u i ≤ 1 / 2 ^ 2 := one_div_le_one_div_of_le (by norm_num) (pow_le_pow_right₀ (by norm_num) two)
  refine ⟨a, short, ?_⟩
  rw [Law.pr_not]
  linarith

end QuantumModel

end LossyFunctions
