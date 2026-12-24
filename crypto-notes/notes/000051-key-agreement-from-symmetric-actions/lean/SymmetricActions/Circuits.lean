import SymmetricActions.Definitions
import Shared.Quantum.Circuits.Attackers

/-! # Putting quantum circuits together

Classical circuits are quantum circuits, and circuits can be run one after another or side by side. The constants are
round upper bounds. -/

noncomputable section
namespace SymmetricActions.QuantumModel.Computes
open Complexity Cryptography Shared.Quantum

variable {Q : QuantumModel} {X Y Z : Type} [Bits X] [Bits Y] [Bits Z] {S T : ℝ} {s : ℕ}

theorem mono {f : X → Law Y} (h : Q.Computes f S) (le : S ≤ T) : Q.Computes f T :=
  h.imp fun _ h => ⟨h.1.trans le, h.2⟩

theorem congr {f g : X → Law Y} (h : Q.Computes f S) (eq : ∀ x, g x = f x) : Q.Computes g S :=
  (funext eq : g = f) ▸ h

theorem nonneg {f : X → Law Y} (h : Q.Computes f S) : 0 ≤ S := h.elim fun s h => s.cast_nonneg.trans h.1

/-- A Boolean circuit. -/
theorem of_hasCirc {f : X → Y} (h : HasCirc f s) : Q.Computes (fun x => Law.pure (f x)) (100 * (s + len Y)) :=
  ⟨_, by norm_cast; omega, h.hasQCirc Q.isGateSet.contains⟩

/-- A Boolean circuit with fair coins. -/
theorem of_hasRandomCirc {f : X → Law Y} (h : HasRandomCirc f s) : Q.Computes f (1000 * (s + len X + len Y)) :=
  ⟨_, by norm_cast; omega, h.hasQCirc Q.isGateSet.contains⟩

/-- The second circuit reads the input and the output of the first. -/
theorem bind {f : X → Law Y} {g : X × Y → Law Z} (hf : Q.Computes f S) (hg : Q.Computes g T) :
    Q.Computes (fun x => (f x).bind fun y => g (x, y)) (S + T + 100 * (len X + len Y)) := by
  obtain ⟨s, hs, hf⟩ := hf
  obtain ⟨t, ht, hg⟩ := hg
  refine ⟨_, ?_, hf.bind_withInput Q.isGateSet.contains hg⟩
  push_cast
  linarith [(len X).cast_nonneg (α := ℝ), (len Y).cast_nonneg (α := ℝ)]

/-- A Boolean circuit prepares the input. -/
theorem comp {g : Y → Law Z} {f : X → Y} (hg : Q.Computes g T) (hf : HasCirc f s) :
    Q.Computes (fun x => g (f x)) (T + 200 * (s + len Y)) := by
  obtain ⟨t, ht, hg⟩ := hg
  refine ⟨_, ?_, hg.comp Q.isGateSet.contains hf⟩
  push_cast
  linarith [s.cast_nonneg (α := ℝ), (len Y).cast_nonneg (α := ℝ)]

/-- A Boolean circuit reads the input and the output. -/
theorem map {f : X → Law Y} {g : X × Y → Z} (hf : Q.Computes f S) (hg : HasCirc g s) :
    Q.Computes (fun x => (f x).map fun y => g (x, y)) (S + 100 * (s + len X + len Y + len Z)) :=
  (hf.bind (of_hasCirc hg)).mono (by linarith)

/-- Independent runs on the same input, each with its own copy of the advice. -/
theorem pi {ι : Type} [Fintype ι] [Nonempty Y] {f : ι → X → Law Y} (h : ∀ i, Q.Computes (f i) S) :
    Q.Computes (fun x => Law.pi fun i => f i x) (Fintype.card ι * (S + 100 * (len X + len Y))) := by
  refine ⟨_, ?_, HasQCirc.pi (s := ⌊S⌋₊) Q.isGateSet.contains fun i =>
    (h i).elim fun _ h => h.2.mono (Nat.le_floor h.1)⟩
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i⟩⟩
  · simp
  push_cast
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  linarith [Nat.floor_le (h i).nonneg, (len X).cast_nonneg (α := ℝ), (len Y).cast_nonneg (α := ℝ)]

end SymmetricActions.QuantumModel.Computes
