import RingLPN.Exact.Lift
import RingLPN.Exact.TopUp

/-! # A solver for errors of expected weight also solves few samples modulo `Φ` with errors of a smaller exact weight -/

noncomputable section
namespace RingLPN.Exact
open Complexity

variable {n M v u : ℕ} [NeZero n]

/-- Lift each sample to `R`, and top up its `v` errors to the expected weight `u`. -/
def convert (v u : ℕ) (S : Samples n M) : Law (Samples n M) :=
  Law.pi fun i => (liftSample v (S i)).bind fun p => (topUp n v u).map fun y => (p.1, p.2 + y)

/-- Convert the samples, run the solver `A`, and reduce its answer modulo `Φ`. -/
def solveModΦ (A : Samples n M → Law (R n)) (v u : ℕ) (S : Samples n M) : Law (R n) :=
  (convert v u S).bind fun S' => (A S').map fun s => s.modΦ

variable (odd : Odd n) (pos : 0 < u) (room : 2 * v ≤ u) (le : 2 * u ≤ n)
include odd pos room le

theorem close_convert (s : R n) : Close (M * ((2 * u) ^ 2 / n + 4 / u) : ℝ)
    ((samples M (exactWeight n v) s).bind fun S => convert v u (reduce S)) (samples M (expectedWeight n u) (lift 0 s)) := by
  have one : sample (exactWeight n v ⋆ topUp n v u) (lift 0 s) = (sample (exactWeight n v) s).bind fun p =>
      (liftSample v (p.1.modΦ, p.2.modΦ)).bind fun p => (topUp n v u).map fun y => (p.1, p.2 + y) := by
    rw [← Law.bind_bind, sample_bind_liftSample odd fun _ => parity_of_exactWeight (by omega)]
    exact Law.ext' fun g => by simp only [sample, Law.ex_bind, Law.ex_map, ex_conv, add_assoc]
  have all : samples M (exactWeight n v ⋆ topUp n v u) (lift 0 s) =
      (samples M (exactWeight n v) s).bind fun S => convert v u (reduce S) := by
    rw [samples, one]
    exact Law.pi_bind _ _
  rw [← all]
  exact ((Close.bind (unif (R n)) fun _ => (close_topUp pos room le).map _).iid (Fin M)).mono (by rw [Fintype.card_fin])

theorem recovers_solveModΦ {A : Samples n M → Law (R n)} {p : ℝ} (h : Recovers A (expectedWeight n u) p) :
    RecoversModΦ (solveModΦ A v u) (exactWeight n v) (p - M * ((2 * u) ^ 2 / n + 4 / u)) := fun s =>
  calc _ ≤ (((samples M (exactWeight n v) s).bind fun S => convert v u (reduce S)).bind A).pr (· = lift 0 s) :=
        sub_le_iff_le_add.2 ((h _).trans (((close_convert odd pos room le s).bind_left A).symm.pr_le _))
    _ ≤ (((samples M (exactWeight n v) s).bind fun S => convert v u (reduce S)).bind A).pr (·.modΦ = s.modΦ) :=
        Law.pr_mono _ fun _ eq => eq ▸ modΦ_lift 0 s

end RingLPN.Exact
