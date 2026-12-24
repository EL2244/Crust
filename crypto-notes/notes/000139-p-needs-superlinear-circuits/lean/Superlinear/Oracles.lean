import Superlinear.Oracles.Removal

/-! # Recursion by means of an oracle (Sections 17.1, 17.4 and 19.1)

Each level of the recursion only approximates its task, while the level above it guesses so many bits that it would
magnify the error beyond use. The remedy is to write each level as if the one below were exact, as a program with an
oracle, and to remove the oracle afterwards, for very many calls at once.

| File in `Oracles/` | Subject |
|-|-|
| `Kernels`, `Fourier` | algorithms with negative probabilities, and their norms |
| `Runs`, `Computes` | programs with an oracle and their cost; the rest of Part III is written in this language |
| `Circuits`, `Batches` | programs give the paper's oracle circuits |
| `Mixtures`, `Pooling` | when an oracle is *removable*, its programs are close to small signed sums |
| `SelectedEdges`, `Selection` | guessing slots for a few items, with signs that add up to 1 |
| `Correction`, `Compaction`, `Removal` | a few exact calls correct the errors of many approximate ones |

This file draws the conclusion. A kernel that has a cheap approximation can join a removable oracle, and the oracle
stays removable. The new oracle answers one question for the new kernel together with many questions for the old oracle,
so that the two halves have the same price. Either half can be used alone, by giving the other its trivial pair. -/

noncomputable section
namespace Superlinear.Recursion
open Complexity Finset
variable {O : Oracle} {α β : Type} {F R : α → β → ℝ} {n c e r scale : ℕ}

/-! ## A kernel beside the old oracle -/

/-- One call of `F`, beside `n` calls of `O`. -/
def Oracle.beside (O : Oracle) (n : ℕ) (F : α → β → ℝ) (x : α × (Fin n → O.In)) (y : β × (Fin n → O.Out)) : ℝ :=
  F x.1 y.1 * tensor (Fin n) O.kernel x.2 y.2

/-- The calls of `O` do not magnify the error of an approximation. -/
theorem NearOracle.beside [Fintype β] (h : NearOracle R F e) (O : Oracle) (n : ℕ) :
    NearOracle (O.beside n R) (O.beside n F) e := by
  have sameNorm {G : α → β → ℝ} {a : ℝ} (hG : NormLE G a) : NormLE (O.beside n G) a :=
    ((hG.pre Prod.fst).pair ((NormLE.prod fun _ : Fin n => O.norm).pre Prod.snd)).mono (by simp)
  obtain ⟨x, y, new⟩ := h.accepts
  obtain ⟨x', y', old⟩ := O.accepts
  exact {
    norm := sameNorm h.norm
    accepts := ⟨(x, fun _ => x'), (y, fun _ => y'), by simp [Oracle.beside, tensor, new, old]⟩
    close := (sameNorm h.close).congr fun x y => (sub_mul _ _ _).symm }

variable [Strings α] [Strings β]

/-- A program can be pooled together with calls of `O` that cost no more than it does. -/
theorem Runs.pooled_beside (h : Runs O 1 F c) (removable : O.Removable scale) (pos : 0 < n) (old : n * O.price ≤ c)
    (short : 3 * len β + 2 ≤ c) : Pooled (O.beside n F) (2 * c) O.guessPrice (30 * scale) := by
  have : Nonempty (Fin n) := ⟨⟨0, pos⟩⟩
  have first := h.pre fun x : α × (Fin n → O.In) => x.1
  have second := ((Runs.oracle (O := O)).each (N' := 1) (Fin n) (one_dvd _)).pre fun x : α × (Fin n → O.In) => x.2
  have both : Runs O 1 (O.beside n F) (3 * (2 * c)) :=
    (first.pair second).le (by lengths; linarith [Nat.mul_le_mul_left n O.short, Nat.zero_le (n * len O.In)])
  have pooled := (both.pooled removable).cheaper (by omega)
  rwa [← Nat.mul_assoc] at pooled

/-! ## The new oracle -/

variable [Fintype α] [Fintype β]

section
variable (near : NearOracle R F e) (short : 3 * (len α + len β) + 2 ≤ n * O.price)

/-- The oracle that answers one call of `F` together with `n` calls of `O`. -/
def Oracle.extend : Oracle where
  In := α × (Fin n → O.In)
  Out := β × (Fin n → O.Out)
  kernel := O.beside n F
  price := 2 * (n * O.price)
  guessPrice := O.guessPrice
  norm := (near.beside O n).norm
  accepts := (near.beside O n).accepts
  short := by lengths; linarith [Nat.mul_le_mul_left n O.short]

/-- The new oracle answers a question for `F`. -/
theorem Oracle.extend_runs_new : Runs (O.extend near short) 1 F (2 * (n * O.price)) := by
  obtain ⟨x₀, y₀, accepted⟩ := O.accepts
  have call : Runs (O.extend near short) 1 (O.beside n F) (2 * (n * O.price)) := Runs.oracle (O := O.extend near short)
  have input : HasCirc (fun x : α => (x, fun _ : Fin n => x₀)) 0 := by gates
  have output : HasCirc (fun y : β => (y, fun _ : Fin n => y₀)) 0 := by gates
  exact (call.substitute input output fun _ _ same => congrArg Prod.fst same).finish
    (fun x y => by simp [Oracle.beside, tensor, accepted]) le_rfl

/-- It also answers the old questions, in batches of `n`. -/
theorem Oracle.extend_runs_old : Runs (O.extend near short) n O.kernel (2 * O.price) := by
  obtain ⟨x₀, y₀, accepted⟩ := near.accepts
  have call : Runs (O.extend near short) 1 (O.beside n F) (2 * (n * O.price)) := Runs.oracle (O := O.extend near short)
  have input : HasCirc (fun x : Fin n → O.In => (x₀, x)) 0 := by gates
  have output : HasCirc (fun y : Fin n → O.Out => (y₀, y)) 0 := by gates
  have batch : Runs (O.extend near short) 1 (tensor (Fin n) O.kernel) (Fintype.card (Fin n) * (2 * O.price)) :=
    (call.substitute input output fun _ _ same => congrArg Prod.snd same).finish
      (fun x y => by simp [Oracle.beside, accepted]) (by rw [Fintype.card_fin]; linarith)
  simpa using batch.apart

end

/-- **A kernel with a cheap approximation joins the oracle.** Let a program of cost `c` approximate `F` to `e` bits, and
let an exact program cost `2 ^ r * c`. Then there is a new removable oracle that answers a question for `F` at the cost
`2 * c`, and the old questions at twice their price. Removing it takes `O(r)` times as many gates as before.

The cost `c` is a whole number of old calls, and it covers a guessed bit and the bits of a new call. The real demand is
the last one: for each guessed bit that the exact program could pay for, the approximation has a constant number of bits
of accuracy. -/
theorem Oracle.Removable.extend (removable : O.Removable scale) (hF : NormLE F 1) (accepts : ∃ x y, F x y = 1)
    (close : NormLE (fun x y => R x y - F x y) (1 / 2 ^ e)) (approximate : Runs O 1 R c)
    (exact : Runs O 1 F (2 ^ r * c)) (multiple : O.price ∣ c) (price : O.guessPrice ≤ c)
    (short : 3 * (len α + len β) + 2 ≤ c) (accurate : 2 ^ 24 * (2 ^ r * sparsity * c) ≤ O.guessPrice * e) :
    ∃ O' : Oracle, O'.guessPrice = O.guessPrice ∧ O'.Removable ((r + 1) * (2 ^ 27 * (30 * scale))) ∧
      Runs O' 1 F (2 * c) ∧ ∃ n > 0, Runs O' n O.kernel (2 * O.price) := by
  obtain ⟨n, rfl⟩ := exists_eq_mul_left_of_dvd multiple
  have pos : 0 < n := Nat.pos_of_mul_pos_right (by omega : 0 < n * O.price)
  have near : NearOracle R F e := ⟨hF, accepts, close⟩
  have dearer : n * O.price ≤ 2 ^ r * (n * O.price) := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos r)
  have scaled := removable.le
  -- Both programs can be pooled, because the old oracle is removable.
  have cheap := approximate.pooled_beside removable pos le_rfl (by omega)
  have expensive := exact.pooled_beside removable pos dearer (by omega)
  rw [Nat.mul_left_comm 2] at expensive
  -- So compaction pools the new oracle at the lower of the two prices.
  have pooled := Pooled.of_approximation (near.beside O n) cheap expensive removable.pos
    (scaled := by omega)
    (price := by omega)
    (short := by lengths; linarith only [short, Nat.mul_le_mul_left n O.short])
    (accurate := by linarith only [accurate])
  exact ⟨O.extend near short, rfl, ⟨pooled, removable.pos, scaled.trans (by linarith only [Nat.zero_le (r * scale)])⟩,
    O.extend_runs_new near short, n, pos, O.extend_runs_old near short⟩

end Superlinear.Recursion
