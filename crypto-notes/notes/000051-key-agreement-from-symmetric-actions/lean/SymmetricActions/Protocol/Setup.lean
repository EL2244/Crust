import SymmetricActions.Protocol.MovesTime
import SymmetricActions.Outline
import Shared.Cryptography.Approximate.Permutations
import Shared.Complexity.Machines.Time

/-! # The uniform protocol for an explicit list of programs (Theorem 8.14 (a) and (b)) -/

noncomputable section
namespace SymmetricActions.Cards
open Equiv Complexity Cryptography
set_option synthInstance.maxSize 2000

section
variable {α : Type} {e : α → Tree} {ι : α → Type} [∀ a, Coded (ι a)] [∀ a, Fintype (ι a)]

@[ptime] theorem puniform_option (h : Listed e ι) : PUniform e fun a => Option (ι a) := by
  obtain ⟨φ, hφ⟩ := Listed.exists_equiv (e := e) (ι := fun a => Fin (Fintype.card (ι a) + 1)) (κ := fun a => Option (ι a))
    (by polytime) (by polytime) (by simp [Nat.card_eq_fintype_card])
  exact ⟨inferInstance, inferInstance, (PApprox.law (f := fun a i => φ a i) (.fin (by polytime)) hφ.unlam).congr
    fun a => (law_bijective (φ a).bijective).symm⟩

end

/-- For each `n`, a list of programs that the parties can write down and read in time polynomial in `n` and `n ^ d n`. -/
structure Setup (d : ℕ → ℕ) where
  /-- The names of the programs, and of their wires. -/
  (J I : ℕ → Type)
  [finiteJ : ∀ n, Fintype (J n)] [decJ : ∀ n, DecidableEq (J n)] [codedJ : ∀ n, Coded (J n)]
  [finiteI : ∀ n, Fintype (I n)] [decI : ∀ n, DecidableEq (I n)] [codedI : ∀ n, Coded (I n)]
  m : ℕ → ℕ
  program : ∀ n, J n → Program n (I n) (m n)
  slack : PTime enc d
  listedJ : Listed (clock d) J
  listedI : Listed (clock d) I
  ptime_m : PTime (clock d) m
  ptime_program : PTime (clock d) program
  runnable : ∀ n, 0 < n → Runnable (program n) (d n)
  opens : ∀ n j, (program n j).Opens

namespace Setup
attribute [instance] finiteJ decJ codedJ finiteI decI codedI
variable {d : ℕ → ℕ} (U : Setup d) (n : ℕ)

include U in
theorem listed_images : Listed (clock d) fun n => Fin (d n) → Fin n :=
  .pi (.fin (U.slack.pull _ ptime_degree)) (.fin ptime_degree.weaken)
    ((PTime.pbound (e := clock d) (n := fun n => n ^ d n) PTree.self.snd).of_le fun n => by simp [Nat.card_eq_fintype_card])

/-- Each program is run this many times, and once more. -/
def runs : ℕ := 2 * (4 * U.m n + 1) ^ 2 * (Fintype.card (U.J n) + (n + 1))

theorem ptime_runs : PTime (clock d) U.runs := by
  unfold runs; polytime [U.ptime_m, U.listedJ]

abbrev Runs : Type := U.J n × Fin (U.runs n + 1)

abbrev Coins : Type := AliceCoins n (U.I n) (U.m n) (U.Runs n) × (U.J n → F2) × BobCoins n (U.I n) (U.m n) (U.Runs n)

/-- Fair coins give nearly uniform coins for the parties (Remark 8.15). -/
theorem exists_draw : ∃ (r : ℕ → ℕ) (draw : ∀ n, Str (r n) → U.Coins n), PTime (clock d) r ∧
    PTime (ext (clock d) fun n => Str (r n)) (fun p => draw p.1 p.2) ∧ ∀ n, Close (1 / 2 ^ (n + 3)) (law (draw n)) (unif _) := by
  have uniform : PApprox (clock d) fun n => unif (U.Coins n) := by polytime [U.ptime_m, U.listedJ, U.listedI, U.ptime_runs]
  obtain ⟨_, ⟨r, draw, hr, hdraw, eq⟩, close⟩ := uniform.exists_sample (k := (· + 3)) (by polytime)
  exact ⟨r, draw, hr, hdraw, fun n => eq n ▸ close n⟩

def draw : Str (U.exists_draw.choose n) → U.Coins n := U.exists_draw.choose_spec.choose n

/-- **The protocol.** -/
abbrev protocol : BlackBoxParties n := (parties (U.program n) (U.runs n)).blackBox (d n) (U.draw n)

theorem fair : Close (1 / 2 ^ (n + 3)) (law (U.draw n)) (unif _) :=
  U.exists_draw.choose_spec.choose_spec.2.2 n

theorem runIn : BlackBoxParties.RunIn (fun n => n ^ d n) U.protocol := by
  obtain ⟨hr, hdraw, -⟩ := U.exists_draw.choose_spec.choose_spec
  refine ⟨(polyTimeIn_pow_iff .self U.slack).2 (PTime.pair (e := clock d) hr ?_),
    (polyTimeIn_pow_iff PTime.self.sigmaFst (U.slack.pull _ PTime.self.sigmaFst)).2 ?_⟩
  · dsimp only
    polytime [U.ptime_m, U.listedJ, U.listedI, U.ptime_runs]
  let Input := Σ n, Str (U.protocol n).coins × List (Str (U.protocol n).bits) × List Bool
  have input : PTime (paddedBy fun p : Input => p.1 ^ d p.1) fun p => p := .paddedBy_self
  have time : PTree (paddedBy fun p : Input => p.1 ^ d p.1) fun p => clock d p.1 := input.sigmaFst.pair (.paddedBy_bound _)
  exact ptime_blackBox (U.listedJ.pull _ time) (U.ptime_runs.pull _ time) input.sigmaFst (U.ptime_m.pull _ time)
    (U.listedI.pull _ time) (U.ptime_program.pull _ time) (U.listed_images.pull _ time)
    (draw := fun p : Input => U.draw p.1) (ρ := fun p => p.2.1)
    (hdraw.pull (fun p : Input => ⟨p.1, p.2.1⟩) (time.node input.sigmaSnd.fst)) input.sigmaSnd.snd.fst input.sigmaSnd.snd.snd

theorem error_le {n : ℕ} (pos : 0 < n) {X : Type} [MulAction (Perm (Fin n)) X] (x : X) :
    (((U.protocol n).acting X).on x).error ≤ 1 / 2 ^ n := by
  refine ((U.runnable n pos).error_le (U.fair n) x).trans ?_
  set k := Fintype.card (U.J n)
  have exponent : ((k + (n + 1) : ℕ) : ℝ) ≤ 2 * (U.runs n + 1 : ℕ) * (1 / (2 * (4 * U.m n + 1))) ^ 2 :=
    calc ((k + (n + 1) : ℕ) : ℝ) = 2 * (U.runs n : ℕ) * (1 / (2 * (4 * U.m n + 1))) ^ 2 := by
          simp only [runs, k]; push_cast; field_simp
      _ ≤ _ := by gcongr; omega
  have tail : Real.exp (-(k + (n + 1) : ℕ)) ≤ 1 / 2 ^ (k + (n + 1)) := by
    rw [Real.exp_neg, ← mul_one (Nat.cast _), Real.exp_nat_mul, one_div]
    gcongr
    linarith [Real.add_one_le_exp 1]
  calc _ ≤ (2 : ℝ) ^ k * (1 / 2 ^ (k + (n + 1))) + (1 / 2 ^ (n + 3) + 1 / 2 ^ (n + 3)) := by
        gcongr
        · exact_mod_cast Nat.lt_two_pow_self.le
        · exact (Real.exp_le_exp.2 (neg_le_neg exponent)).trans tail
    _ = 3 / 4 / 2 ^ n := by simp only [pow_add]; field_simp; norm_num
    _ ≤ _ := by gcongr; norm_num

end Setup
end SymmetricActions.Cards
