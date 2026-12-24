import EKEM.Machine.Charts
import Shared.Probability.Expectation
import Shared.Quantum.Circuits.Basic

/-! # The probability of a result, one instruction at a time -/

noncomputable section
namespace EKEM
open Matrix Shared.Quantum

variable {Query Line Array Qubit State : Type}

def Instr.IsAsk : Instr Query Line Array Qubit → Prop
  | .ask .. => True
  | _ => False

theorem Instr.weight_nonneg (o : Instr Query Line Array Qubit) : 0 ≤ o.weight := by cases o <;> norm_num [weight]

/-- No probability is lost in an instruction. -/
theorem Instr.sum_normSq_act [Fintype Qubit] [DecidableEq Qubit] (o : Instr Query Line Array Qubit) (H : Hash)
    (ψ : Ket (Qubit → Bool)) : o.weight * ∑ b, normSq (o.act H b ψ) = normSq ψ := by
  have half {ψ' : Ket (Qubit → Bool)} (h : normSq ψ' = normSq ψ) : 1 / 2 * ∑ _ : Bool, normSq ψ' = normSq ψ := by
    rw [Fintype.sum_bool, h]
    ring
  cases o with
  | gate g => exact half (((invertibleGates_toffoliHadamard.unitary _ g.mem).onWires g.wires).normSq_mulVec ψ)
  | measure q _ => simpa only [weight, act, one_mul, outcomeProb_eq_normSq] using sum_outcomeProb ψ (· q)
  | superposedHash _ _ wires =>
    refine half (((isIsometry_basisMap (Function.Involutive.injective fun z => funext ?_)).onWires
      wires).normSq_mulVec ψ)
    rintro (i | j) <;> simp
  | _ => exact half rfl

def Instr.target : Instr Query Line Array Qubit → Option Line
  | .jump _ target => target
  | _ => none

namespace Program
variable (A : Program Query) {H : Hash} {game : Game Query State} {input : ℕ → Bool} {E : (ℕ → Bool) → Prop}
  {t u : ℕ} {l : A.Line} {M : Memory A.Array} {s : State} {ψ : Ket (A.Qubit → Bool)}

theorem after_eq : A.after l M = bif (A.instr l).jumps M then (A.instr l).target else A.next l := by
  unfold after
  cases A.instr l <;> simp [Instr.jumps, Instr.target]

open Classical in
theorem probFrom_none :
    A.probFrom H game input E t none M s ψ = if E fun i => M (A.output, i) then normSq ψ else 0 := by
  cases t <;> rfl

theorem probFrom_succ (h : ¬ (A.instr l).IsAsk) : A.probFrom H game input E (t + 1) (some l) M s ψ =
    (A.instr l).weight * ∑ b, A.probFrom H game input E t (A.after l M)
      ((A.instr l).effect input ((A.instr l).outcome H M b) M) s ((A.instr l).act H b ψ) := by
  rw [probFrom]
  generalize A.instr l = o at h
  cases o <;> first
    | exact (h trivial).elim
    | (simp only [Instr.weight, Instr.outcome, Instr.act, Fintype.sum_bool]; ring)

theorem probFrom_ask (h : (A.instr l).IsAsk) : ∃ kind question, ∀ t,
    A.probFrom H game input E (t + 1) (some l) M s ψ = (game kind question s).ex fun r => r.elim 0 fun r =>
      A.probFrom H game input E t (A.after l M) ((A.instr l).effect input (padded r.1) M) r.2 ψ := by
  simp only [probFrom]
  generalize A.instr l = o at h
  cases o with
  | ask kind question _ => exact ⟨kind, question.read M, fun _ => rfl⟩
  | _ => exact h.elim

theorem probFrom_nonneg {l : Option A.Line} : 0 ≤ A.probFrom H game input E t l M s ψ := by
  induction t generalizing l M s ψ with
  | zero =>
    cases l
    · rw [probFrom_none]; split_ifs; exacts [normSq_nonneg _, le_rfl]
    · exact le_rfl
  | succ t ih =>
    obtain _ | l := l
    · simpa only [probFrom_none] using ih (l := none) (M := M) (s := s) (ψ := ψ)
    by_cases h : (A.instr l).IsAsk
    · obtain ⟨kind, question, eq⟩ := A.probFrom_ask (H := H) (game := game) (input := input) (E := E) (M := M) (s := s)
        (ψ := ψ) h
      rw [eq]
      exact Law.ex_nonneg _ _ fun r => by cases r; exacts [le_rfl, ih]
    · rw [A.probFrom_succ h]
      exact mul_nonneg (Instr.weight_nonneg _) (Finset.sum_nonneg fun _ _ => ih)

theorem probFrom_mono {l : Option A.Line} : Monotone fun t => A.probFrom H game input E t l M s ψ := by
  refine monotone_nat_of_le_succ fun t => ?_
  induction t generalizing l M s ψ with
  | zero => cases l; exacts [le_rfl, A.probFrom_nonneg]
  | succ t ih =>
    obtain _ | l := l
    · exact le_rfl
    by_cases h : (A.instr l).IsAsk
    · obtain ⟨kind, question, eq⟩ := A.probFrom_ask (H := H) (game := game) (input := input) (E := E) (M := M) (s := s)
        (ψ := ψ) h
      rw [eq, eq]
      exact Law.ex_mono _ fun r => by cases r; exacts [le_rfl, ih]
    · rw [A.probFrom_succ h, A.probFrom_succ h]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => ih) (Instr.weight_nonneg _)

theorem probFrom_le_normSq {l : Option A.Line} : A.probFrom H game input E t l M s ψ ≤ normSq ψ := by
  have halted (t M s ψ) : A.probFrom H game input E t none M s ψ ≤ normSq ψ := by
    rw [probFrom_none]
    split_ifs
    exacts [le_rfl, normSq_nonneg _]
  induction t generalizing l M s ψ with
  | zero => cases l; exacts [halted .., normSq_nonneg _]
  | succ t ih =>
    obtain _ | l := l
    · exact halted ..
    by_cases h : (A.instr l).IsAsk
    · obtain ⟨kind, question, eq⟩ := A.probFrom_ask (H := H) (game := game) (input := input) (E := E) (M := M) (s := s)
        (ψ := ψ) h
      rw [eq]
      exact (Law.ex_mono _ fun r => by cases r; exacts [normSq_nonneg ψ, ih]).trans (Law.ex_const _ (normSq ψ)).le
    · rw [A.probFrom_succ h, ← (A.instr l).sum_normSq_act H ψ]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => ih) (Instr.weight_nonneg _)

theorem probIn_le_one {input : List Bool} : A.probIn H game s input E ≤ 1 :=
  ciSup_le fun _ => A.probFrom_le_normSq.trans_eq (normSq_ket _)

theorem probIn_nonneg {input : List Bool} : 0 ≤ A.probIn H game s input E :=
  A.probFrom_nonneg.trans (le_ciSup (f := fun t =>
    A.probFrom H game (padded input) E t A.start (fun _ => false) s zeros)
    ⟨1, Set.forall_mem_range.2 fun _ => A.probFrom_le_normSq.trans_eq (normSq_ket _)⟩ 0)

theorem probIn_eq {input : List Bool} {r : ℝ}
    (h : ∀ u ≥ t, A.probFrom H game (padded input) E u A.start (fun _ => false) s zeros = r) :
    A.probIn H game s input E = r := by
  have le (u) := (A.probFrom_mono (le_max_left u t)).trans_eq (h _ (le_max_right u t))
  exact le_antisymm (ciSup_le le) ((h t le_rfl).ge.trans (le_ciSup ⟨r, Set.forall_mem_range.2 le⟩ t))

variable {A} {price price' : Operation → ℕ}

theorem HaltsWithin.mono {l} (h : A.HaltsWithin price input l M t) (le : t ≤ u) : A.HaltsWithin price input l M u := by
  induction h generalizing u with
  | halt => exact .halt
  | @step l M t _ ih =>
    rw [show u = price (A.instr l).operation + (u - price (A.instr l).operation) by omega]
    exact .step fun y => ih y (by omega)

theorem HaltsWithin.next (h : A.HaltsWithin price input (some l) M t) : ∃ u, t = price (A.instr l).operation + u ∧
    ∀ y, A.HaltsWithin price input (A.after l M) ((A.instr l).effect input y M) u := by
  generalize eq : some l = l' at h
  cases h with
  | halt => cases eq
  | step h => cases eq; exact ⟨_, rfl, h⟩

/-- Bounds for two lists of prices can be combined. -/
theorem CostsAtMost.add_mul (h : A.CostsAtMost price t) (h' : A.CostsAtMost price' u) (k : ℕ) :
    A.CostsAtMost (fun o => price o + price' o * k) (t + u * k) := by
  obtain ⟨r, le, halts⟩ := h
  obtain ⟨r', le', halts'⟩ := h'
  refine ⟨r + r' * k, by rw [Finset.sum_add_distrib, ← Finset.sum_mul]; nlinarith, fun input => ?_⟩
  have both {l M r r'} (h : A.HaltsWithin price input l M r) (h' : A.HaltsWithin price' input l M r') :
      A.HaltsWithin (fun o => price o + price' o * k) input l M (r + r' * k) := by
    induction h generalizing r' with
    | halt => exact .halt
    | step _ ih =>
      obtain ⟨r', rfl, next⟩ := h'.next
      exact (HaltsWithin.step fun y => ih y (next y)).mono (by linarith)
  exact both (halts input) (halts' input)

end Program
end EKEM
