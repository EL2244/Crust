import Shared.Quantum.Mixed.Channels
import Shared.Quantum.Algorithms.Examples
import Shared.LinearAlgebra.Growth
import OneQuantumParty.Separation.Splicing

/-!
# A check on the definition of a black-box construction

Corollary 11.2 is not vacuous. Let each party take a random string as its key, and let Alice
announce the image of hers under the one-way function. The keys agree only by luck. But whoever guesses Alice's key has
inverted the function, and this is a black-box construction in the sense of the definition.
-/

noncomputable section
namespace OneQuantumParty.Announce
open Matrix Shared.Quantum Cryptography

/-! ## Classical states of a quantum register -/

section
variable {A α ι : Type} [Fintype A] [DecidableEq A] [Fintype ι]

/-- The register holds `z i` with probability `w i`. -/
def mixture (w : ι → ℝ) (z : ι → A) : Op A := ∑ i, w i • ketbra (ket (z i)) (ket (z i))

omit [Fintype A] in
theorem mixture_zero (z : ι → A) : mixture (fun _ => 0) z = 0 := by simp [mixture]

theorem trace_mixture (w : ι → ℝ) (z : ι → A) : (mixture w z).trace.re = ∑ i, w i := by
  simp [mixture, trace_sum, trace_smul, trace_ketbra_self]

/-- Measures the function `g` of the basis state. -/
def observe (g : A → α) (a : α) (ρ : Op A) : Op A := proj (g · = a) * ρ * (proj (g · = a))ᴴ

theorem isInstrument_observe [Fintype α] (g : A → α) : IsInstrument (observe g) :=
  isInstrument_kraus (by simpa [proj_mul_proj] using (isPOVM_proj g).sum_eq_one)

theorem observe_mixture [DecidableEq α] (g : A → α) (a : α) (w : ι → ℝ) (z : ι → A) :
    observe g a (mixture w z) = mixture (fun i => if g (z i) = a then w i else 0) z := by
  refine ((hasKraus_conj _).map_sum _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
  have : proj (g · = a) *ᵥ ket (z i) = if g (z i) = a then ket (z i) else 0 := by
    funext j
    rw [proj_mulVec]
    by_cases same : j = z i <;> by_cases seen : g (z i) = a <;> simp [ket_def, same, seen]
  rw [Matrix.mul_smul, Matrix.smul_mul, conj_ketbra, this]
  ext
  by_cases seen : g (z i) = a <;> simp [ketbra_def, seen]

theorem quantumQuery_mixture {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
    (H : X → Y) (w : ι → ℝ) (x : ι → X) :
    quantumQuery H (mixture w fun i => ((x i, 0), ())) = mixture w fun i => ((x i, H (x i)), ()) := by
  refine ((hasKraus_conj _).map_sum _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [Matrix.mul_smul, Matrix.smul_mul, conj_ketbra, ← tensor_ket, kronecker_mulVec_tensor, standardOracle,
    basisMap_mulVec_ket, one_mulVec, tensor_ket, zero_add]

end

/-! ## The construction -/

variable (κ : ℕ)

/-- A party starts with a random string as its query point. Its message is the answer, and its key is the point. -/
@[reducible] def machine (classical : Bool) : Machine (ShortStr κ) (Str κ) (Str κ) (Str κ) where
  Work := Unit
  start := mixture (unif (Str κ)).mass fun x => ((⟨Fin.last κ, x⟩, 0), ())
  start_isDensity := isDensity_sum (fun _ _ => Law.mass_nonneg ..) (Law.sum_mass _) fun _ _ => (isState_ket _).isDensity
  queriesClassically := classical
  message _ := .step _ (isInstrument_observe fun _ => none) (.last _ (isInstrument_observe fun z => z.1.2))
  key _ := .last _ (isInstrument_observe fun z => resize κ z.1.1.2)

/-- The strings have `κ + 1` bits, and Alice sends one message. -/
@[reducible] def family : ProtocolFamily where
  size κ := κ + 1
  size_poly := by fun_prop
  protocol κ := ⟨machine (κ + 1) false, machine (κ + 1) true, 1, fun _ => .alice⟩
  queries_le κ := ⟨fun _ => ⟨Nat.le_add_left 1 κ, Nat.zero_le _⟩, fun _ => ⟨Nat.le_add_left 1 κ, Nat.zero_le _⟩⟩
  messages_le κ := Nat.le_add_left 1 κ

/-- The keys are independent and uniform, and the transcript is the image of Alice's. -/
theorem family_prob (f : LengthPreserving) (E : Event (Str (κ + 1)) (Str (κ + 1))) :
    family.prob f κ E = (unif (Str (κ + 1))).ex fun a => (unif (Str (κ + 1))).pr (E [f _ a] a) := by
  classical
  have same (x : Str (κ + 1)) : resize (κ + 1) x = x := Separation.resize_of_le le_rfl x
  have answer (x : Str (κ + 1)) : upTo f (κ + 1) ⟨Fin.last _, x⟩ = f _ x := same _
  have key (x : Str (κ + 1)) : resize (ℓ := Fin.last (κ + 1)) (κ + 1) x = x := same x
  simp only [ProtocolFamily.prob, QuantumProtocol.prob, QuantumProtocol.probFrom, Computation.run, Machine.query,
    Bool.false_eq_true, ite_false, observe_mixture, quantumQuery_mixture, reduceCtorEq, mixture_zero, zero_add,
    trace_mixture, answer, key, ite_true, Finset.sum_ite_eq', Finset.mem_univ, List.nil_append]
  rw [Finset.sum_comm, Law.ex_eq_sum_mass]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (f _ a) (fun m _ other => by simp [other.symm]) (by simp)]
  simp [Law.pr_eq _ (E _ a), Law.ex_eq_sum_mass, Finset.mul_sum]

/-- The reduction presents its challenge to the adversary as Alice's message, and returns the answer. -/
@[reducible] def reduction : family.Reduction where
  size ℓ := ℓ + 1
  size_poly := by fun_prop
  algorithm ℓ y :=
    let ask := QueryAlgorithm.read (X := family.Question (ℓ + 1)) (.inr ⟨⟨ℓ - 1, by omega⟩, fun _ => resize _ y⟩)
    { ask with output := resize ℓ ∘ ask.output }
  queries_le ℓ _ := Nat.le_add_left 1 ℓ

/-- The reduction inverts at least as often as the adversary guesses the key. -/
theorem le_inverts (f : LengthPreserving) (A : family.Adversary) :
    (family.prob f κ fun t a _ => A κ t = a) ≤ reduction.inverts f A (κ + 1) := by
  rw [family_prob]
  refine Law.ex_mono _ fun x => ?_
  by_cases right : A κ [f _ x] = x
  · refine (Law.pr_le_one ..).trans (Eq.ge ?_)
    refine (QueryAlgorithm.prob_read _ _ fun z => f _ (resize (κ + 1) z) = f _ x).trans (ite_eq_left ?_)
    show f _ (resize (κ + 1) (resize (κ + 2) (A κ [resize (κ + 1) (f _ x)]))) = f _ x
    rw [Separation.resize_resize (Nat.le_succ _), Separation.resize_of_le le_rfl]
    exact congrArg _ right
  · exact (Law.pr_eq_zero _ fun _ => right).trans_le (QueryAlgorithm.prob_nonneg ..)

end Announce

open Filter Cryptography Announce

/-- Without the gap between `c` and `c'`, there is a black-box construction with a classical party. Its reduction
has work to do, since for some functions the key can be guessed. -/
theorem exists_isBlackBox : ∃ (P : ProtocolFamily) (R : P.Reduction), (∀ κ, (P.protocol κ).HasClassicalParty) ∧
    IsBlackBox (fun κ => 1 / 2 ^ (κ + 1)) (fun _ => 1 / 2) P R ∧
    ∃ (f : LengthPreserving) (A : P.Adversary), ∀ κ, (P.prob f κ fun t a _ => A κ t = a) = 1 := by
  refine ⟨family, reduction, fun _ => .inr rfl, ⟨fun f κ => ?_, fun f A wins small => ?_⟩,
    fun _ x => x, fun _ t => t.headD 0, fun κ => ?_⟩
  · rw [family_prob]
    exact Law.const_le_ex _ fun a => by rw [Law.pr_congr _ fun _ => eq_comm, pr_unif_eq]; simp
  · have fails : Tendsto (fun κ => reduction.inverts f A (κ + 1)) atTop (nhds 0) :=
      (tendsto_add_atTop_iff_nat 1).2 (by simpa using small 0)
    obtain ⟨κ, often, rarely⟩ := (wins.and_eventually (fails.eventually_lt_const one_half_pos)).exists
    exact (often.trans (le_inverts κ f A)).not_gt rarely
  · rw [family_prob]
    simp

end OneQuantumParty
