import QuantumIdealCipher.Equivalence.PrivateCipher
import QuantumIdealCipher.Equivalence.Evaluating
import Shared.Probability.Part

/-! # Simulators that need nothing but private randomness

If the primitive can be computed, with exactly the right distribution, from the ideal object and an independent ideal
cipher, then the construction is indifferentiable. No amplitudes occur in this criterion. -/

noncomputable section
namespace QuantumIdealCipher
open Shared.Quantum Complexity Filter
set_option synthInstance.maxSize 1024

/-- Half of the encryption of zero is a random function of the key. -/
theorem ex_idealCipher_half {K : Type} [Finite K] {n : ℕ} (φ : (K → Word n) → ℝ) :
    (idealCipher K (Word n × Word n)).ex (fun E => φ fun k => (E (false, k, 0)).1) = (unif (K → Word n)).ex φ := by
  rw [idealCipher, Law.ex_map]
  refine ex_unif_comp (e := fun (E : K → Equiv.Perm (Word n × Word n)) k => (E k 0).1)
    (law_eq_unif_of_symm fun a b => ?_) φ
  refine ⟨.piCongrRight fun k => .mulLeft (.addRight (a k - b k, 0)), fun E => ?_⟩
  refine funext_iff.trans (.trans (forall_congr' fun k => ?_) funext_iff.symm)
  show (E k 0).1 + (a k - b k) = a k ↔ _
  rw [← eq_sub_iff_add_eq, sub_sub_cancel]

namespace IdealModel
variable {A B : IdealModel}

/-- A construction can serve as a simulator, which remembers nothing. -/
theorem Computed.exists_simulator [A.OnStrings] [B.OnStrings] {simulate : B.Map A} (h : B.Computed A simulate) :
    ∃ S, UniversalSimulator.Generated S ∧ ∀ n f {R : Type} [Fintype R] [DecidableEq R] {O : Op R}, IsUnitary O →
      ∀ D, measuredAcceptance D ((S n).withOracle D.queries f) O =
        measuredAcceptance D (memoryless (standardOracle (simulate n f))) O := by
  obtain ⟨circuit, written, computes⟩ := h
  let S (n) : UniversalSimulator := ⟨fun _ => (circuit n).1.trim (width (A.Query n) + (circuit n).2)⟩
  refine ⟨S, by simp only [UniversalSimulator.Generated, S]; polytime [A.polyTime_width],
    fun n f R _ _ O unitary D => ?_⟩
  have valid := (S n).isValid_withQubits (B.full n) (A.full n) f (circuit n).2
  have valid' := isValid_memoryless (isUnitary_standardOracle (simulate n f))
  rw [(S n).acceptance_eq_withQubits (B.full n) (A.full n) f le_rfl (fun _ _ => Code.below_trim _ _) unitary]
  refine measuredAcceptance_of_actsOn D valid' valid unitary (ι := fun _ _ => false) (fun _ _ _ => rfl)
    (by simp [zeros]) fun j _ => ?_
  refine .of_entries (Function.injective_id.prodMap fun _ _ _ => rfl) (valid.call_isUnitary j) (valid'.call_isUnitary j)
    fun a b => ?_
  refine (congrFun₂ (Code.matrix_trim ..) ..).trans ((congrFun ((computes n f).2 b.1.1 b.1.2) (a.1, _)).trans ?_)
  simp [ket_apply, standardOracle, basisMap_apply]

variable [∀ n, Coded (B.Point n)] [∀ n, Coded (B.Answer n)] [plainB : B.Plain] {build : A.Map B}

/-- The primitive is computed by `simulate` from the ideal object and a private cipher, with the right joint
distribution. -/
theorem StronglyIndifferentiable.of_stateless [A.OnStrings] {κ : ℕ → ℕ} (hκ : PolyTime κ)
    {simulate : (B.withCipher κ).Map A} (computed : (B.withCipher κ).Computed A simulate)
    (exact : ∀ᶠ n in atTop, ∀ φ : _ → _ → ℝ, (A.law n).ex (fun F => φ F (build n F)) =
      (B.law n).ex fun f => (idealCipher (Word (κ n)) (Word n × Word n)).ex fun E => φ (simulate n (Prod.map f E)) f) :
    A.StronglyIndifferentiable B build := by
  have := B.plain_withCipher hκ
  obtain ⟨S, generated, stateless⟩ := computed.exists_simulator
  obtain ⟨T, generatedT, alike⟩ :=
    (B.stronglyIndifferentiable_firstPart hκ).exists_stacked A.full A.polyTime_width generated
  refine .of_alike generatedT (.trans (.of_eq (exact.mono fun n exact D => ?_)) alike)
  rw [real, exact fun F f => measuredAcceptance D (memoryless (standardOracle F)) (standardOracle f), through,
    Law.ex_bind]
  simp only [Law.ex_map, stateless n _ (isUnitary_standardOracle _)]
  rfl

/-- The same for a simulator that makes one query, at `point`, and has one private random word for each input. -/
theorem StronglyIndifferentiable.of_oneQuery [∀ n, Coded (A.Point n)] [∀ n, Coded (A.Answer n)] [plainA : A.Plain]
    [∀ n, Module F2 (A.Answer n)] [∀ n, Module F2 (B.Answer n)] (point : ∀ n, A.Point n → B.Point n)
    (answer : ∀ n, A.Point n → B.Answer n → Word n → A.Answer n)
    (exact : ∀ᶠ n in atTop, ∀ φ : _ → _ → ℝ, (A.law n).ex (fun F => φ F (build n F)) =
      (B.law n).ex fun f => (unif (A.Point n → Word n)).ex fun G => φ (fun x => answer n x (f (point n x)) (G x)) f)
    (hpoint : PTime (ext enc A.Point) fun p => point p.1 p.2 := by model_polytime)
    (hanswer : PTime (ext enc fun n => A.Point n × B.Answer n × Word n × Word n)
      fun p => answer p.1 p.2.1 p.2.2.1 p.2.2.2.1 := by model_polytime) : A.StronglyIndifferentiable B build := by
  -- The input serves as the key of the private cipher.
  obtain ⟨key, hkey, injective⟩ : ∃ key : ∀ n, A.Point n → Word (width (A.Point n)),
      (PTime (ext enc A.Point) fun p => key p.1 p.2) ∧ ∀ n, (key n).Injective := by
    obtain ⟨write, hwrite, write_eq⟩ : ∃ write : ∀ n, A.Point n → List Bool,
        (PTime (ext enc A.Point) fun p => write p.1 p.2) ∧ ∀ n x, write n x = List.ofFn (Layout.bits x) :=
      ⟨_, plainA.point.playout.format.computed, fun _ _ => rfl⟩
    have := plainA.point.playout.width
    refine ⟨fun n x i => if (write n x).getD i false then 1 else 0, by ptime, fun n x y same => ?_⟩
    refine (plainA.point.full n).1 (funext fun i => ?_)
    have bit : ∀ a b : Bool, (if a then 1 else 0 : F2) = (if b then 1 else 0) → a = b := by decide
    simpa [write_eq] using bit _ _ (congrFun same i)
  have hκ := plainA.point.playout.width.polyTime
  have plain := B.plain_withCipher hκ
  have evaluates := (Evaluates.query (A := B.withCipher fun n => width (A.Point n))
    (fun n x => (point n x, false, key n x, 0)) plainA.point.stored).map (fun n x y => answer n x y.1 y.2.1)
    plainA.point.stored plain.answer.stored plainA.answer.stored plain.add plainA.add hanswer
  refine .of_stateless hκ evaluates.computed (exact.mono fun n exact φ => (exact φ).trans (Law.ex_congr _ fun f => ?_))
  let ψ (G : A.Point n → Word n) := φ (fun x => answer n x (f (point n x)) (G x)) f
  exact ((ex_idealCipher_half fun G => ψ (G ∘ key n)).trans (ex_unif_comp (law_restrict (injective n)) ψ)).symm

end IdealModel
end QuantumIdealCipher
