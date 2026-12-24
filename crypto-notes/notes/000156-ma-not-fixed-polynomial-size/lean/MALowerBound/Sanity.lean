import MALowerBound.Statements
import MALowerBound.Background.Padding
import MALowerBound.Census.Learner
import MALowerBound.OracleSpace.Simulation
import Shared.Complexity.Circuit.PPoly
import Shared.Algebra.MvPolynomial.Multilinear
import Shared.Quantum.Vectors

/-!
# Tests of the definitions

A lower bound for a class says nothing if the class has been made too large by mistake, and the statement on
algebrization says nothing if there are no low-degree extensions.

Some tests stand beside the notions that they concern. The fields exist (`BinaryFields.nonempty`). With the empty oracle
the classes are the ordinary ones (`NPWith_empty`, `MAWith_empty`, `SIZEWith_empty`, `PPolyWith_empty`,
`PSPACEWith_empty`). An oracle machine can make full use of its oracle (`NPWith_subset_PSPACEWith`). The shared library
has P ⊆ P/poly (`P_subset_PPoly`), and puts MA and AM in NP/poly and in PSPACE (`MA_subset_AM`,
`AM_subset_withAdvice_NP`, `AM_subset_PSPACE`).
-/

namespace MALowerBound

open Complexity

/-- However it is written down, `𝔽 κ` is the Galois field with `2 ^ (κ + 1)` elements. -/
theorem BinaryFields.nonempty_ringEquiv (𝔽 : BinaryFields) (κ : ℕ) : Nonempty (𝔽 κ ≃+* GaloisField 2 (κ + 1)) :=
  let _ := ZMod.algebra (𝔽 κ) 2
  ⟨(GaloisField.algEquivGaloisFieldOfFintype 2 (κ + 1) (𝔽.card_eq κ)).toRingEquiv⟩

/-- Every oracle has a low-degree extension, the multilinear one. -/
theorem LowDegreeExtension.nonempty (𝔽 : BinaryFields) (A : Lang) : Nonempty (LowDegreeExtension 𝔽 A) := by
  classical
  exact ⟨fun _ _ => MvPolynomial.multilinearExtension fun x => if List.ofFn x ∈ A then 1 else 0,
    fun _ _ _ => MvPolynomial.eval_cubePoint_multilinearExtension ..,
    1, fun _ _ => MvPolynomial.isMultilinear_multilinearExtension _⟩

/-- A circuit can ask its oracle about the whole input. -/
theorem mem_SIZEWith_self (A : Lang) : A ∈ SIZEWith A fun n => n :=
  (Filter.eventually_ge_atTop 1).mono fun n pos =>
    (InSizeDepth.gate (B := gatesWith A n) (g := ⟨n, atLength A n⟩) (.inr ⟨le_rfl, fun _ => rfl⟩)).size.mono pos

/-- With the empty oracle and the zero polynomials, the second part of Proposition 11.1 is Theorem 1.1. -/
theorem Algebrization.lowerBoundForMA (h : Algebrization) : LowerBoundForMA := fun k => by
  obtain ⟨𝔽⟩ := BinaryFields.nonempty
  let Ã : LowDegreeExtension 𝔽 ∅ := ⟨fun _ _ => 0, by simp, 0, by simp⟩
  have empty : Ã.oracle = ∅ := by simp [Ã, LowDegreeExtension.oracle, language]
  simpa [empty, MAWith_empty, SIZEWith_empty] using (h k 𝔽 ∅ Ã).2

/-- MA is Merlin–Arthur polynomial time. -/
theorem mem_MA_iff_MATIME {L : Lang} : L ∈ MA ↔ ∃ a : ℕ, L ∈ MATIME fun n => n ^ a := by
  refine ⟨fun hL => ?_, fun ⟨a, M, V, b, c, h⟩ => ?_⟩
  · -- `L` is the padded version of a language that ignores the padding.
    obtain ⟨V⟩ := mem_MA_iff.1 hL
    let unpad (y : List Bool) := ((ofPrefix (List Bool × ℕ) y).getD ([], 0)).1
    have fast : PolyTime unpad := by simp only [unpad]; polytime
    obtain ⟨c, time⟩ := padded_mem_MATIME (U := {y | unpad y ∈ L}) <| mem_MA_iff.2
      ⟨fun y => V.Accepts (unpad y), fun y => V.length (unpad y), pIn_P.2 (by polytime), by polytime,
        fun _ => V.complete _, fun _ => V.sound _⟩
    exact ⟨c * 1, by simpa [padded, unpad] using time 1 le_rfl⟩
  let Accepts (x w r : List Bool) :=
    w.length ≤ poly b x.length ∧ M.Outputs (encode (x, w, r)) [true] (c * x.length ^ a + c)
  refine mem_MA_iff.2 ⟨Accepts, fun x => poly b x.length, ?_, by polytime, fun x hx => ?_, fun x hx w => ?_⟩
  · exact pIn_P.2 (.and (by ptime) (M.pdec_outputs (by ptime) (by ptime) (by ptime)))
  · obtain ⟨w, short, likely⟩ := (h x).2.2.1 hx
    exact ⟨w, short, likely.trans (coinProb_mono fun r hr yes => ⟨short, yes ▸ (h x).2.1 w r short hr⟩)⟩
  by_cases short : w.length ≤ poly b x.length
  · exact le_trans (coinProb_mono fun r hr yes => by simpa using ((h x).2.1 w r short hr).unique yes.2)
      ((h x).2.2.2 hx w short)
  · exact (coinProb_eq_zero fun _ yes => short yes.1).trans_le (by norm_num)

/-- The language of Corollary 10.1 is in NP. -/
theorem NTIME_pow_subset_NP (a : ℕ) : (NTIME fun n => n ^ a) ⊆ NP := by
  rintro L ⟨M, c, h⟩
  refine Robust.mem <| (PIn.exists_length_le (C := P) (b := fun x => c * x.length ^ a + c)
    (q := fun x w => M.Outputs (encode (x, w)) [true] (c * x.length ^ a + c)) (by ptime)
    (pIn_P.2 (M.pdec_outputs (by ptime) (by ptime) (by ptime)))).congr fun x => h x

open Classical in
/-- ZPP with nonadaptive queries to NP lies in NP with an oracle for NP. -/
theorem ZPPParallelNP_subset : ZPPParallelNP ⊆ withWitness (PWith NP) := by
  rintro L ⟨answer, c, ⟨O, hO, queries, output, fast_queries, fast_output, computes⟩, h⟩
  have answers : PTimeWith O (ext enc fun _ : List Bool => List Bool) fun p =>
      (queries (p.1, p.2)).map (decide <| · ∈ O) :=
    OTime.map (by polytime) (OTime.ask (O := fun _ q => decide (q ∈ O)) .var)
  have test := answers.test (fun p l => p.2.length = poly c p.1.length ∧ output ((p.1, p.2), l) = some true)
    (by polytime)
  have stronger : PWith {O} ⊆ PWith NP := fun _ ⟨_, eq, reduces⟩ => ⟨O, hO, eq ▸ reduces⟩
  refine Robust.mem <| (PIn.exists_length_le (b := fun x => poly c x.length)
    (q := fun x r => r.length = poly c x.length ∧ answer (x, r) = some true) (by ptime)
    ((test.mono stronger).congr fun _ => by rw [computes])).congr fun x => ?_
  refine ⟨fun hx => ?_, fun ⟨r, _, hr, yes⟩ => ((h x).1 r _ hr yes).1 rfl⟩
  obtain ⟨r, hr, answered⟩ := exists_not_of_coinProb_lt (m := poly c x.length) (F := fun r => answer (x, r) = none)
    (by linarith [coinProb_not.symm.trans_ge (h x).2])
  obtain ⟨b, eq⟩ := Option.ne_none_iff_exists'.1 answered
  exact ⟨r, hr.le, hr, ((h x).1 r b hr eq).2 hx ▸ eq⟩

open Shared.Quantum in
/-- A verifier that takes no qubits from Merlin is an algorithm of the shared library's BQP. -/
theorem BQP_subset_QMA : BQP ⊆ QMA := by
  rintro L ⟨V, fast, yes, no⟩
  have start {n : ℕ} : normSq (zeros : Ket (Fin n → Bool)) = 1 := isState_ket _
  refine ⟨V, fun _ => 0, fast, by polytime, fun x => ⟨fun hx => ⟨zeros, ⟨start, fun z ne i _ => ?_⟩, yes x hx⟩, ?_⟩⟩
  · obtain rfl : z = fun _ => false := by simpa [zeros, ket_apply] using ne
    rfl
  rintro hx ψ ⟨unit, blank⟩
  obtain ⟨a, rfl⟩ : ∃ a : ℂ, ψ = a • zeros := ⟨ψ fun _ => false, funext fun z => by
    by_cases eq : z = fun _ => false
    · simp [zeros, ket_apply, eq]
    · simpa [zeros, ket_apply, eq] using not_not.1 fun ne => eq (funext fun i => blank z ne i (Nat.zero_le _))⟩
  have phase : ‖a‖ ^ 2 = 1 := by rwa [IsState, normSq_smul, start, mul_one] at unit
  simp only [Matrix.mulVec_smul, outcomeProb_smul, phase, one_mul]
  exact no x hx

instance : Countable TuringMachine := by
  have : Countable Move := Function.Injective.countable (f := Move.offset) <| by
    rintro (_ | _ | _) (_ | _ | _) <;> simp [Move.offset]
  have (s t : ℕ) : Countable (TuringMachine.Action s t) :=
    Function.Injective.countable (f := fun a => (a.next, a.inputMove, a.write, a.move, a.print)) <| by
      rintro ⟨⟩ ⟨⟩ ⟨⟩
      rfl
  refine Function.Injective.countable (f := fun M => (⟨M.states, M.tapes, M.start, M.action⟩ :
    Σ s t, Fin s × (Fin s → Option Bool → (Fin t → Option Bool) → TuringMachine.Action s t))) ?_
  rintro ⟨⟩ ⟨⟩ ⟨⟩
  rfl

/-- A machine computes only one function. -/
theorem countable_polyTime (α β : Type) [Coded α] [Coded β] : {f : α → β | PolyTime f}.Countable := by
  choose machine c computes using fun f : {f : α → β | PolyTime f} => f.2
  exact Function.Injective.countable (f := machine) fun f g same => Subtype.ext <| funext fun a =>
    encode_injective ((computes f a).unique (same ▸ computes g a))

open Shared.Quantum in
/-- QMA is countable. So its verifiers have no advice: one bit for each length would give uncountably many languages. -/
theorem countable_QMA : QMA.Countable := by
  choose V m fast fast_m decides using fun L : QMA => L.2
  have := (countable_polyTime (List Bool) ℕ).to_subtype
  have := (countable_polyTime (List Bool) (List ((ℕ ⊕ Empty) × List ℕ))).to_subtype
  have := (countable_polyTime (List Bool × List Bool) Bool).to_subtype
  refine Function.Injective.countable (f := fun L => (Subtype.mk (p := (· ∈ {f | PolyTime f})) _ (fast L).qubits,
    Subtype.mk (p := (· ∈ {f | PolyTime f})) _ (fast L).code,
    Subtype.mk (p := (· ∈ {f | PolyTime f})) _ (fast L).output,
    Subtype.mk (p := (· ∈ {f | PolyTime f})) _ (fast_m L))) fun L L' same => ?_
  simp only [Prod.mk.injEq, Subtype.mk.injEq] at same
  obtain ⟨qubits, code, output, witness⟩ := same
  have verifier : V L = V L' := by
    have ext (P P' : QProgram Empty (List Bool) fun _ => Bool) (qubits : P.qubits = P'.qubits) (code : P.code = P'.code)
        (output : P.output = P'.output) : P = P' := by cases P; cases P'; simp_all
    exact ext _ _ qubits code (funext₂ fun a z => congrFun output (a, z))
  refine Subtype.ext (Set.ext fun x => ?_)
  have first := decides L x
  have second := decides L' x
  rw [verifier, witness] at first
  -- A witness that is accepted with probability `2 / 3` is not accepted with probability at most `1 / 3`.
  constructor <;> intro yes <;> by_contra no
  · obtain ⟨ψ, valid, likely⟩ := first.1 yes
    linarith [second.2 no ψ valid]
  · obtain ⟨ψ, valid, likely⟩ := second.1 yes
    linarith [first.2 no ψ valid]

end MALowerBound
