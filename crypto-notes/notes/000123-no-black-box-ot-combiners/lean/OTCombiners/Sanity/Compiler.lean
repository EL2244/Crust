import OTCombiners.Sanity.Interpreter
import Shared.Complexity.Circuit.Bridge
import Shared.Complexity.PolyTime.Circuit.Netlist
/-!
# Every reduction is a family of circuits

The circuit keeps the advice, the view and the answers so far on `N` wires. In each round it computes the next question,
reads the answer with one oracle gate for each bit, and records it.
-/
noncomputable section
namespace OTCombiners
open Complexity Shared

variable {α β γ Q : Type} [Coded α] [Coded β] [Coded γ] [Coded Q]

namespace Compiler
variable {N : ℕ} {x : Tape N} {a : α}

/-- The wires `x` begin with the code of `a`. -/
def Holds (x : Tape N) (a : α) : Prop := encode a <+: List.ofFn x

theorem holds_of_agree (short : codeLength a ≤ N) (h : ∀ i : Fin N, i < codeLength a → x i = (encode a).getD i false) :
    Holds x a :=
  List.prefix_iff_getElem.2 ⟨by rwa [List.length_ofFn], fun i hi => by
    rw [List.getElem_ofFn, h _ hi, List.getD_eq_getElem _ _ hi]⟩

theorem holds_fit (short : codeLength a ≤ N) : Holds (fit (encode a) : Tape N) a := holds_of_agree short fun _ _ => rfl

theorem Holds.read (h : Holds x a) : ofPrefix α (List.ofFn x) = some a := by
  obtain ⟨rest, e⟩ := h
  rw [← e, ofPrefix_append]

theorem Holds.bit {b : Bool} (h : Holds x b) (pos : 0 < N) : x ⟨0, pos⟩ = b := by
  have first := List.IsPrefix.getElem h (codeLength_pos b)
  rw [List.getElem_ofFn] at first
  cases b <;> exact first.symm

/-- A polynomial-time function of two arguments can be applied to the outputs of two circuits. -/
theorem exists_circuits (f : α → β → γ) (fast : PolyTime fun x : α × β => f x.1 x.2) (hα : PolyTime (ofPrefix α))
    (hβ : PolyTime (ofPrefix β)) : ∃ c, PolyBounded c ∧ ∀ N, ∃ F : Tape N → Tape N → Tape N,
      (∀ {x y a b}, Holds x a → Holds y b → codeLength (f a b) ≤ N → Holds (F x y) (f a b)) ∧
      ∀ {G k n s t} {X Y : Tape n → Tape N}, MapInSize (.oracle G k) X s → MapInSize (.oracle G k) Y t →
        MapInSize (.oracle G k) (fun z => F (X z) (Y z)) (s + t + c N) := by
  obtain ⟨g, _, run⟩ : ∃ g : Bitstring × Bitstring → Bitstring, PolyTime g ∧
      ∀ {x y a b}, ofPrefix α x = some a → ofPrefix β y = some b → g (x, y) = encode (f a b) :=
    ⟨fun x => (ofPrefix α x.1).elim [] fun a => (ofPrefix β x.2).elim [] fun b => encode (f a b), by polytime,
      fun hx hy => by simp [hx, hy]⟩
  let F (N : ℕ) (z : Fin N ⊕ Fin N → Bool) : Tape N :=
    fit (g (List.ofFn fun i => z (.inl i), List.ofFn fun i => z (.inr i)))
  obtain ⟨c, small⟩ := PolyTime.hasCirc (f := F) (by dsimp only [F]; polytime)
  refine ⟨poly c, ⟨c, fun _ => le_rfl⟩, fun N => ⟨fun x y => F N (Sum.elim x y), fun hx hy short => ?_, fun hX hY =>
    ((hasCirc_iff_mapInSize.1 (small N)).mono_gates fun _ => Or.inl).comp (hX.sumElim hY)⟩⟩
  simpa only [F, Sum.elim_inl, Sum.elim_inr, run hx.read hy.read] using holds_fit short

/-- The advice, the view and the answers so far. -/
abbrev State := (Bitstring × View) × List Bitstring

/-- **One round:** ask a question that depends on the state, and record the answer. -/
theorem exists_round (O : Q → Bitstring) {ask : State → Q} {record : State → Bitstring → State} (fast : PolyTime ask)
    (fast' : PolyTime fun x : State × Bitstring => record x.1 x.2) :
    ∃ c, PolyBounded c ∧ ∀ N, ∃ F : Tape N → Tape N,
      (∀ {x σ}, Holds x σ → codeLength (ask σ) + 2 * codeLength (O (ask σ)) ≤ N →
        codeLength (record σ (O (ask σ))) ≤ N → Holds (F x) (record σ (O (ask σ)))) ∧
      ∀ k ≥ N, MapInSize (.oracle (asGate O) k) F (c N) := by
  obtain ⟨c, _, questions⟩ := exists_circuits (fun σ (i : ℕ) => (ask σ, i)) (by polytime) (by polytime) (by polytime)
  obtain ⟨d, _, records⟩ := exists_circuits record fast' (by polytime) (by polytime)
  refine ⟨fun N => N * (c N + 1) + d N, by fun_prop, fun N => ?_⟩
  obtain ⟨Ask, asks, smallAsk⟩ := questions N
  obtain ⟨Record, records, smallRecord⟩ := records N
  let answer (x : Tape N) (i : Fin N) := asGate O (List.ofFn (Ask x (fit (encode i.1))))
  refine ⟨fun x => Record x (answer x), fun {x σ} h short => records h (holds_of_agree (by omega) fun i hi => ?_),
    fun k wide => ?_⟩
  · have question := asks h (holds_fit (a := i.1) (by rw [codeLength_nat]; omega))
      (by rw [codeLength_pair, codeLength_nat]; omega)
    simp only [answer, asGate, question.read, Option.elim]
  · have wires : MapInSize (.oracle (asGate O) k) (fun x : Tape N => x) 0 := .wiring .inl
    have gate : InSize (.oracle (asGate O) k) (fun x : Tape N => asGate O (List.ofFn x)) 1 :=
      (InSizeDepth.gate (g := ⟨N, fun x => asGate O (List.ofFn x)⟩) (Or.inr ⟨wide, fun _ => rfl⟩)).size
    have bit (i : Fin N) := gate.comp (smallAsk wires (.wiring (s := 0) fun j : Fin N => .inr (fit (encode i.1) j)))
    exact (smallRecord wires (.pi (F := answer) bit)).mono (by simp)

/-- **All rounds.** The algorithm asks at most `t` questions, and the answers have length at most `A`. After its last
question the circuit asks `q₀` and ignores the answer. -/
theorem exists_rounds (O : Q → Bitstring) (q₀ : Q) {M : OracleAlgorithm (Bitstring × View) Q Bitstring Bool}
    (fast : M.IsPolyTime) : ∃ c, PolyBounded c ∧ ∀ N t, ∃ F : Tape N → Tape N,
      (∀ {x input A}, Holds x ((input, []) : State) → Within M input t → codeLength q₀ ≤ t →
        (∀ q, codeLength q ≤ t → codeLength (O q) ≤ A) → codeLength input + (t + 2) * (A + 1) ≤ N →
        Holds (F x) (input, M.answers O input (M.rounds input))) ∧
      ∀ k ≥ N, MapInSize (.oracle (asGate O) k) F (t * c N) := by
  obtain ⟨_, _, -, -⟩ := fast
  obtain ⟨c, hc, round⟩ := exists_round O (ask := fun σ => if σ.2.length < M.rounds σ.1 then M.query σ.1 σ.2 else q₀)
    (record := fun σ a => (σ.1, if σ.2.length < M.rounds σ.1 then σ.2 ++ [a] else σ.2)) (by polytime) (by polytime)
  refine ⟨c, hc, fun N t => ?_⟩
  obtain ⟨F, step, small⟩ := round N
  refine ⟨F^[t], fun {x input A} start within spare answer wide => ?_, fun k wide => ?_⟩
  · have short (i) (hi : i ≤ M.rounds input) : codeLength (input, M.answers O input i) ≤ N := by
      have each : ∀ a ∈ M.answers O input i, codeLength a ≤ A := by
        induction i with
        | zero => simp [OracleAlgorithm.answers]
        | succ i ih =>
          exact List.forall_mem_append.2 ⟨ih (by omega), by simpa using answer _ (within.short_query O hi)⟩
      have := codeLength_list_le ((M.length_answers O input i).trans_le (hi.trans within.few)) each
      rw [codeLength_pair]
      linarith
    have room {q} (h : codeLength q ≤ t) : codeLength q + 2 * codeLength (O q) ≤ N := by
      linarith [answer q h, Nat.zero_le (t * A)]
    suffices ∀ i, Holds (F^[i] x) (input, M.answers O input (min i (M.rounds input))) by
      simpa only [min_eq_right within.few] using this t
    intro i
    induction i with
    | zero => simpa [OracleAlgorithm.answers] using start
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      have next := step ih
      obtain early | late := Nat.lt_or_ge i (M.rounds input)
      · simp only [min_eq_left early.le, M.length_answers, ite_eq_left early] at next
        rw [min_eq_left early]
        exact next (room (within.short_query O early)) (short _ early)
      · simp only [min_eq_right late, M.length_answers, lt_irrefl, ite_false] at next
        rw [min_eq_right (by omega)]
        exact next (room spare) (short _ le_rfl)
  · induction t with
    | zero => exact .wiring .inl
    | succ t ih => exact (ih.comp (small k wide)).mono (by linarith)

end Compiler

open Compiler in
/-- **Every reduction is a family of polynomial-size oracle circuits,** on the views of a protocol, provided that the
answers of the oracle have polynomial length. -/
theorem exists_circuits_of_reduction [Nonempty Q] (R : Reduction Q) {s : Shape} (hs : s.IsPolyTime) {O : Q → Bitstring}
    {A : ℕ → ℕ} (hA : PolyBounded A) (answers : ∀ n q, codeLength q ≤ n → codeLength (O q) ≤ A n) :
    ∃ size, PolyBounded size ∧ ∀ κ, ∃ D : Tape (size κ) → Bool, InSize (.oracle (asGate O) (size κ)) D (size κ) ∧
      ∀ v, s.Allows κ v → D (fit (encode v)) = R.run O v := by
  obtain ⟨q₀⟩ := ‹Nonempty Q›
  have := R.short
  have := R.fast.output
  obtain ⟨L, _, views⟩ := hs.short_views
  obtain ⟨u, hu, within⟩ := exists_within_advice R.fast hs R.short
  obtain ⟨c₁, _, first⟩ := exists_circuits (fun advice v => (((advice, v), []) : Compiler.State))
    (by polytime) (by polytime) (by polytime)
  obtain ⟨c₂, _, middle⟩ := exists_rounds O q₀ R.fast
  obtain ⟨c₃, _, last⟩ := exists_circuits (fun σ _ : Compiler.State => R.algorithm.output σ.1 σ.2)
    (by polytime) (by polytime) (by polytime)
  obtain ⟨t, ht, many⟩ : ∃ t, PolyBounded t ∧ ∀ κ, u κ ≤ t κ ∧ codeLength q₀ ≤ t κ :=
    ⟨_, hu.max (.const (codeLength q₀)), fun _ => ⟨le_max_left _ _, le_max_right _ _⟩⟩
  obtain ⟨N, _, wide⟩ : ∃ N, PolyBounded N ∧
      ∀ κ, (R.advice κ).length * 4 + L κ + (t κ + 2) * (A (t κ) + 1) + 4 = N κ := ⟨_, by fun_prop, fun _ => rfl⟩
  obtain ⟨size, small, large⟩ : ∃ size, PolyBounded size ∧
      ∀ κ, N κ + c₁ (N κ) + t κ * c₂ (N κ) + c₃ (N κ) = size κ := ⟨_, by fun_prop, fun _ => rfl⟩
  refine ⟨size, small, fun κ => ?_⟩
  specialize wide κ
  specialize large κ
  obtain ⟨First, starts, smallFirst⟩ := first (N κ)
  obtain ⟨Middle, runs, smallMiddle⟩ := middle (N κ) (t κ)
  obtain ⟨Last, outputs, smallLast⟩ := last (N κ)
  have le : N κ ≤ size κ := by omega
  let final (z : Tape (size κ)) := Middle (First (fit (encode (R.advice κ))) fun i => z (i.castLE le))
  refine ⟨fun z => Last (final z) (final z) ⟨0, by omega⟩, ?_, fun v hv => ?_⟩
  · have run := (smallMiddle _ le).comp (smallFirst (.wiring (s := 0) fun i => .inr (fit (encode (R.advice κ)) i))
      (.wiring (s := 0) fun i => .inl (i.castLE le)))
    exact (((smallLast (.wiring (s := 0) .inl) (.wiring (s := 0) .inl)).comp run).apply _).mono (by omega)
  · have view := views κ v hv
    have advice := codeLength_bitstring_le (l := R.advice κ) le_rfl
    have nil : codeLength ([] : List Bitstring) = 1 := rfl
    have bit (b : Bool) : codeLength b ≤ 3 := by cases b <;> decide
    have done : Holds (final (fit (encode v))) _ :=
      runs (starts (holds_fit (a := R.advice κ) (by omega)) (holds_fit (a := v) (by omega))
        (by simp only [codeLength_pair]; omega)) ((within κ _ v le_rfl hv).mono (many κ).1) (many κ).2 (answers _)
        (by rw [codeLength_pair]; omega)
    rw [Reduction.run, hv.parameter]
    exact (outputs done done ((bit _).trans (by omega))).bit _

end OTCombiners
