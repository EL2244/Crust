import AnyHardCode.LargeField.Solver.Models
import AnyHardCode.LargeField.Solver.Padding
import Shared.Complexity.Classes.Recognized
import Shared.Cryptography.Spaces

/-! # A solver and an eavesdropper as one circuit

Each step costs the size of the eavesdropper plus a polynomial, and the circuit for graph isomorphism is needed once. Between
the steps, the wires carry the input and the code of the memory. -/

noncomputable section
namespace AnyHardCode.Solver
open Complexity Cryptography

/-- The string whose code is on the wires `v`. -/
def load {m : ℕ} (v : Str m) : Word := (ofPrefix Word (List.ofFn fun i => decide (v i = 1))).getD []

theorem load_codeBits {m : ℕ} {w : Word} (short : codeLength w ≤ m) : load (codeBits m w) = w := by
  have padded : (List.ofFn fun i => decide (codeBits m w i = 1)) =
      encode w ++ List.replicate (m - (encode w).length) false := by
    have : (encode w).length ≤ m := short
    refine List.ext_getElem (by simp; omega) fun i _ _ => ?_
    by_cases hi : i < (encode w).length <;> simp [codeBits, firstBits, List.getElem_append, hi]
  rw [load, padded, ofPrefix_append, Option.getD_some]

/-- The memory and the transcripts of the solver fit on `L` wires. -/
structure IsShort {O : Type} (M : Solver O) (L : ℕ) : Prop where
  step : ∀ w, ∀ r ∈ (M.step w).support, codeLength r.1 ≤ L ∧ codeLength r.2 ≤ L
  memory : ∀ E N, ∀ w ∈ (M.memory E N).support, codeLength w ≤ L

theorem isShort_of_step {O : Type} {M : Solver O} {L : ℕ} (short : ∀ w, ∀ r ∈ (M.step w).support, codeLength r ≤ L) :
    M.IsShort (L + 4) := by
  have parts (w r) (drawn : r ∈ (M.step w).support) : (enc r.1).size + (enc r.2).size + 1 ≤ L :=
    (codeLength_eq r).ge.trans (short w r drawn)
  refine ⟨fun w r drawn => by have := parts w r drawn; simp only [codeLength_eq]; omega, ?_⟩
  rintro E (_ | N) w mem
  · obtain rfl : w = [] := by simpa [Solver.memory] using mem
    exact Nat.succ_pos _
  · obtain ⟨before, -, mem⟩ := Law.mem_support_bind.1 mem
    obtain ⟨r, drawn, mem⟩ := Law.mem_support_bind.1 mem
    obtain ⟨b, -, rfl⟩ := (Law.mem_support_map (μ := E r.2) (f := fun b => decide (b = 1) :: r.1)).1 mem
    have := parts before r drawn
    have : (enc (decide (b = 1))).size ≤ 3 := by cases decide (b = 1) <;> decide
    rw [codeLength_eq, size_enc_cons]
    omega

variable {I J : Type} [Coded I] [Coded J] {O : I → Type} [∀ i, Coded (O i)]

/-- The input of a solver may first be computed from another. -/
theorem IsUniform.comp {M : ∀ i, Solver (O i)} (h : Solver.IsUniform M) (φ : J → I) (hφ : PTime enc φ) :
    Solver.IsUniform fun j => M (φ j) where
  step := ppt_iff.2 (h.step.call hφ.weaken .var)
  graphs := efficient_iff.2 (h.graphs.call hφ.weaken .var)
  finish := efficient_iff.2 (h.finish.call hφ.weaken .var)
  short :=
    let ⟨c, short⟩ := h.short
    (hφ.codeLength.succ.powConst c).pbound.imp fun _ le j w r drawn => (short _ w r drawn).trans (codeLength_eq j ▸ le j)

variable {X : I → Type} [∀ i, Bits (X i)] [∀ i, Coded (X i)] [∀ i, Coded (Idx (X i))] {M : ∀ i, X i → Solver (O i)}
  {L V : I → ℕ} (uniform : Solver.IsUniform fun p : Σ i, X i => M p.1 p.2) (K : CircuitModel) (hX : PSpace enc X)
include uniform hX

/-- A circuit that takes the input of a solver to its memory after `N` steps. -/
theorem IsUniform.exists_circuit_memory (hL : PTime enc L) (short : ∀ i x, (M i x).IsShort (L i)) :
    ∃ s, PBound enc s ∧ ∀ i E S N, K.Runs E S →
      K.HasSize (fun x => ((M i x).memory E N).map fun w => (x, codeBits (L i) w)) ((N + 1) * (S + s i)) := by
  have hstep : PSample (ext (ext enc X) fun _ => Word) fun p => (M p.1.1 p.1.2).step p.2 := ppt_iff.1 uniform.step
  have wires : PSpace enc fun i => X i × Str (L i) := by ptime
  obtain ⟨s₀, h₀, start⟩ := K.exists_size (e := enc) (fun i (x : X i) => .pure (x, codeBits (L i) ([] : Word))) (by polytime)
  obtain ⟨s, hs, step⟩ := K.exists_size_call (e := enc)
    (fun i (v : X i × Str (L i)) => ((M i v.1).step (load v.2)).map fun r => ((v.1, codeBits (L i) r.1), codeBits (L i) r.2))
    (fun i v (b : F2) => (v.1, codeBits (L i) (decide (b = 1) :: load v.2))) (by polytime) (by polytime)
  refine ⟨_, (h₀.add hs).add wires.pbound_len, fun i E S N runs => ?_⟩
  obtain ⟨C, circuit, eve⟩ := runs (L i)
  induction N with
  | zero => exact K.mono (start i) (by omega)
  | succ N ih =>
    refine K.congr (K.mono (K.bind ih (step i circuit)) (by rw [Nat.succ_mul (N + 1)]; omega)) fun x => ?_
    show (((M i x).memory E N).bind fun w => ((M i x).step w).bind fun r =>
        (E r.2).map fun b => (x, codeBits (L i) (decide (b = 1) :: r.1))) = _
    simp only [Law.map_bind]
    refine Law.bind_congr_support _ fun w mem => ?_
    rw [load_codeBits ((short i x).memory E N w mem)]
    refine Law.bind_congr_support _ fun r drawn => ?_
    rw [load_codeBits ((short i x).step w r drawn).1, eve _ ((short i x).step w r drawn).2]

variable [∀ i, Bits (O i)] [∀ i, Coded (Idx (O i))] (hO : PSpace enc O) (hV : PTime enc V) (few : ∀ i x, (M i x).vertices ≤ V i)
include hO hV few

/-- A circuit that writes down the two graphs, has them matched by another circuit, and finishes. -/
theorem IsUniform.exists_circuit_finish (hL : PTime enc L) :
    ∃ s, PBound enc s ∧ ∀ i G, IsoCircuit (V i) G → ∃ iso : IsoFinder, K.HasSize (fun v : X i × Str (L i) =>
      .pure ((M i v.1).finish (load v.2) (iso.find.uncurry ((M i v.1).graphs (load v.2))))) (G + s i) := by
  have graphs : PTime (ext enc fun i => X i × Str (L i)) fun p => (M p.1 p.2.1).graphs (load p.2.2) :=
    uniform.graphs.call (n := fun p : Σ i, X i × Str (L i) => ⟨p.1, p.2.1⟩) (by polytime) (by polytime)
  have vertices : PTime (ext enc X) fun p => (M p.1 p.2).vertices :=
    ColoredGraph.ptime_vertices (uniform.graphs.call .self (.const [])).fst
  have question := (ColoredGraph.pspace hV).prod (ColoredGraph.pspace hV)
  have answer := ColoredGraph.pspace_perm hV
  obtain ⟨s, hs, call⟩ := K.exists_size_call (hR := answer)
    (fun i (v : X i × Str (L i)) =>
      .pure (v, ((M i v.1).graphs (load v.2)).1.pad (few i v.1), ((M i v.1).graphs (load v.2)).2.pad (few i v.1)))
    (fun i v σ => (M i v.1).finish (load v.2) (ColoredGraph.unpad (few i v.1) σ)) (by ptime)
    (uniform.finish.call₂ (n := fun p : Σ i, (X i × _) × _ => ⟨p.1, p.2.1.1⟩) (by polytime) (by polytime) (by ptime))
  refine ⟨_, (hs.add question.pbound_len).add answer.pbound_len, fun i G ⟨iso, circuit⟩ => ⟨iso.padded (V i), ?_⟩⟩
  exact K.congr (K.mono (call i (K.classical (.pure (g := iso.find.uncurry) circuit))) (by omega)) fun v =>
    congrArg (fun π => Law.pure ((M i v.1).finish (load v.2) π)) (dite_eq_left (few i v.1))

/-- **A whole run as one circuit,** with the solver's input `x` on the wires. -/
theorem IsUniform.exists_circuit : ∃ s, PBound enc s ∧ ∀ i E S G N, K.Runs E S → IsoCircuit (V i) G → ∃ iso,
    K.HasSize (fun x => (M i x).run E iso N) ((N + 1) * (S + s i) + G) := by
  obtain ⟨L, hL, short⟩ : ∃ L, PTime enc L ∧ ∀ i x, (M i x).IsShort (L i) := by
    obtain ⟨c, short⟩ := uniform.short
    obtain ⟨b, hb, le⟩ := PBound.exists_forall_le (e := enc) (PTime.self.codeLength.succ.powConst c).pbound hX.toBounded
    obtain ⟨L, hL, le'⟩ := hb.exists_ptime
    exact ⟨_, hL.addNat (.const 4), fun i x =>
      isShort_of_step fun w r drawn => ((short ⟨i, x⟩ w r drawn).trans (le ⟨i, x⟩)).trans (le' i)⟩
  obtain ⟨s, hs, steps⟩ := uniform.exists_circuit_memory K hX hL short
  obtain ⟨s', hs', ending⟩ := uniform.exists_circuit_finish K hX hO hV few hL
  have wires : PSpace enc fun i => X i × Str (L i) := by ptime
  refine ⟨_, (hs.add hs').add wires.pbound_len, fun i E S G N runs graph =>
    (ending i G graph).imp fun iso last => K.congr (K.mono (K.bind (steps i E S N runs) last) (by nlinarith)) fun x => ?_⟩
  rw [Law.map_bind, Law.bind_pure_comp]
  refine Law.map_congr_support _ fun w mem => ?_
  rw [load_codeBits ((short i x).memory E N w mem)]
  rfl

end AnyHardCode.Solver
