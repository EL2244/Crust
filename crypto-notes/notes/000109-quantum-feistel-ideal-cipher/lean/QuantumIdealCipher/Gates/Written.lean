import QuantumIdealCipher.Gates.Bennett
import QuantumIdealCipher.Gates.Formats

/-! # Circuits that are written in polynomial time

Such circuits can be run one after the other, chosen by a condition, and repeated in a loop. The main result is
`Written.recode`: one of them changes data from any format to any other. Polynomial-time maps have Boolean circuits that
are written in polynomial time, and Bennett's method makes a reversible circuit out of the two for the two directions.
-/

noncomputable section
namespace QuantumIdealCipher
open Matrix Shared.Quantum Complexity

/-- On at least `size` qubits, and with the gate `O f` for its queries, the circuit applies `U f` to data in the given
formats. -/
structure Code.Applies {F Z Z' : Type} [Fintype Z'] (code : Code) (size : ℕ) (O : F → QGate) (quantum : Prop)
    (inp : Z → List Bool) (out : Z' → List Bool) (U : F → Matrix Z' Z ℂ) (queries : ℕ) : Prop where
  queries_eq : code.queries = queries
  /-- There are no T gates, and there are Hadamard gates only if `quantum` holds. -/
  gates : ∀ g ∈ code, ∀ i, g.1 = some i → i.val < 3 ∨ i = 3 ∧ quantum
  carries : ∀ f, ∀ N ≥ size, code.Carries (O f) N inp out (U f)

theorem Code.Applies.append {F Z Z' Z'' : Type} [Fintype Z'] [Fintype Z''] {code code' : Code} {size size' q q' : ℕ}
    {O : F → QGate} {quantum : Prop} {inp : Z → List Bool} {mid : Z' → List Bool} {out : Z'' → List Bool} {U U'}
    (h : code.Applies size O quantum inp mid U q) (h' : code'.Applies size' O quantum mid out U' q') :
    (code ++ code').Applies (size + size') O quantum inp out (fun f => U' f * U f) (q + q') where
  queries_eq := by rw [queries_append, h.queries_eq, h'.queries_eq]
  gates := List.forall_mem_append.2 ⟨h.gates, h'.gates⟩
  carries f N room := (h.carries f N (by omega)).append (h'.carries f N (by omega))

theorem Code.Applies.uses {F Z Z' : Type} [Fintype Z'] {code : Code} {size q : ℕ} {O : F → QGate} {quantum : Prop}
    {inp : Z → List Bool} {out : Z' → List Bool} {U} (h : code.Applies size O quantum inp out U q) : code.Uses 4 :=
  fun g hg i hi => (h.gates g hg i hi).elim (·.trans (by decide)) fun three => three.1 ▸ by decide

variable {α : Type} {e : α → Complexity.Tree} {F Z Z' Z'' Y Y' ι : α → Type} [∀ a, Fintype (Z' a)]
  [∀ a, Fintype (Z'' a)]

/-- A circuit that is written in polynomial time, and has polynomially many qubits, applies `U a f` to data in the given
formats. -/
def Written (e : α → Complexity.Tree) (O : ∀ a, F a → QGate) (quantum : Prop) (inp : ∀ a, Z a → List Bool)
    (out : ∀ a, Z' a → List Bool) (U : ∀ a, F a → Matrix (Z' a) (Z a) ℂ) (queries : α → ℕ) : Prop :=
  ∃ (code : α → Code) (size : α → ℕ), PTime e code ∧ PTime e size ∧
    ∀ a, (code a).Applies (size a) (O a) quantum (inp a) (out a) (U a) (queries a)

/-! ## Bennett's circuit is written in polynomial time -/

@[ptime] theorem ptime_ofFlips {l : α → List Flip} (h : PTime e l) : PTime e fun a => Code.ofFlips (l a) := by
  unfold Code.ofFlips Flip.gate
  ptime

theorem ptime_addValue {w s src dst : α → ℕ} {C : ∀ a, Gates (Fin (w a)) (Fin (w a)) (s a)} (hw : PTime e w)
    (hs : PTime e s) (hC : PTime e C) (hsrc : PTime e src) (hdst : PTime e dst) :
    PTime e fun a => Bennett.addValue (C a) (src a) (dst a) := by
  have wire : PTime (ext (ext e fun _ => ℕ) fun p => Bennett.Wire (w p.1) (s p.1))
      fun p => Bennett.wire (src p.1.1) p.1.2 p.2 := by
    unfold Bennett.wire Bennett.constant
    ptime
  have evaluate : PTime e fun a => Bennett.evaluate (C a) (src a) := by
    unfold Bennett.evaluate Bennett.evaluateGate
    ptime
  unfold Bennett.addValue copyBits
  ptime

theorem ptime_inPlace {w : α → ℕ} {A B : ∀ a, Netlist (Fin (w a)) (Fin (w a))} (hw : PTime e w) (hA : PTime e A)
    (hB : PTime e B) : PTime e fun a => Bennett.inPlace (A a) (B a) := by
  have first := ptime_addValue hw (s := fun a => (A a).1) (C := fun a => (A a).2) (by ptime) (by ptime) (.const 0) hw
  have second := ptime_addValue hw (s := fun a => (B a).1) (C := fun a => (B a).2) (by ptime) (by ptime) hw (.const 0)
  unfold Bennett.inPlace copyBits
  ptime

/-- A Boolean circuit that translates one format into another. -/
theorem Format.exists_translation [∀ a, Coded (Z a)] {inp inp' : ∀ a, Z a → List Bool} (h : Format e inp)
    (h' : Format e inp') {w : α → ℕ} (hw : PTime e w) (short : ∀ a z, (inp a z).length ≤ w a) :
    ∃ A : ∀ a, Netlist (Fin (w a)) (Fin (w a)), PTime e A ∧
      ∀ a z, (A a).run (bitRow (inp a z) ·) = (bitRow (inp' a z) ·.val) := by
  obtain ⟨read, hread, read_write⟩ := h.read
  have hwrite := h'.computed
  obtain ⟨A, hA, run⟩ := PTime.exists_netlist (e := e) (ι := fun a => Fin (w a)) (κ := fun a => Fin (w a))
    (f := fun a x i => bitRow ((read a (List.ofFn fun j => decide (x j = 1))).elim [] fun z => inp' a z) i.val)
    (by unfold bitRow; ptime)
  exact ⟨A, hA, fun a z => by simp only [run, ofFn_bitRow (short a z), read_write, Option.elim_some]⟩

/-! ## Rules -/

namespace Written
variable {O : ∀ a, F a → QGate} {quantum : Prop} {inp inp' : ∀ a, Z a → List Bool} {out out' : ∀ a, Z' a → List Bool}
  {U V : ∀ a, F a → Matrix (Z' a) (Z a) ℂ} {q q' : α → ℕ}

theorem congr (h : Written e O quantum inp out U q) (same : ∀ a f, V a f = U a f) (count : ∀ a, q' a = q a) :
    Written e O quantum inp out V q' := by
  rwa [funext₂ same, funext count]

/-- First `U`, then `U'`. -/
theorem comp {last : ∀ a, Z'' a → List Bool} {U' : ∀ a, F a → Matrix (Z'' a) (Z' a) ℂ}
    (h : Written e O quantum inp out U q) (h' : Written e O quantum out last U' q') :
    Written e O quantum inp last (fun a f => U' a f * U a f) fun a => q a + q' a := by
  obtain ⟨code, size, hcode, hsize, applies⟩ := h
  obtain ⟨code', size', hcode', hsize', applies'⟩ := h'
  exact ⟨_, _, hcode.append hcode', hsize.addNat hsize', fun a => (applies a).append (applies' a)⟩

/-- A choice that depends only on the parameters. -/
theorem ite {c : α → Prop} [DecidablePred c] (hc : PDec e c) (h : Written e O quantum inp out U q)
    (h' : Written e O quantum inp out V q') :
    Written e O quantum inp out (fun a f => if c a then U a f else V a f) fun a => if c a then q a else q' a := by
  obtain ⟨code, size, hcode, hsize, applies⟩ := h
  obtain ⟨code', size', hcode', hsize', applies'⟩ := h'
  refine ⟨_, _, .ite hc hcode hcode', .ite hc hsize hsize', fun a => ?_⟩
  dsimp only
  split_ifs
  exacts [applies a, applies' a]

variable [∀ a, Fintype (Z a)] [∀ a, DecidableEq (Z a)]

/-- The same circuit on a part of its domain. -/
theorem restrict [∀ a, Fintype (Y' a)] [∀ a, DecidableEq (Z' a)] (h : Written e O quantum inp out U q)
    (i : ∀ a, Y a → Z a) (j : ∀ a, Y' a → Z' a) {V : ∀ a, F a → Matrix (Y' a) (Y a) ℂ}
    (commutes : ∀ a f, U a f * basisMap (i a) = basisMap (j a) * V a f) :
    Written e O quantum (fun a y => inp a (i a y)) (fun a y => out a (j a y)) V q := by
  obtain ⟨code, size, hcode, hsize, applies⟩ := h
  exact ⟨code, size, hcode, hsize, fun a =>
    { applies a with carries f N room := ((applies a).carries f N room).restrict (commutes a f) }⟩

/-- One operator for each member of a list, starting with the first. -/
theorem loop [∀ a, Coded (ι a)] {l : ∀ a, List (ι a)} {U : ∀ a, ι a → F a → Op (Z a)} {q : ∀ a, ι a → ℕ}
    (hl : PTime e l) (h : Written (ext e ι) (fun p => O p.1) quantum (fun p => inp p.1) (fun p => inp p.1)
      (fun p => U p.1 p.2) fun p => q p.1 p.2) :
    Written e O quantum inp inp (fun a f => (l a).foldr (fun i rest => rest * U a i f) 1)
      fun a => ((l a).map (q a)).sum := by
  obtain ⟨code, size, hcode, hsize, applies⟩ := h
  refine ⟨fun a => (l a).flatMap fun i => code ⟨a, i⟩, fun a => ((l a).map fun i => size ⟨a, i⟩).sum,
    PTime.flatMap hl hcode, (PTime.map hl hsize).listSumNat, fun a => ?_⟩
  dsimp only
  induction l a with
  | nil => exact ⟨rfl, by simp, fun f N _ => (Matrix.one_mul _).trans (Matrix.mul_one _).symm⟩
  | cons i l ih => exact (applies ⟨a, i⟩).append ih

variable [∀ a, Coded (Z a)]

/-- **Changing the format.** This takes classical gates only, and no queries. -/
theorem recode (h : Format e inp) (h' : Format e inp') : Written e O quantum inp inp' (fun _ _ => 1) fun _ => 0 := by
  obtain ⟨b, hb, le⟩ := h.exists_bound
  obtain ⟨b', hb', le'⟩ := h'.exists_bound
  have hw := hb.addNat hb'
  have short (a z) : (inp a z).length ≤ b a + b' a := le_add_right (le a z)
  have short' (a z) : (inp' a z).length ≤ b a + b' a := le_add_left (le' a z)
  obtain ⟨A, hA, forward⟩ := h.exists_translation h' hw short
  obtain ⟨B, hB, backward⟩ := h'.exists_translation h hw short'
  refine ⟨fun a => .ofFlips (Bennett.inPlace (A a) (B a)), fun a => 2 * (b a + b' a) + 2 + (A a).1 + (B a).1,
    ptime_ofFlips (ptime_inPlace hw hA hB), by ptime,
    fun a => ⟨Code.queries_ofFlips, fun g hg i hi => .inl (Code.uses_ofFlips g hg i hi), fun f N room => ?_⟩⟩
  have translates (z) : flips (Bennett.inPlace (A a) (B a)) (bitRow (inp a z)) = bitRow (inp' a z) :=
    Bennett.flips_inPlace (fun _ hi => bitRow_eq_zero ((short a z).trans hi))
      (fun _ hi => bitRow_eq_zero ((short' a z).trans hi)) (forward a z) (backward a z)
  rw [Code.Carries, Matrix.mul_one]
  simpa only [translates, qubits_bitRow] using
    Code.matrix_ofFlips (O := O a f) (Bennett.valid_inPlace (A a) (B a) room) fun z => bitRow (inp a z)

/-- So the formats of the input and the output do not matter. -/
theorem reformat [∀ a, Coded (Z' a)] [∀ a, DecidableEq (Z' a)] (h : Written e O quantum inp out U q)
    (hi : Format e inp) (ho : Format e out) (hi' : Format e inp') (ho' : Format e out') :
    Written e O quantum inp' out' U q :=
  (((recode hi' hi).comp h).comp (recode ho ho')).congr (by simp) (by simp)

end Written
end QuantumIdealCipher
