import AnyHardCode.Advice.Descent.Finds

/-! # Wiring in the advice

Part of a circuit's input can be fixed, and so can an eavesdropper who is herself a small circuit. -/

noncomputable section
namespace AnyHardCode.Advice
open Complexity Cryptography Shared

variable {α : Type} {e : α → Tree} {O : α → Oracle} {Y : α → Type} [∀ a, Coded (Y a)] {good : ∀ a, Y a → Prop}

/-- A fixed part of the input can be wired in. -/
theorem Finds.exists_circuit {advice : α → Tree} (h : Finds (fun a => .node (advice a) (e a)) O good) :
    ∃ s, PolyBounded s ∧ ∀ (E : Oracle) (fixed : Tree) (w W k : ℕ), fixed.size + w < W → ∃ A : _ → Str w → Str k,
      HasOracleCirc A (s W) ∧ ∀ a, O a = E → advice a = fixed → codeLength (e a) ≤ w →
        ∃ y, good a y ∧ A E.guess (codeBits w (e a)) = codeBits k y := by
  refine h.imp fun s => .imp_right fun h E fixed w W k room => ?_
  obtain ⟨A, size, runs⟩ := h E W k
  let front := true :: encode fixed
  let prepend (v : Str w) : Str W := resize _ W (Fin.append (firstBits front.length front) v)
  refine ⟨fun D v => A D (prepend v), size.comp_proj (isProj_resize.comp ((IsProj.const _).append .id)), ?_⟩
  rintro a oracle rfl fits
  let whole : Tree := .node (advice a) (e a)
  have word : encode whole = front ++ encode (e a) := rfl
  have length : codeLength whole ≤ front.length + w := by simpa [codeLength, word] using fits
  have joined : Fin.append (firstBits front.length front) (codeBits w (e a)) = codeBits _ whole :=
    funext fun i => by induction i using Fin.addCases <;> simp [codeBits, firstBits, word, List.getElem?_append]
  have small : front.length = (advice a).size + 1 := congrArg (· + 1) (codeLength_eq (advice a))
  obtain ⟨y, found, -, output⟩ := runs a oracle (length.trans (by omega))
  exact ⟨y, found, by simpa only [prepend, joined, resize_codeBits length] using output⟩

section
variable {T : α → Type} {Y : (Σ a, T a) → Type} [∀ p, Coded (Y p)] {good : ∀ p, Y p → Prop} {w σ : α → ℕ}
  (input : ∀ a, T a → Tree) (h : Finds (fun p : Σ a, T a => .node (e p.1) (input p.1 p.2)) (O ·.1) good) (hw : PBound e w)
  (short : ∀ a t, codeLength (input a t) ≤ w a)
include h hw short

/-- The same for a family: the parameters `a` are wired in, and the circuit reads the rest. -/
theorem Finds.exists_circuits : ∃ s, PBound e s ∧ ∀ a k, ∃ A : _ → Str (w a) → Str k,
      HasOracleCirc A (s a) ∧ ∀ t, ∃ y, good ⟨a, t⟩ y ∧ A (O a).guess (codeBits _ (input a t)) = codeBits k y := by
  obtain ⟨s, ⟨c, polynomial⟩, circuit⟩ := h.exists_circuit
  exact ⟨_, ((((PBound.size.add hw).add (.const 1)).pow c).add (.const c)).of_le fun _ => polynomial _, fun a k =>
    (circuit (O a) (e a) (w a) _ k (Nat.lt_succ_self _)).imp fun _ => .imp_right fun runs t => runs ⟨a, t⟩ rfl rfl (short a t)⟩

/-- If the eavesdropper is a small circuit, the gates for her can be removed. -/
theorem Finds.exists_plain_circuits (hσ : PBound e σ) (size : ∀ a, HasCirc (O a).guess (σ a)) :
    ∃ s, PBound e s ∧ ∀ a k, ∃ f : Str (w a) → Str k,
      HasCirc f (s a) ∧ ∀ t, ∃ y, good ⟨a, t⟩ y ∧ f (codeBits _ (input a t)) = codeBits k y :=
  let ⟨_, polynomial, circuit⟩ := h.exists_circuits input hw short
  ⟨_, polynomial.mul (hσ.add (.const 1)), fun a k =>
    let ⟨_, calls, runs⟩ := circuit a k; ⟨_, calls.hasCirc_fixed (size a), runs⟩⟩

end

/-- What can be found exists, and is short enough to serve as advice. -/
theorem Finds.exists_short (h : Finds e O good) : ∃ y : ∀ a, Y a, PSize e y ∧ ∀ a, good a (y a) := by
  obtain ⟨s, ⟨c, polynomial⟩, circuit⟩ := h
  choose A _ runs using circuit
  choose y found short _ using fun a => runs (O a) _ 0 a rfl (codeLength_eq (e a)).le
  exact ⟨y, ((PBound.size.pow c).add (.const c)).of_le fun a =>
    (codeLength_eq _).ge.trans ((short a).trans (polynomial _)), found⟩

end AnyHardCode.Advice
