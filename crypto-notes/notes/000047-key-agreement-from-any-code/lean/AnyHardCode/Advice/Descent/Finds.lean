import AnyHardCode.Basic.Circuits
import Shared.Complexity.Circuit.PPoly
import Shared.Complexity.PolyTime
import Shared.Cryptography.Pseudorandom.OracleCircuits

/-! # Circuits with gates for an eavesdropper

The solver is put together from machines that take polynomial time, and from calls of the eavesdropper. `Finds` says that such
a circuit finds a value with some property. As with `PTime`, there is a type `α` of situations, and the circuit reads the code
`e a` of the situation `a`. -/

noncomputable section
namespace AnyHardCode.Advice
open Complexity Cryptography Shared

/-- An eavesdropper as a function of `m` bits and `r` coins. It may be hard to compute. -/
structure Oracle where
  (m r : ℕ)
  guess : Str m × Str r → F2

variable {α α' : Type} {e : α → Tree} {e' : α' → Tree} {O : α → Oracle} {Y Z : α → Type} [∀ a, Coded (Y a)] [∀ a, Coded (Z a)]
  {good good₁ : ∀ a, Y a → Prop} {good₂ : ∀ a, Z a → Prop}

/-- For each oracle and each bound `w` on the length of the input, one circuit of polynomial size writes the code of a good
value. -/
def Finds (e : α → Tree) (O : α → Oracle) (good : ∀ a, Y a → Prop) : Prop :=
  ∃ s, PolyBounded s ∧ ∀ (E : Oracle) (w k : ℕ), ∃ A : _ → Str w → Str k, HasOracleCirc A (s w) ∧
    ∀ a, O a = E → codeLength (e a) ≤ w → ∃ y, good a y ∧ codeLength y ≤ s w ∧ A E.guess (codeBits w (e a)) = codeBits k y

/-- A polynomial bound, in terms of any bound on the length of the input. -/
theorem _root_.Complexity.PBound.exists_le_of_codeLength {n : α → ℕ} (h : PBound e n) :
    ∃ b : ℕ → ℕ, PTime enc b ∧ ∀ a w, codeLength (e a) ≤ w → n a ≤ b w :=
  let ⟨c, bound⟩ := h
  ⟨fun w => (w + 1) ^ c, by polytime, fun a w short =>
    (bound a).trans (Nat.pow_le_pow_left (Nat.succ_le_succ ((codeLength_eq (e a)).ge.trans short)) c)⟩

/-- Run a circuit, and hand its input and its raw output to a machine. -/
theorem finds_of_circuit {W : ℕ → Type} [∀ w, Bits (W w)] [∀ w, Coded (W w)] [∀ w, Coded (Idx (W w))] {s : ℕ → ℕ}
    (raw : α → ∀ w, W w → Prop) (space : PSpace enc W) (polynomial : PolyBounded s)
    (circuit : ∀ (E : Oracle) w, ∃ A : _ → Str w → W w, HasOracleCirc A (s w) ∧
      ∀ a, O a = E → codeLength (e a) ≤ w → raw a w (A E.guess (codeBits w (e a))))
    (machine : ∀ {β : Type} (e' : β → Tree) (a : β → α) (w : β → ℕ) (out : ∀ b, W (w b)), (∀ b, raw (a b) (w b) (out b)) →
      (PTree e' fun b => e (a b)) → PTime e' w → PTime e' out → ∃ y : ∀ b, Y (a b), PTime e' y ∧ ∀ b, good (a b) (y b)) :
    Finds e O good := by
  let T (w : ℕ) := {p : α × W w // codeLength (e p.1) ≤ w ∧ raw p.1 w p.2}
  let wires (w : ℕ) (p : T w) : Str w × W w := (codeBits w (e p.1.1), p.1.2)
  have input := PTree.self (e := fun p : Σ w, T w => ext enc (fun w => Str w × W w) ⟨p.1, wires p.1 p.2⟩)
  obtain ⟨y, time, correct⟩ := machine _ (fun p : Σ w, T w => p.2.1.1) (·.1) (·.2.1.2) (·.2.2.2)
    (PTime.of_codeBits (X := fun _ => Tree) input.snd.fst (·.2.2.1)) input.fst input.snd.snd
  have space : PSpace enc fun w => Str w × W w := (PSpace.cube .self).prod space
  obtain ⟨t, ht, finish⟩ := PTime.exists_circuit_from (w := wires) (y := fun w p => enc (y ⟨w, p⟩)) time space
  obtain ⟨b, hb, short⟩ := space.toBounded
  obtain ⟨c, small⟩ := time.size
  have := polyBounded_of_pbound ht
  have := polyBounded_of_pbound ((((PBound.size.add hb).add (.const 1)).add (.const 1)).pow c)
  refine ⟨fun w => s w + t w + ((enc w).size + b w + 1 + 1) ^ c, .add (by fun_prop) this, fun E w k => ?_⟩
  obtain ⟨A, size, runs⟩ := circuit E w
  obtain ⟨C, size', finishes⟩ := finish w k
  refine ⟨_, (size.share size'.hasOracleCirc).mono (Nat.le_add_right ..), fun a oracle fits => ?_⟩
  let p : T w := ⟨(a, _), fits, runs a oracle fits⟩
  refine ⟨y ⟨w, p⟩, correct ⟨w, p⟩, le_add_left ((codeLength_eq _).trans_le ((small ⟨w, p⟩).trans ?_)), finishes p⟩
  simp only [ext, Complexity.Tree.size]
  grw [short]

/-- One circuit after another. The output of the first is the code of a situation for the second. -/
theorem Finds.trans {O' : α' → Oracle} {Y' : α' → Type} [∀ a, Coded (Y' a)] {good' : ∀ a, Y' a → Prop} (first : Finds e O good)
    (second : Finds e' O' good') (next : ∀ a y, good a y → ∃ a', e' a' = enc y ∧ O' a' = O a ∧
      ∀ y', good' a' y' → ∃ z, good₂ a z ∧ enc z = enc y') : Finds e O good₂ := by
  obtain ⟨⟨s, _, first⟩, t, _, second⟩ := And.intro first second
  refine ⟨fun w => t (s w) + s w, by fun_prop, fun E w k => ?_⟩
  obtain ⟨⟨A, size, first⟩, B, size', second⟩ := And.intro (first E w (s w)) (second E (s w) k)
  refine ⟨_, size'.comp size, fun a oracle fits => ?_⟩
  obtain ⟨y, found, short, output⟩ := first a oracle fits
  obtain ⟨a', code, same, last⟩ := next a y found
  obtain ⟨y', found', short', output'⟩ := second a' (same.trans oracle) (code ▸ short)
  obtain ⟨z, correct, code'⟩ := last y' found'
  simp only [codeLength, codeBits, encode] at *
  exact ⟨z, correct, code' ▸ le_add_right short', by rw [output, code', ← output', code]; rfl⟩

/-- A circuit need not know whether it is in one of its situations, if a machine can tell afterwards. -/
theorem Finds.finish {c : α → Prop} (h : Finds (sub e c) (O ·.1) (good ·.1)) (test : PDec e c) {f : ∀ a, Y a → Z a}
    {z : ∀ a : {a // ¬c a}, Z a.1} (hf : PTime (ext e Y) fun p => f p.1 p.2) (hz : PTime (sub e (¬c ·)) z)
    (yes : ∀ a y, good a y → good₂ a (f a y)) (no : ∀ a, good₂ a.1 (z a)) : Finds e O good₂ := by
  classical
  obtain ⟨s, polynomial, h⟩ := h
  obtain ⟨k, hk, le⟩ := (pbound_of_polyBounded polynomial).exists_ptime
  refine finds_of_circuit (fun a w out => c a → ∃ y, good a y ∧ codeLength y ≤ k w ∧ out = codeBits (k w) y) (.cube hk) polynomial
    (fun E w => (h E w (k w)).imp fun A => .imp_right fun runs a oracle fits hc =>
      (runs ⟨a, hc⟩ oracle fits).imp fun _ => .imp_right (.imp_left (le w).trans'))
    fun e' a w out raw ha _ hout => ?_
  choose y found short output using fun b : {b // c (a b)} => raw b.1 b.2
  have hy : PTime (sub e' fun b => c (a b)) y := .of_codeBits (hout.restrict.congr fun b => (output b).symm) short
  refine ⟨fun b => if hc : c (a b) then f (a b) (y ⟨b, hc⟩) else z ⟨a b, hc⟩, .dite (test.pull a ha)
    (hf.pull (fun b : {b // c (a b)} => ⟨a b.1, y b⟩) ((ha.pull _ .self).node hy))
    (hz.pull (fun b : {b // ¬c (a b)} => ⟨a b.1, b.2⟩) (ha.pull _ .self)), fun b => ?_⟩
  dsimp only
  split_ifs with hc
  exacts [yes _ _ (found ⟨b, hc⟩), no ⟨_, hc⟩]

theorem _root_.Complexity.PTime.finds {y : ∀ a, Y a} (h : PTime e y) (correct : ∀ a, good a (y a)) : Finds e O good :=
  finds_of_circuit (W := fun _ => F2) (fun _ _ _ => True) (.const F2) (.const 0)
    (fun _ _ => ⟨_, (IsProj.const 0).hasCirc.hasOracleCirc, by simp⟩)
    fun _ a _ _ _ ha _ _ => ⟨_, h.pull a ha, fun b => correct (a b)⟩

theorem Finds.mono (h : Finds e O good) (weaker : ∀ a y, good a y → good₁ a y) : Finds e O good₁ := by
  unfold Finds at h ⊢
  peel h with s _ E w k A _ a _ _ y found
  exact found.imp_left (weaker a y)

/-- Changing the parameters. -/
theorem Finds.pull (h : Finds e O good) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    Finds e' (fun a => O (φ a)) fun a => good (φ a) :=
  (PTime.finds (Y := fun _ => Tree) (good := fun a code => e (φ a) = code) hφ fun _ => rfl).trans h fun a _ same =>
    ⟨φ a, same, rfl, fun y found => ⟨y, found, rfl⟩⟩

/-- Finding one value, and then another with its help. -/
theorem Finds.andThen (first : Finds e O good) (second : ∀ {β : Type} (e' : β → Tree) (a : β → α) (y : ∀ b, Y (a b)),
    (∀ b, good (a b) (y b)) → (PTree e' fun b => e (a b)) → PTime e' y → Finds e' (fun b => O (a b)) fun b => good₂ (a b)) :
    Finds e O good₂ := by
  replace second := second (sub (ext e Y) fun p => good p.1 p.2) (·.1.1) (·.1.2) (·.2) PTree.self.fst PTree.self.snd
  have keep : Finds e O fun a (code : Tree) => ∃ y, good a y ∧ ext e Y ⟨a, y⟩ = code :=
    (first.pull (e' := sub e fun _ => True) (·.1) .self).finish (f := fun a y => ext e Y ⟨a, y⟩) (.const True) PTree.self
      (.const .nil) (fun _ y found => ⟨y, found, rfl⟩) fun a => (a.2 trivial).elim
  exact keep.trans second fun a _ ⟨y, found, code⟩ => ⟨⟨⟨a, y⟩, found⟩, code, rfl, fun z found => ⟨z, found, rfl⟩⟩

/-- A value that is good unless `c` holds, and a circuit for that case. -/
theorem Finds.unless {c : α → Prop} {y : ∀ a, Y a} (test : PDec e c) (hy : PTime e y) (correct : ∀ a, ¬c a → good a (y a))
    (h : Finds (sub e c) (O ·.1) (good ·.1)) : Finds e O good :=
  h.finish (f := fun _ y => y) test .var hy.restrict (fun _ _ found => found) fun a => correct a.1 a.2

end AnyHardCode.Advice
