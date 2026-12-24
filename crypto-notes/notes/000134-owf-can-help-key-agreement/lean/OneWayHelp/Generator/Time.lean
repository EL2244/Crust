import OneWayHelp.Generator.Reduction
import OneWayHelp.Generator.TrainingTime
import Shared.Complexity.PolyTime.Calculus.Matrix

/-! # The generator and its inverter take polynomial time, with oracles for the function and the distinguisher -/

noncomputable section
namespace OneWayHelp.Generator
open Complexity Cryptography Hill Finset

set_option synthInstance.maxSize 1024

variable {α Q A : Type} [Coded Q] [Coded A] {e : α → Tree} {O : α → Q → A} {n N : α → ℕ}

@[ptime] theorem ptime_copies (hn : PTime e n) : PTime e fun a => copies (n a) := by unfold copies; ptime
@[ptime] theorem ptime_height (hn : PTime e n) : PTime e fun a => height (n a) := by unfold height; ptime
@[ptime] theorem ptime_yield (hn : PTime e n) : PTime e fun a => yield (n a) := by unfold yield; ptime
@[ptime] theorem ptime_columns (hn : PTime e n) : PTime e fun a => columns (n a) := by unfold columns; ptime

/-! ## The test for a column of any staircase -/

section Staircase
variable {Z X Ω : α → Type} [∀ a, Coded (Z a)] [∀ a, Coded (X a)] [∀ a, Coded (Ω a)] {L C r ℓ : α → ℕ}
  {g : ∀ a, Z a × X a → Str (L a)} {c : ∀ a, Fin (C a)} (hL : PTime e L) (hC : PTime e C) (hr : PTime e r)
  (hc : PTime e c) (hg : OTime (ext e fun a => Z a × X a) (fun p => g p.1 p.2) fun p => O p.1)
include hL hC hr hc hg

theorem oTime_knownCopies :
    OTime (ext e fun a => (Fin (C a + L a) × Fin (r a) → Z a × X a) × (Fin (L a) × Fin (r a) → Z a × Str (L a)))
      (fun p => knownCopies (g p.1) (c p.1) p.2.1 p.2.2) fun p => O p.1 := by
  have rest :
      OTime (ext e fun a => (Fin (C a + L a) × Fin (r a) → Z a × X a) × (Fin (L a) × Fin (r a) → Z a × Str (L a)))
        (fun p (b : Fin (C p.1 + L p.1) × Fin (r p.1)) => ((p.2.1 b).1, g p.1 (p.2.1 b))) fun p => O p.1 := by
    oracletime
  refine rest.apply (fun p T => Function.extend (copyAt (c p.1)) p.2.2 T)
    (PTime.extend ?_ (fun _ => copyAt_injective _) (by ptime) .var)
  unfold copyAt
  ptime

theorem oTime_columnTest (hℓ : PTime e ℓ)
    {E : ∀ a, Ω a → (Hash (L a) (r a) (ℓ a) × (Fin (C a + L a) × Fin (r a) → Z a)) × (Fin (C a) → Str (ℓ a)) → Bool}
    (hE : OTime (ext e fun a => Ω a × (Hash (L a) (r a) (ℓ a) × (Fin (C a + L a) × Fin (r a) → Z a)) ×
      (Fin (C a) → Str (ℓ a))) (fun p => E p.1 p.2.1 p.2.2) fun p => O p.1) :
    OTime (ext e fun a => ((Ω a × (Fin (C a) → Str (ℓ a)) × (Fin (C a + L a) × Fin (r a) → Z a × X a)) ×
        Hash (L a) (r a) (ℓ a)) × (Fin (L a) × Fin (r a) → (Z a × Str (L a)) × F2))
      (fun p => columnTest (g p.1) (E p.1) (c p.1) p.2.1.1 (digest p.2.1.2 p.2.2)) fun p => O p.1 := by
  have test : OTime (ext e fun a => (Ω a × (Fin (C a) → Str (ℓ a)) × (Fin (C a + L a) × Fin (r a) → Z a × X a)) ×
      (Hash (L a) (r a) (ℓ a) × (Fin (L a) × Fin (r a) → Z a × Str (L a))) × Str (ℓ a))
      (fun p => columnTest (g p.1) (E p.1) (c p.1) p.2.1 p.2.2) fun p => O p.1 := by
    have known := oTime_knownCopies hL hC hr hc hg
    clear hg
    replace known : OTime (ext e fun a => (Ω a × (Fin (C a) → Str (ℓ a)) × (Fin (C a + L a) × Fin (r a) → Z a × X a)) ×
        (Hash (L a) (r a) (ℓ a) × (Fin (L a) × Fin (r a) → Z a × Str (L a))) × Str (ℓ a))
        (fun p => knownCopies (g p.1) (c p.1) p.2.1.2.2 p.2.2.1.2) fun p => O p.1 := by oracletime
    refine known.bind (fun p K => E p.1 p.2.1.1 ((p.2.2.1.1, fun b => (K b).1), fun c' =>
      if c'.val < c p.1 then fun a => p.2.2.1.1 a ⬝ᵥ fun q => (K (copyAt c' q)).2 q.1
      else Function.update p.2.1.2.1 (c p.1) p.2.2.2 c')) ?_
    unfold copyAt
    oracletime
  clear hg hE
  unfold digest
  oracletime

end Staircase

/-! ## The generator -/

theorem exists_layout : ∃ φ : ∀ n, Layout n, PTime enc fun n i => φ n i :=
  Listed.exists_equiv (by ptime) (by ptime) fun n => by
    simp only [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    unfold columns yield height
    ring

/-- A layout that can be computed in polynomial time. -/
@[irreducible] def layout : ∀ n, Layout n := exists_layout.choose

@[ptime] theorem ptime_split {z : ∀ a, Fin (columns (n a)) → Str (yield (n a))} (hn : PTime e n) (hz : PTime e z) :
    PTime e fun a => split (layout (n a)) (z a) := by
  have general {φ : ∀ a, Option (Copy (n a) × Fin (n a)) → Fin (columns (n a)) × Fin (yield (n a))} (hφ : PTime e φ) :
      PTime e fun a => (fun b j => z a (φ a (some (b, j))).1 (φ a (some (b, j))).2, z a (φ a none).1 (φ a none).2) := by
    ptime
  unfold layout
  exact general (exists_layout.choose_spec.pull n hn)

variable {f : ∀ a, Str (n a) → Str (n a)} (hn : PTime e n)
  (hf : OTime (ext e fun a => Str (n a)) (fun p => f p.1 p.2) fun p => O p.1)
include hn hf

theorem oTime_stream :
    OTime (ext e fun a => Rows (n a) (n a) × Str (n a)) (fun p => Hill.stream (f p.1) p.2) fun p => O p.1 := by
  refine OTime.apply (f := fun p : Σ a, Rows (n a) (n a) × Str (n a) => f p.1 p.2.2) ?_
    (fun p y (i : Fin (3 * n p.1 + 1)) =>
      p.2.1 i ⬝ᵥ if i.val < n p.1 then Sum.elim y fun _ => 0 else Sum.elim (fun _ => 0) p.2.2) ?_
  · oracletime
  · polytime

theorem oTime_next : OTime (ext e fun a => Public (n a) × Secret (n a))
    (fun p => next (layout (n p.1)) (f p.1) p.2.1 p.2.2) fun p => O p.1 := by
  have stream := oTime_stream hn hf
  clear hf
  unfold next generator staircase copyAt
  oracletime

theorem oTime_output : OTime (ext e fun a => Public (n a) × ℕ × Secret (n a))
    (fun p => output (next (layout (n p.1)) (f p.1) p.2.1) p.2.2.1 p.2.2.2) fun p => O p.1 := by
  have step := oTime_next hn hf
  clear hf
  refine (OTime.iterate
    (f := fun (p : Σ a, Public (n a) × ℕ × Secret (n a)) k => (next (layout (n p.1)) (f p.1) p.2.1 k).1)
    (by ptime) ?_ PTime.var.snd.fst PTime.var.snd.snd).bind (fun p k => (next (layout (n p.1)) (f p.1) p.2.1 k).2) ?_
  all_goals oracletime

/-! ## The inverter -/

variable {D : ∀ a, Str (N a) → Bool}

theorem oTime_stepTest {i : α → ℕ} (hN : PTime e N)
    (hD : OTime (ext e fun a => Str (N a)) (fun p => D p.1 p.2) fun p => O p.1) (hi : PTime e i) :
    OTime (ext e fun a => Str (N a) × Public (n a) × Secret (n a) × F2)
      (fun p => stepTest (next (layout (n p.1)) (f p.1)) (D p.1) (i p.1) p.2.1 p.2.2) fun p => O p.1 := by
  have output := oTime_output hn hf
  clear hf
  unfold stepTest
  oracletime

theorem isEfficient_column {i : α → ℕ} {c : ∀ a, Fin (columns (n a))} (hN : PTime e N)
    (hD : OTime (ext e fun a => Str (N a)) (fun p => D p.1 p.2) fun p => O p.1) (hi : PTime e i) (hc : PTime e c) :
    Column.IsEfficient e (fun a => column (layout (n a)) (f a) (D a) (i a) (c a)) O := by
  have stream := oTime_stream hn hf
  have step := (oTime_stepTest hn hf hN hD hi).pull
    (e' := ext e fun a => Str (N a) × Public (n a) × (Fin (columns (n a)) → Str (yield (n a))))
    (fun p => ⟨p.1, p.2.1, p.2.2.1, split (layout (n p.1)) p.2.2.2⟩)
    (ptree_ext.node (PTime.var.fst.pair (PTime.var.snd.fst.pair (ptime_split hn.weaken PTime.var.snd.snd))))
  have test := oTime_columnTest (r := fun a => copies (n a)) (g := fun a => Hill.stream (f a))
    (E := fun a u q => stepTest (next (layout (n a)) (f a)) (D a) (i a) u (q.1, split (layout (n a)) q.2))
    (by ptime) (ptime_columns hn) (ptime_copies hn) hc stream (ptime_yield hn) step
  clear hf step
  refine ⟨by ptime, by ptime, by ptime, by ptime, ?_, (test :), ?_, ?_⟩ <;> dsimp only [column, hashedColumn]
  · unfold columnView
    oracletime
  · ptime
  · ptime

omit hf in
theorem oppt_attempt {Ω : α → Type} [∀ a, Coded (Ω a)] [∀ a, Finite (Ω a)] [∀ a, Nonempty (Ω a)] {t μ k : α → ℕ}
    {C : ∀ a, Column (Place (n a)) (Rows (n a) (n a) × Str (n a)) (Rows (n a) (n a) × Str (3 * n a + 1)) (Ω a) (t a)}
    {p : ∀ a, Place (n a)} {y : ∀ a, Str (n a)} (hC : Column.IsEfficient e C O) (hμ : PTime e μ)
    (small : PTime e fun a => 2 ^ μ a) (hk : PTime e k) (hp : PTime e p) (hy : PTime e y) :
    OPPT e (fun a => attempt (C a) (2 ^ μ a) (3 * μ a) (k a) (p a) (y a)) O := by
  have forecast := hC.forecast small
  have points : Listed e fun a => Fin (3 * μ a) → F2 := .words (by ptime) (small.two_pow_mul 3).pbound
  refine (hC.train small (psample_two_pow hμ small) hk).bind (OPPT.law (by ptime) ?_)
  unfold decode glDecode affinePoint guessedPrefix entriesBefore
  oracletime

theorem oppt_inverter {μ : α → ℕ} {y : ∀ a, Str (n a)} (hN : PTime e N)
    (hD : OTime (ext e fun a => Str (N a)) (fun p => D p.1 p.2) fun p => O p.1) (hμ : PTime e μ)
    (small : PTime e fun a => 2 ^ μ a) (hy : PTime e y) :
    OPPT e (fun a => inverter (layout (n a)) (f a) (D a) (2 ^ μ a) (3 * μ a) (y a)) O := by
  unfold inverter tryAll
  refine (OPPT.pi (by ptime) ?_).map (by oracletime)
  exact oppt_attempt hn.weaken
    (isEfficient_column hn.weaken (by oracletime) hN.weaken (by oracletime) (by ptime) (by ptime))
    hμ.weaken small.weaken (by ptime) (by ptime) hy.weaken

end OneWayHelp.Generator
