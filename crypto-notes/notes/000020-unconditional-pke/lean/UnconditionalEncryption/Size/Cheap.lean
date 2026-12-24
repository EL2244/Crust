import UnconditionalEncryption.Puzzles
import Shared.Complexity.PolyTime.Circuit.Sized

/-!
# Counting gates up to a constant factor

Everything here depends on a parameter `a`, which is given to a machine as the code `e a`. In the shared library, `PTime e x`
says that `x a` is computed in polynomial time, `Listed e ι` that the elements of `ι a` are listed in polynomial time, and
`UProj e f` that `f a` only copies bits, in a pattern that is computed in polynomial time. The tactic `ptime` proves such facts.
-/

noncomputable section
namespace UnconditionalEncryption
open Complexity Fintype Matrix

variable {α α' : Type} {e : α → Tree} {e' : α' → Tree} {X Y Z ι : α → Type} [∀ a, Bits (X a)] [∀ a, Coded (Idx (X a))]
  [∀ a, Bits (Y a)] [∀ a, Coded (Idx (Y a))] [∀ a, Bits (Z a)] [∀ a, Coded (Idx (Z a))] [∀ a, Coded (ι a)]
  [∀ a, Fintype (ι a)] {s t : α → ℕ}

/-- The maps `f a` have circuits of `O(s a)` gates, which are written down in polynomial time. -/
def Cheap (e : α → Tree) (f : ∀ a, X a → Y a) (s : α → ℕ) : Prop := ∃ C, UCirc e f fun a => C * s a

namespace Cheap
variable {f : ∀ a, X a → Y a}

/-- Copying bits costs nothing. -/
theorem wires (f : ∀ a, X a → Y a) (h : UProj e f := by ptime) : Cheap e f s := ⟨0, h.uCirc⟩

theorem congr {g : ∀ a, X a → Y a} (h : Cheap e f s) (eq : ∀ a x, g a x = f a x) : Cheap e g s :=
  h.imp fun _ h => h.congr eq

theorem mono_const (h : Cheap e f s) (C : ℕ) (le : ∀ a, s a ≤ C * t a) : Cheap e f t :=
  let ⟨C', h⟩ := h
  ⟨C' * C, h.mono fun a => (Nat.mul_le_mul_left C' (le a)).trans (mul_assoc _ _ _).ge⟩

theorem mono (h : Cheap e f s) (le : ∀ a, s a ≤ t a) : Cheap e f t := h.mono_const 1 (by simpa using le)

theorem pull (h : Cheap e f s) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    Cheap e' (fun a => f (φ a)) fun a => s (φ a) := h.imp fun _ h => h.pull φ hφ

@[elab_without_expected_type]
theorem comp {g : ∀ a, Y a → Z a} (hg : Cheap e g s) (hf : Cheap e f s) : Cheap e (fun a x => g a (f a x)) s :=
  let ⟨C, hg⟩ := hg
  let ⟨C', hf⟩ := hf
  ⟨C + C', (hg.comp hf).mono fun _ => (add_mul _ _ _).ge⟩

theorem pair {g : ∀ a, X a → Z a} (hf : Cheap e f s) (hg : Cheap e g s) : Cheap e (fun a x => (f a x, g a x)) s :=
  let ⟨C, hf⟩ := hf
  let ⟨C', hg⟩ := hg
  ⟨C + C', (hf.prodMk hg).mono fun _ => (add_mul _ _ _).ge⟩

/-- A circuit whose inputs are wired to `u`. -/
theorem on {g : ∀ a, Y a → Z a} (hg : Cheap e g s) (u : ∀ a, X a → Y a) (hu : UProj e u := by ptime) :
    Cheap e (fun a x => g a (u a x)) s := hg.comp (wires u hu)

/-- One circuit for each index. -/
theorem pi {f : ∀ a, X a → ι a → Y a} (hι : Listed e ι)
    (h : Cheap (ext e ι) (fun p x => f p.1 x p.2) fun p => s p.1) : Cheap e f fun a => card (ι a) * s a :=
  h.imp fun C h => (UCirc.pi_const (s := fun a => C * s a) hι h).mono fun _ => (mul_left_comm _ _ _).le

/-- Copies of one circuit, side by side. -/
theorem each (h : Cheap e f s) (hι : Listed e ι) (le : ∀ a, card (ι a) * s a ≤ t a) :
    Cheap e (fun a (x : ι a → X a) i => f a (x i)) t :=
  (pi (f := fun a (x : ι a → X a) i => f a (x i)) hι
    ((h.pull (e' := ext e ι) Sigma.fst ptree_ext).on fun p (x : ι p.1 → X p.1) => x p.2)).mono le

end Cheap

/-! ## Gates, sums and tests -/

theorem cheap_gate (op : F2 → F2 → F2) : Cheap e (fun _ (x : F2 × F2) => op x.1 x.2) fun _ => 1 :=
  ⟨1, UProj.op (.const op) UProj.id.fst UProj.id.snd⟩

theorem Cheap.gate {f g : ∀ a, X a → F2} (op : F2 → F2 → F2) (hf : Cheap e f s) (hg : Cheap e g s) (pos : ∀ a, 0 < s a) :
    Cheap e (fun a x => op (f a x) (g a x)) s := ((cheap_gate op).mono pos).comp (hf.pair hg)

section
variable (hι : Listed e ι)
include hι

theorem cheap_bitwise (op : F2 → F2 → F2) :
    Cheap e (fun a (x : (ι a → F2) × (ι a → F2)) i => op (x.1 i) (x.2 i)) fun a => card (ι a) :=
  ((cheap_gate op).each hι fun _ => (mul_one _).le).on fun a (x : (ι a → F2) × (ι a → F2)) i => (x.1 i, x.2 i)

theorem cheap_sum : Cheap e (fun a (x : ι a → F2) => ∑ i, x i) fun a => card (ι a) :=
  ⟨1, (UCirc.sum_univ (s := fun _ => 0) (f := fun a i (x : ι a → F2) => x i) (.const _) hι
    (UProj.uCirc (by ptime))).mono (by simp)⟩

theorem cheap_dotProduct : Cheap e (fun a (x : (ι a → F2) × (ι a → F2)) => x.1 ⬝ᵥ x.2) fun a => card (ι a) :=
  (cheap_sum hι).comp (cheap_bitwise hι (· * ·))

/-- Testing whether a string contains a one. -/
theorem cheap_any (yes no : F2) :
    Cheap e (fun a (x : ι a → F2) => if ∃ i, x i = 1 then yes else no) fun a => card (ι a) := by
  have scan {κ : Type} (x : κ → F2) (l : List κ) (b : F2) :
      l.foldl (fun y i => if x i = 1 then yes else y) b = if ∃ i ∈ l, x i = 1 then yes else b := by
    induction l generalizing b with
    | nil => simp
    | cons i l ih => by_cases h : x i = 1 <;> simp [ih, h]
  have step : UCirc (ext e ι) (fun p (q : (ι p.1 → F2) × F2) => if q.1 p.2 = 1 then yes else q.2) fun _ => 1 :=
    UProj.op (op := fun _ u y => if u = 1 then yes else y) (.const _) (by ptime) (by ptime)
  refine ⟨1, ((UCirc.foldl (l := fun a => allOf (ι a)) (f := fun a (_ : ι a → F2) => no) (s := fun _ => 1) (t := fun _ => 0)
    (step := fun a i q => if q.1 i = 1 then yes else q.2) hι (.const _) (UProj.uCirc (by ptime)) step).congr
      fun a x => ?_).mono fun a => ?_⟩
  · simp [scan]
  · simp

theorem cheap_eq : Cheap e (fun a (x : (ι a → F2) × (ι a → F2)) => flag (x.1 = x.2)) fun a => card (ι a) := by
  refine ((cheap_any hι 0 1).comp (cheap_bitwise hι fun u v => flag (u ≠ v))).congr fun a x => ?_
  by_cases h : x.1 = x.2
  · simp [flag, h]
  · simp [flag, h, Function.ne_iff.1 h]

end

/-! ## Multiplexers -/

/-- The sum of the entries of `x` at which `v` is 1. -/
def select {κ W : Type} [Fintype κ] [AddCommGroup W] [Bits W] [LinearBits W] (v : κ → F2) (x : κ → W) : W :=
  (bitsEquiv W).symm fun b => v ⬝ᵥ fun i => bit b (x i)

@[simp] theorem select_single {κ W : Type} [Fintype κ] [DecidableEq κ] [AddCommGroup W] [Bits W] [LinearBits W] (j : κ)
    (x : κ → W) : select (Pi.single j 1) x = x j := by
  refine (bitsEquiv W).symm_apply_eq.2 (funext fun b => ?_)
  exact single_one_dotProduct j _

variable [∀ a, AddCommGroup (Y a)] [∀ a, LinearBits (Y a)]

/-- A multiplexer has a constant number of gates for each bit that it chooses from. -/
theorem cheap_select (hι : Listed e ι) (hY : Listed e fun a => Idx (Y a)) :
    Cheap e (fun a (x : (ι a → F2) × (ι a → Y a)) => select x.1 x.2) fun a => card (ι a) * len (Y a) :=
  (Cheap.wires _ uProj_bitsEquiv_symm).comp <|
    ((cheap_dotProduct hι).each hY fun a => by rw [card_idx, mul_comm]).on
      fun a (x : (ι a → F2) × (ι a → Y a)) b => (x.1, fun i => bit b (x.2 i))

/-- Fetching one entry of a table. -/
theorem cheap_entry {m : α → ℕ} (hm : PTime e m) (addresses : Listed e fun a => Str (m a))
    (hY : Listed e fun a => Idx (Y a)) :
    Cheap e (fun a (x : (Str (m a) → Y a) × Str (m a)) => x.1 x.2) fun a => 2 ^ m a * (m a + len (Y a)) := by
  have card_eq (a) : card (Str (m a)) = 2 ^ m a := by simp
  have indicators : Cheap e (fun a (x : (Str (m a) → Y a) × Str (m a)) => (Pi.single x.2 1 : Str (m a) → F2))
      fun a => 2 ^ m a * (m a + len (Y a)) :=
    have tests := ((cheap_eq (.fin hm)).each (t := fun a => 2 ^ m a * (m a + len (Y a))) addresses fun a =>
      Nat.mul_le_mul (card_eq a).le (by simp)).on fun a (x : (Str (m a) → Y a) × Str (m a)) i => (i, x.2)
    tests.congr fun a x => funext (Pi.single_apply _ _)
  have multiplexer := (cheap_select addresses hY).mono (t := fun a => 2 ^ m a * (m a + len (Y a))) fun a =>
    Nat.mul_le_mul (card_eq a).le (Nat.le_add_left _ _)
  have both := multiplexer.comp (indicators.pair (.wires fun a (x : (Str (m a) → Y a) × Str (m a)) => x.1))
  exact both.congr fun a x => (select_single x.2 x.1).symm

end UnconditionalEncryption
