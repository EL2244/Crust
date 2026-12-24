import ConstantDepthEncryption.Definitions
import Shared.Complexity.Bits.Projection

/-!
# Formulas of constant depth

We build all the users' circuits as formulas. A formula of depth `d` whose gates have at most `w` inputs has about `w ^ d` gates.
So as long as `w` is polynomial, we may forget about the size and count only the depth.
-/

noncomputable section

namespace ConstantDepthEncryption

open Complexity Cryptography

variable {X Y Z : Type} [Bits X] [Bits Y] [Bits Z] {w w' d d' e : ℕ}

/-- `Shallow w d P` says that an AC⁰ formula of depth at most `d` decides the property `P`. Its gates have at most `w` inputs,
except that two inputs are always allowed. -/
inductive Shallow (w : ℕ) : ℕ → (X → Prop) → Prop
  | input {d : ℕ} (i : Idx X) : Shallow w d fun x => bit i x = 1
  | const {d : ℕ} (p : Prop) : Shallow w d fun _ => p
  | not {d : ℕ} {P : X → Prop} : Shallow w d P → Shallow w d fun x => ¬P x
  | gate {d : ℕ} {ι : Type} [Finite ι] {P : ι → X → Prop} :
      Nat.card ι ≤ max w 2 → (∀ i, Shallow w d (P i)) → Shallow w (d + 1) fun x => ∀ i, P i x

/-- Every bit of `f` has such a formula. -/
def ShallowMap (w d : ℕ) (f : X → Y) : Prop := ∀ j, Shallow w d fun x => bit j (f x) = 1

namespace Shallow

variable {P Q : X → Prop} {ι : Type} [Finite ι]

theorem congr (h : Shallow w d P) (iff : ∀ x, Q x ↔ P x) : Shallow w d Q := (funext fun x => propext (iff x) : Q = P) ▸ h

theorem mono (h : Shallow w d P) (wider : w ≤ w') (deeper : d ≤ d') : Shallow w' d' P := by
  induction h generalizing d' with
  | input i => exact .input i
  | const p => exact .const p
  | not _ ih => exact (ih deeper).not
  | gate narrow _ ih =>
    obtain ⟨d', rfl⟩ : ∃ k, d' = k + 1 := ⟨d' - 1, by omega⟩
    exact .gate (by omega) fun i => ih i (by omega)

theorem deeper (h : Shallow w d P) (le : d ≤ d' := by omega) : Shallow w d' P := h.mono le_rfl le

theorem all {P : ι → X → Prop} (narrow : Nat.card ι ≤ w) (h : ∀ i, Shallow w d (P i)) :
    Shallow w (d + 1) fun x => ∀ i, P i x := .gate (by omega) h

theorem any {P : ι → X → Prop} (narrow : Nat.card ι ≤ w) (h : ∀ i, Shallow w d (P i)) :
    Shallow w (d + 1) fun x => ∃ i, P i x := (all narrow fun i => (h i).not).not.congr (by simp)

theorem and (hP : Shallow w d P) (hQ : Shallow w d Q) : Shallow w (d + 1) fun x => P x ∧ Q x :=
  (gate (P := fun b : Bool => bif b then Q else P) (by simp) (Bool.forall_bool.2 ⟨hP, hQ⟩)).congr (by simp)

theorem or (hP : Shallow w d P) (hQ : Shallow w d Q) : Shallow w (d + 1) fun x => P x ∨ Q x :=
  (hP.not.and hQ.not).not.congr fun _ => by tauto

theorem imp (hP : Shallow w d P) (hQ : Shallow w d Q) : Shallow w (d + 1) fun x => P x → Q x :=
  (hP.not.or hQ).congr fun _ => by tauto

/-- Under substitution, depths add. -/
theorem comp {g : Y → X} (h : Shallow w d P) (hg : ShallowMap w e g) : Shallow w (e + d) fun y => P (g y) := by
  induction h with
  | input i => exact (hg i).deeper
  | const p => exact .const p
  | not _ ih => exact ih.not
  | gate narrow _ ih => exact .gate narrow ih

/-- A formula reads few bits. -/
theorem exists_bits_read (h : Shallow w d P) (two : 2 ≤ w) :
    ∃ S : Finset (Idx X), S.card ≤ w ^ d ∧ ∀ x y, (∀ i ∈ S, bit i x = bit i y) → (P x ↔ P y) := by
  classical
  induction h with
  | input i => exact ⟨{i}, Nat.one_le_pow _ _ (by omega), fun x y same => by simp [same]⟩
  | const p => exact ⟨∅, by simp⟩
  | not _ ih => exact ih.imp fun S h => ⟨h.1, fun x y same => not_congr (h.2 x y same)⟩
  | @gate d ι _ P narrow _ ih =>
    have := Fintype.ofFinite ι
    choose S small reads using ih
    refine ⟨Finset.univ.biUnion S, ?_, fun x y same => forall_congr' fun i =>
      reads i x y fun j hj => same j (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hj⟩)⟩
    calc _ ≤ ∑ _i : ι, w ^ d := Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => small i)
      _ = Nat.card ι * w ^ d := by simp
      _ ≤ w ^ (d + 1) := by rw [pow_succ']; exact Nat.mul_le_mul_right _ (by omega)

end Shallow

theorem shallowMap_bool {f : X → Bool} : ShallowMap w d f ↔ Shallow w d (f · = true) :=
  ⟨fun h => (h ()).congr fun x => by cases f x <;> decide, fun h _ => h.congr fun x => by cases f x <;> simp⟩

theorem shallowMap_F2 {f : X → F2} : ShallowMap w d f ↔ Shallow w d (f · = 1) := ⟨fun h => h (), fun h _ => h⟩

theorem Shallow.decide {P : X → Prop} [DecidablePred P] (h : Shallow w d P) : ShallowMap w d fun x => decide (P x) :=
  shallowMap_bool.2 (h.congr (by simp))

namespace ShallowMap

variable {f : X → Y} {ι : Type} [Finite ι] {A : ι → Type} [∀ i, Bits (A i)]

theorem congr {g : X → Y} (h : ShallowMap w d f) (eq : ∀ x, g x = f x) : ShallowMap w d g := (funext eq : g = f) ▸ h

theorem mono (h : ShallowMap w d f) (wider : w ≤ w') (deeper : d ≤ d') : ShallowMap w' d' f := fun j => (h j).mono wider deeper

theorem deeper (h : ShallowMap w d f) (le : d ≤ d' := by omega) : ShallowMap w d' f := h.mono le_rfl le

/-- Copying bits and constants takes no gates. -/
theorem wiring (h : IsProj f := by fun_prop) : ShallowMap w d f := fun j => by
  rcases h j with ⟨i, eq⟩ | ⟨c, eq⟩
  · exact (Shallow.input i).congr fun x => by rw [eq]
  · exact (Shallow.const (c = 1)).congr fun x => by rw [← congrFun eq x]

theorem comp {g : Z → X} (hf : ShallowMap w d f) (hg : ShallowMap w e g) : ShallowMap w (e + d) fun z => f (g z) :=
  fun j => (hf j).comp hg

theorem comp_wiring (hf : ShallowMap w d f) (g : Z → X) (hg : IsProj g := by fun_prop) : ShallowMap w d fun z => f (g z) :=
  (hf.comp (wiring (d := 0) hg)).deeper

theorem prodMk {g : X → Z} (hf : ShallowMap w d f) (hg : ShallowMap w d g) : ShallowMap w d fun x => (f x, g x)
  | .inl j => hf j
  | .inr j => hg j

theorem pi {f : X → ∀ i, A i} (h : ∀ i, ShallowMap w d fun x => f x i) : ShallowMap w d f := fun j => h j.1 j.2

theorem apply {f : X → ∀ i, A i} (h : ShallowMap w d f) (i : ι) : ShallowMap w d fun x => f x i := fun j => h ⟨i, j⟩

theorem some (h : ShallowMap w d f) : ShallowMap w d fun x => some (f x)
  | .inl _ => Shallow.const ((1 : F2) = 1)
  | .inr j => h j

/-- One AND gate compares a string with a constant. -/
theorem eq_const [Faithful Y] (h : ShallowMap w d f) (short : len Y ≤ w) (y : Y) : Shallow w (d + 1) (f · = y) := by
  have one (j : Idx Y) : Shallow w d fun x => bit j (f x) = bit j y := by
    rcases F2.eq_zero_or_one (bit j y) with eq | eq <;> rw [eq]
    exacts [(h j).not.congr fun _ => F2.ne_one_iff.symm, h j]
  exact (Shallow.all short one).congr fun x => ⟨fun eq _ => by rw [eq], fun eq => Faithful.inj (funext eq)⟩

/-- **Lookup tables** (Lemma 5.1 (a)). Two more layers decide any property that is determined by a short string `f x`. -/
theorem lookup [Finite Y] [Faithful Y] {P : X → Prop} (h : ShallowMap w d f) (few : Nat.card Y ≤ w) (short : len Y ≤ w)
    (determined : P.FactorsThrough f) : Shallow w (d + 2) P :=
  (Shallow.any (ι := {y // ∃ x, f x = y ∧ P x}) ((Finite.card_subtype_le _).trans few) fun y => h.eq_const short y.1).congr
    fun x => ⟨fun hx => ⟨⟨f x, x, rfl, hx⟩, rfl⟩, fun ⟨⟨_, x', eq', hx'⟩, eq⟩ => determined (eq'.trans eq.symm) ▸ hx'⟩

end ShallowMap

theorem Shallow.comp_wiring {P : X → Prop} (h : Shallow w d P) (g : Y → X) (hg : IsProj g := by fun_prop) :
    Shallow w d fun y => P (g y) := (h.comp (.wiring (d := 0) hg)).deeper

/-- A bit of the input. -/
theorem Shallow.wire (f : X → Bool) (h : IsProj f := by fun_prop) : Shallow w d (f · = true) := shallowMap_bool.1 (.wiring h)

end ConstantDepthEncryption
