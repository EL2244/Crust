import QuantumSponge.Definitions.Constructions
import Shared.Complexity.Circuit.Bool

/-! # Boolean circuits of quasi-linear size

A circuit is given for each choice `p` of the parameters, all at once. The simulator's memory is a few lists of
`rows p` records of `width p` bits. A function is *cheap* if it has circuits of size Õ(rows · width) + O(extra). A fixed number of
cheap steps is cheap, so no gates need to be counted outside the basic rules. -/

noncomputable section
namespace QuantumSponge.Circuit
open Complexity

/-- The sizes that go with each choice of the parameters. -/
class Scale (P : Type) : Type where
  rows : P → ℕ
  width : P → ℕ
  rows_pos : ∀ p, 0 < rows p
  width_pos : ∀ p, 0 < width p
  /-- The size of a given circuit, which may be used a fixed number of times. For the simulator it undoes the padding. -/
  extra : P → ℕ := fun _ => 0

export Scale (rows width rows_pos width_pos extra)
variable {P : Type} [Scale P]

/-! ## Bounds up to logarithms -/

def logFactor (p : P) : ℕ := Nat.log 2 (rows p * width p) + 2

theorem two_le_logFactor (p : P) : 2 ≤ logFactor p := Nat.le_add_left _ _

theorem rows_lt_two_pow (p : P) : rows p < 2 ^ logFactor p :=
  ((Nat.le_mul_of_pos_right _ (width_pos p)).trans_lt (Nat.lt_pow_succ_log_self (b := 2) (by omega) _)).trans_le
    (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))

/-- f = Õ(s). -/
def Soft (s f : P → ℕ) : Prop := ∃ K : ℕ, ∀ p, f p ≤ s p * logFactor p ^ K

namespace Soft
variable {s s' f g : P → ℕ}

theorem refl : Soft s s := ⟨0, fun _ => by simp⟩

theorem mono (h : Soft s f) (le : ∀ p, g p ≤ f p) : Soft s g := h.imp fun _ h p => (le p).trans (h p)

theorem log_mul (h : Soft s f) (n : ℕ) : Soft s fun p => logFactor p ^ n * f p :=
  h.elim fun K h => ⟨K + n, fun p => (Nat.mul_le_mul_left _ (h p)).trans_eq (by ring)⟩

theorem const_mul (h : Soft s f) (n : ℕ) : Soft s fun p => n * f p :=
  (h.log_mul n).mono fun p => Nat.mul_le_mul_right _ (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (two_le_logFactor p) n))

theorem add (hf : Soft s f) (hg : Soft s g) : Soft s fun p => f p + g p := by
  obtain ⟨K, hf⟩ := hf
  obtain ⟨L, hg⟩ := hg
  refine (Soft.const_mul (f := fun p => s p * logFactor p ^ (K + L)) ⟨K + L, fun _ => le_rfl⟩ 2).mono fun p => ?_
  have grow {n} (le : n ≤ K + L) : s p * logFactor p ^ n ≤ s p * logFactor p ^ (K + L) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) le)
  exact (Nat.add_le_add ((hf p).trans (grow (by omega))) ((hg p).trans (grow (by omega)))).trans_eq (Nat.two_mul _).symm

end Soft

/-- About as long as one record. -/
abbrev Narrow (f : P → ℕ) : Prop := Soft width f

/-- f = Õ(rows · width) + O(extra). -/
def Affordable (f : P → ℕ) : Prop := ∃ (g : P → ℕ) (K : ℕ), Soft (fun p => rows p * width p) g ∧ ∀ p, f p ≤ g p + K * extra p

theorem affordable_memory : Affordable fun p : P => rows p * width p := ⟨_, 0, .refl, fun _ => Nat.le_add_right _ _⟩

theorem affordable_extra : Affordable (extra (P := P)) := ⟨_, 1, .refl, fun _ => by omega⟩

namespace Affordable
variable {f g : P → ℕ}

theorem mono : Affordable f → (∀ p, g p ≤ f p) → Affordable g
  | ⟨s, K, hs, h⟩, le => ⟨s, K, hs, fun p => (le p).trans (h p)⟩

theorem const_mul : Affordable f → ∀ n : ℕ, Affordable fun p => n * f p
  | ⟨_, K, hs, h⟩, n => ⟨_, n * K, hs.const_mul n, fun p => (Nat.mul_le_mul_left n (h p)).trans_eq (by ring)⟩

theorem add : Affordable f → Affordable g → Affordable fun p => f p + g p
  | ⟨_, K, hs, h⟩, ⟨_, L, hs', h'⟩ => ⟨_, K + L, hs.add hs', fun p => (Nat.add_le_add (h p) (h' p)).trans_eq (by ring)⟩

theorem exists_le : Affordable f → ∃ k K : ℕ, ∀ p, f p ≤ rows p * width p * logFactor p ^ k + K * extra p
  | ⟨_, K, ⟨k, hs⟩, h⟩ => ⟨k, K, fun p => (h p).trans (Nat.add_le_add_right (hs p) _)⟩

end Affordable

theorem narrow_of_le {f : P → ℕ} (h : ∀ p, f p ≤ width p) : Narrow f := Soft.refl.mono h

theorem narrow_const (n : ℕ) : Narrow fun _ : P => n := (Soft.refl.const_mul n).mono fun p => Nat.le_mul_of_pos_right _ (width_pos p)

theorem narrow_log : Narrow (logFactor (P := P)) := ((narrow_const 1).log_mul 1).mono fun _ => by simp

theorem Soft.perRow {f : P → ℕ} (h : Narrow f) : Affordable fun p => (rows p + 1) * f p := by
  obtain ⟨K, h⟩ := h
  have each : Affordable fun p => rows p * f p := ⟨fun p => rows p * f p, 0,
    ⟨K, fun p => (Nat.mul_le_mul_left _ (h p)).trans_eq (Nat.mul_assoc _ _ _).symm⟩, fun _ => Nat.le_add_right _ _⟩
  exact (each.const_mul 2).mono fun p => (Nat.mul_le_mul_right _ (by have := rows_pos p; omega)).trans_eq (Nat.mul_assoc 2 (rows p) _)

theorem Soft.affordable {f : P → ℕ} (h : Narrow f) : Affordable f := h.perRow.mono fun _ => Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

/-! ## Cheap functions -/

variable {X Y α β γ : P → Type} [∀ p, Bits (α p)] [∀ p, Bits (β p)] [∀ p, Bits (γ p)]

/-- Circuits of affordable size compute `f x` from `e x`. -/
def Cheap (e : ∀ p, X p → α p) (f : ∀ p, X p → β p) : Prop :=
  ∃ s, Affordable s ∧ ∀ p, ∃ g : α p → β p, HasCirc g (s p) ∧ ∀ x, g (e p x) = f p x

theorem isProj_bit {b : ℕ} (i : ℕ) : IsProj fun s : Word b => s.bit i := by
  by_cases h : i < b
  · simpa only [Word.bit, dite_eq_left h] using IsProj.apply (δ := fun _ : Fin b => Bit) ⟨i, h⟩
  · simpa only [Word.bit, dite_eq_right h] using IsProj.const (α := Word b) (0 : Bit)

namespace Cheap
variable {e : ∀ p, X p → α p} {f f' : ∀ p, X p → β p} {g : ∀ p, X p → γ p}

theorem refl : Cheap e e := ⟨_, affordable_memory, fun _ => ⟨_, IsProj.id.hasCirc, fun _ => rfl⟩⟩

theorem congr (h : Cheap e f) (eq : ∀ p x, f p x = f' p x) : Cheap e f' := funext₂ eq ▸ h

theorem trans (hf : Cheap e f) (hg : Cheap f g) : Cheap e g := by
  obtain ⟨s, hs, hf⟩ := hf
  obtain ⟨t, ht, hg⟩ := hg
  refine ⟨_, ht.add hs, fun p => ?_⟩
  obtain ⟨u, hu, eu⟩ := hf p
  obtain ⟨v, hv, ev⟩ := hg p
  exact ⟨_, hv.comp hu, fun x => (congrArg v (eu x)).trans (ev x)⟩

theorem comap (h : Cheap e f) (u : ∀ p, Y p → X p) : Cheap (fun p y => e p (u p y)) fun p y => f p (u p y) :=
  h.imp fun _ h => ⟨h.1, fun p => (h.2 p).imp fun _ h => ⟨h.1, fun _ => h.2 _⟩⟩

theorem map (h : Cheap e f) {u : ∀ p, β p → γ p} {s : P → ℕ} (hu : ∀ p, HasCirc (u p) (s p)) (hs : Affordable s) :
    Cheap e fun p x => u p (f p x) := h.trans ⟨s, hs, fun p => ⟨u p, hu p, fun _ => rfl⟩⟩

/-- Rewiring is free. -/
theorem wire (h : Cheap e f) (u : ∀ p, β p → γ p) (hu : ∀ p, IsProj (u p)) : Cheap e fun p x => u p (f p x) :=
  h.map (fun p => (hu p).hasCirc) affordable_memory

theorem const (b : ∀ p, β p) : Cheap e fun p _ => b p := refl.wire (fun p _ => b p) fun _ => .const _

theorem fst {f : ∀ p, X p → β p × γ p} (h : Cheap e f) : Cheap e fun p x => (f p x).1 := h.wire (fun _ y => y.1) fun _ => IsProj.id.fst

theorem snd {f : ∀ p, X p → β p × γ p} (h : Cheap e f) : Cheap e fun p x => (f p x).2 := h.wire (fun _ y => y.2) fun _ => IsProj.id.snd

theorem pair (hf : Cheap e f) (hg : Cheap e g) : Cheap e fun p x => (f p x, g p x) := by
  obtain ⟨s, hs, hf⟩ := hf
  obtain ⟨t, ht, hg⟩ := hg
  refine ⟨_, hs.add ht, fun p => ?_⟩
  obtain ⟨u, hu, eu⟩ := hf p
  obtain ⟨v, hv, ev⟩ := hg p
  exact ⟨_, hu.prodMk hv, fun x => Prod.ext (eu x) (ev x)⟩

theorem add {w : P → ℕ} {f g : ∀ p, X p → Word (w p)} (hw : Affordable w) (hf : Cheap e f) (hg : Cheap e g) :
    Cheap e fun p x => f p x + g p x :=
  (hf.pair hg).map (u := fun _ y => y.1 + y.2)
    (fun _ => ((IsProj.id.fst.hasCirc (s := 0)).add (IsProj.id.snd.hasCirc (s := 0))).mono (by simp)) hw

theorem sum {I : Type} {w : P → ℕ} {f : I → ∀ p, X p → Word (w p)} (hw : Affordable w) (h : ∀ i, Cheap e (f i)) (S : Finset I) :
    Cheap e fun p x => ∑ i ∈ S, f i p x := by
  classical
  induction S using Finset.induction_on with
  | empty => exact (const fun _ => 0).congr fun _ _ => Finset.sum_empty.symm
  | insert i S new ih => exact ((h i).add hw ih).congr fun p x => (Finset.sum_insert (f := (f · p x)) new).symm

/-- A fixed number of cheap functions. -/
theorem pi {I : Type} [Fintype I] {f : I → ∀ p, X p → β p} (h : ∀ i, Cheap e (f i)) : Cheap e fun p x i => f i p x := by
  classical
  choose s hs g hg eq using h
  refine ⟨fun p => ∑ i, s i p, ?_, fun p => ⟨fun y i => g i p y, .pi fun i => hg i p, fun x => funext fun i => eq i p x⟩⟩
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => exact affordable_memory.mono fun _ => by simp
  | insert i S new ih => exact ((hs i).add ih).mono fun _ => (Finset.sum_insert new).le

end Cheap

/-- Each of two codes is cheap to compute from the other. -/
structure Interchangeable (e : ∀ p, X p → α p) (f : ∀ p, X p → β p) : Prop where
  there : Cheap e f
  back : Cheap f e

end QuantumSponge.Circuit
