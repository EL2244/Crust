import ConstantDepthEncryption.Background.Formulas
import Shared.Complexity.Boolean.GateSets

/-! # Putting circuits together, and turning formulas into circuits -/

noncomputable section

namespace ConstantDepthEncryption

open Complexity Cryptography

variable {X Y Z : Type} [Bits X] [Bits Y] [Bits Z] {B B' : GateSet} {f : X → Y} {w s s' d d' : ℕ}

@[simp] theorem toBits_bool (b : Bool) (i : Idx Bool) : toBits b i = b := by cases b <;> rfl

theorem hasCircuit_iff : HasCircuit B f s d ↔ ∃ F, MapInSizeDepth B F s d ∧ ∀ x, F (toBits x) = toBits (f x) :=
  ⟨fun ⟨C, kinds, size, depth, eq⟩ => ⟨_, ⟨C, kinds, size, depth, rfl⟩, eq⟩,
    fun ⟨_, ⟨C, kinds, size, depth, eval⟩, eq⟩ => ⟨C, kinds, size, depth, fun x => eval ▸ eq x⟩⟩

theorem hasCircuit_bool_iff {f : X → Bool} : HasCircuit B f s d ↔ ∃ F, InSizeDepth B F s d ∧ ∀ x, F (toBits x) = f x :=
  hasCircuit_iff.trans ⟨fun ⟨_, hF, eq⟩ => ⟨_, hF.apply (), fun x => (congrFun (eq x) ()).trans (toBits_bool _ _)⟩,
    fun ⟨_, hF, eq⟩ => ⟨_, hF, fun x => funext fun i => (eq x).trans (toBits_bool _ i).symm⟩⟩

namespace HasCircuit

theorem mono (h : HasCircuit B f s d) (larger : s ≤ s') (deeper : d ≤ d') : HasCircuit B f s' d' :=
  let ⟨C, kinds, size, depth, eq⟩ := h
  ⟨C, kinds, size.trans larger, depth.mono deeper, eq⟩

theorem mono_gates (h : HasCircuit B f s d) (sub : ∀ g, B g → B' g) : HasCircuit B' f s d :=
  let ⟨C, kinds, rest⟩ := h
  ⟨C, fun j => sub _ (kinds j), rest⟩

theorem congr {g : X → Y} (h : HasCircuit B f s d) (eq : ∀ x, g x = f x) : HasCircuit B g s d := (funext eq : g = f) ▸ h

/-- Copying bits and constants takes no gates. -/
theorem wiring (h : IsProj f := by fun_prop) : HasCircuit B f s d := by
  choose source eq using fun j => mem_inputs_iff.1 (h j)
  refine hasCircuit_iff.2 ⟨_, .wiring fun j => (source j).map id (· = 1), fun x => funext fun j => ?_⟩
  rw [toBits, ← congrFun (eq j) x]
  cases source j <;> rfl

theorem comp {g : Y → Z} (hg : HasCircuit B g s' d') (hf : HasCircuit B f s d) :
    HasCircuit B (fun x => g (f x)) (s + s') (d + d') :=
  let ⟨_, hF, eqF⟩ := hasCircuit_iff.1 hf
  let ⟨_, hG, eqG⟩ := hasCircuit_iff.1 hg
  hasCircuit_iff.2 ⟨_, hG.comp hF, fun x => by rw [eqF, eqG]⟩

theorem comp_wiring (hf : HasCircuit B f s d) (g : Z → X) (hg : IsProj g := by fun_prop) :
    HasCircuit B (fun z => f (g z)) s d := (hf.comp (wiring (s := 0) (d := 0) hg)).mono (by omega) (by omega)

theorem prodMk {g : X → Z} (hf : HasCircuit B f s d) (hg : HasCircuit B g s' d) :
    HasCircuit B (fun x => (f x, g x)) (s + s') d := by
  obtain ⟨F, hF, eqF⟩ := hasCircuit_iff.1 hf
  obtain ⟨G, hG, eqG⟩ := hasCircuit_iff.1 hg
  refine hasCircuit_iff.2 ⟨_, hF.sumElim hG, fun x => funext ?_⟩
  rintro (j | j)
  exacts [congrFun (eqF x) j, congrFun (eqG x) j]

theorem pi {ι : Type} [Finite ι] {A : ι → Type} [∀ i, Bits (A i)] {f : X → ∀ i, A i}
    (h : ∀ i, HasCircuit B (fun x => f x i) s d) : HasCircuit B f (Nat.card ι * s) d := by
  have := Fintype.ofFinite ι
  choose F hF eq using fun i => hasCircuit_iff.1 (h i)
  exact hasCircuit_iff.2 ⟨_, (MapInSizeDepth.sigma hF).mono (by simp) le_rfl, fun x => funext fun j => congrFun (eq j.1 x) j.2⟩

end HasCircuit

theorem InAC0.mono (h : InAC0 f s d) (larger : s ≤ s') (deeper : d ≤ d') : InAC0 f s' d' :=
  let ⟨C, kinds, size, depth, eq⟩ := h
  ⟨C, kinds, size.trans larger, depth.mono deeper, eq⟩

theorem InAC0.hasCircuit (h : InAC0 f s d) : HasCircuit .andOr f s d :=
  let ⟨C, kinds, size, rest⟩ := h
  ⟨C, kinds, by omega, rest⟩

/-- Gates with few inputs have few wires. -/
theorem HasCircuit.inAC0 (h : HasCircuit (.fanIn .andOr w) f s d) : InAC0 f (s * (w + 1)) d := by
  obtain ⟨C, kinds, size, rest⟩ := h
  have wires : C.wires ≤ C.size * w := C.wires_eq_sum.trans_le ((Finset.sum_le_sum fun j _ => (kinds j).2).trans (by simp))
  have := Nat.mul_le_mul_right w size
  exact ⟨C, fun j => (kinds j).1, by rw [Nat.mul_succ]; omega, rest⟩

theorem RandomInAC0.mono {f : X → Law Y} (h : RandomInAC0 f s d) (larger : s ≤ s') (deeper : d ≤ d') : RandomInAC0 f s' d' :=
  let ⟨r, few, g, hg, eq⟩ := h
  ⟨r, few.trans larger, g, hg.mono larger deeper, eq⟩

theorem SchemeInAC0.mono {E : Encryption X Y Bool Z} (h : SchemeInAC0 E s d) (larger : s ≤ s') (deeper : d ≤ d') :
    SchemeInAC0 E s' d' :=
  ⟨h.gen.mono larger deeper, h.enc.mono larger deeper, h.dec.mono larger deeper, by have := h.short; omega⟩

/-! ## From formulas to circuits -/

/-- One gate outputs `t` exactly when its inputs spell a given string. -/
private theorem exists_gate {ι : Type} [Fintype ι] (narrow : Fintype.card ι ≤ w) (string : ι → Bool) (t : Bool) :
    ∃ G, InSizeDepth (.fanIn .andOr w) G 1 1 ∧ ∀ y, (∀ i, y i = string i) ↔ G y = t := by
  let e := Fintype.equivFin ι
  let g : Gate := ⟨Fintype.card ι, fun y => (!t) ^^ decide (∀ j, y j = string (e.symm j))⟩
  refine ⟨_, (InSizeDepth.gate (g := g) ⟨GateSet.andOr_iff.2 ⟨_, _, fun _ => rfl⟩, narrow⟩).rename e.symm, fun y => ?_⟩
  rw [e.symm.surjective.forall]
  cases t <;> simp [g]

/-- A circuit signals the property by the bit `t`. Once there is a gate to absorb a negation, `t` is ours to choose. -/
private theorem Shallow.exists_circuit {P : X → Prop} (h : Shallow w d P) (two : 2 ≤ w) (wanted : Bool) :
    ∃ t F, (0 < d → t = wanted) ∧ InSizeDepth (.fanIn .andOr w) F ((w + 1) ^ d) d ∧ ∀ x, P x ↔ F (toBits x) = t := by
  have pos (d : ℕ) : 1 ≤ (w + 1) ^ d := Nat.one_le_pow _ _ w.succ_pos
  induction h generalizing wanted with
  | @input d i =>
    rcases d.eq_zero_or_pos with rfl | deep
    · exact ⟨true, _, nofun, .input i, by simp [toBits]⟩
    obtain ⟨G, hG, iff⟩ := exists_gate (ι := Unit) (w := w) (by simp; omega) (fun _ => true) wanted
    exact ⟨wanted, _, fun _ => rfl, (hG.rename fun _ => i).mono (pos d) deep, fun x => by simp [← iff, toBits]⟩
  | const p =>
    classical
    exact ⟨wanted, _, fun _ => rfl, .const (if p then wanted else !wanted), by simp⟩
  | not _ ih =>
    obtain ⟨t, F, sign, hF, iff⟩ := ih (!wanted)
    exact ⟨!t, F, fun deep => by simp [sign deep], hF, fun x => by simp [iff, Bool.eq_not]⟩
  | @gate d ι _ P narrow _ ih =>
    have := Fintype.ofFinite ι
    have narrow : Fintype.card ι ≤ w := by rw [← Nat.card_eq_fintype_card]; omega
    choose t F _ hF iff using fun i => ih i true
    obtain ⟨G, hG, top⟩ := exists_gate narrow t wanted
    refine ⟨wanted, _, fun _ => rfl, (hG.comp (.pi (F := fun x i => F i x) hF)).mono ?_ le_rfl, fun x => by simp [← top, iff]⟩
    rw [pow_succ', Nat.succ_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ narrow) (pos d)

theorem ShallowMap.inAC0 (h : ShallowMap w d f) (two : 2 ≤ w) (deep : 0 < d) : InAC0 f (len Y * (w + 1) ^ (d + 1)) d := by
  choose t F sign hF iff using fun j => (h j).exists_circuit two true
  have : HasCircuit (.fanIn .andOr w) f (len Y * (w + 1) ^ d) d :=
    hasCircuit_iff.2 ⟨fun x j => F j x, (MapInSizeDepth.pi hF).mono (by rw [card_idx]) le_rfl, fun x => funext fun j => by
      simp [toBits, iff, sign j deep]⟩
  simpa only [pow_succ, mul_assoc] using this.inAC0

end ConstantDepthEncryption
