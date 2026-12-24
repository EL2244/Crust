import Superlinear.Gates.Strings
import Superlinear.Gates.Tactic

/-! # The gates needed for wiring, tests and bitwise operations (Lemma A.1)

Each rule gives the size of an expression from the sizes of its parts. The tactic `gates` applies them, as in the
example at the end of the file. -/

noncomputable section
namespace Superlinear
open Complexity Finset

/-- Writes out the lengths of types and the sizes of index sets. -/
macro "lengths" place:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| try simp only [len_F2, len_bool, len_prop, len_unit, len_prod, len_word, len_fun, card_word,
    Fintype.card_fin, Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, Finset.card_range, Finset.card_univ,
    Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.mul_one, Nat.zero_max, Nat.max_zero, Nat.max_self] $[$place]?)

/-- Proves `HasCirc f s` by counting the gates in the expression for `f`. -/
syntax "gates" (" [" term,* "]")? : tactic

macro_rules
  | `(tactic| gates) => `(tactic| gates [])
  | `(tactic| gates [$facts,*]) =>
    `(tactic| focus (find_circuit [$facts,*]; first | with_reducible exact Nat.le_refl _ | (lengths <;> try omega)))

namespace Circ
variable {α β γ ι κ : Type} [Bits α] [Bits β] [Bits γ] {s t u n m : ℕ}

/-! ## Wiring costs nothing -/

protected theorem id : HasCirc (fun x : α => x) 0 := IsProj.id.hasCirc

theorem const (y : β) : HasCirc (fun _ : α => y) 0 := (IsProj.const y).hasCirc

/-- Every bit of `g` is a bit of `f`. -/
theorem rewire {f : α → β} {g : α → γ} (hf : HasCirc f s) (h : ∀ j, ∃ i, ∀ x, bit j (g x) = bit i (f x)) :
    HasCirc g s := by
  obtain ⟨n, hn, S, hS, outputs⟩ := hf
  refine ⟨n, hn, S, hS, fun j => ?_⟩
  obtain ⟨i, hi⟩ := h j
  rw [funext hi]
  exact outputs i

theorem entry [Finite ι] {δ : ι → Type} [∀ i, Bits (δ i)] {f : α → ∀ i, δ i} (h : HasCirc f s) (i : ι) :
    HasCirc (fun x => f x i) s := (IsProj.apply i).comp_circ h

theorem reindex [Finite ι] [Finite κ] {f : α → ι → β} (h : HasCirc f s) (r : κ → ι) :
    HasCirc (fun x i => f x (r i)) s :=
  rewire h fun j => ⟨⟨r j.1, j.2⟩, fun _ => rfl⟩

@[gate_rule] theorem compose [Finite ι] [Finite κ] {f : α → ι → β} {r : κ → ι} (h : HasCirc f s) :
    HasCirc (fun x => f x ∘ r) s := reindex h r

@[gate_rule] theorem fst {f : α → β × γ} (h : HasCirc f s) : HasCirc (fun x => (f x).1) s := IsProj.id.fst.comp_circ h

@[gate_rule] theorem snd {f : α → β × γ} (h : HasCirc f s) : HasCirc (fun x => (f x).2) s := IsProj.id.snd.comp_circ h

@[gate_rule] protected theorem bit {f : α → β} {j : Idx β} (h : HasCirc f s) : HasCirc (fun x => bit j (f x)) s :=
  rewire h fun _ => ⟨j, fun _ => rfl⟩

@[gate_rule] protected theorem bits {f : α → β} (h : HasCirc f s) : HasCirc (fun x => bits (f x)) s := hasCirc_bits.2 h

@[gate_rule] protected theorem ofBits {δ : Type} [Strings δ] {f : α → Idx δ → F2} (h : HasCirc f s) :
    HasCirc (fun x => ofBits δ (f x)) s := rewire h fun j => ⟨⟨j, ()⟩, fun _ => bit_ofBits _ _⟩

@[gate_rule] protected theorem recode {δ : Type} [Strings δ] {f : α → β} (h : HasCirc f s) :
    HasCirc (fun x => recode δ (f x)) s := isProj_recode.comp_circ h

@[gate_rule] theorem cons {f : α → β} {g : α → Fin n → β} (hf : HasCirc f s) (hg : HasCirc g t) :
    HasCirc (fun x => (Fin.cons (f x) (g x) : Fin (n + 1) → β)) (s + t) :=
  (IsProj.cons IsProj.id.fst IsProj.id.snd).comp_circ (hf.prodMk hg)

@[gate_rule] theorem snoc {f : α → Fin n → β} {g : α → β} (hf : HasCirc f s) (hg : HasCirc g t) :
    HasCirc (fun x => (Fin.snoc (f x) (g x) : Fin (n + 1) → β)) (s + t) :=
  (IsProj.snoc IsProj.id.fst IsProj.id.snd).comp_circ (hf.prodMk hg)

@[gate_rule] theorem append {f : α → Fin m → β} {g : α → Fin n → β} (hf : HasCirc f s) (hg : HasCirc g t) :
    HasCirc (fun x => Fin.append (f x) (g x)) (s + t) :=
  (IsProj.append IsProj.id.fst IsProj.id.snd).comp_circ (hf.prodMk hg)

@[gate_rule] theorem sumElim [Finite ι] [Finite κ] {f : α → ι → β} {g : α → κ → β} (hf : HasCirc f s)
    (hg : HasCirc g t) : HasCirc (fun x => Sum.elim (f x) (g x)) (s + t) :=
  (IsProj.sumElim IsProj.id.fst IsProj.id.snd).comp_circ (hf.prodMk hg)

/-- A case distinction that does not depend on the input. -/
@[gate_rule] theorem fixed_ite {P : Prop} {_ : Decidable P} {f g : α → β} (hf : HasCirc f s) (hg : HasCirc g t) :
    HasCirc (fun x => if P then f x else g x) (max s t) := by
  by_cases h : P
  · exact (hf.congr fun _ => ite_eq_left h).mono (le_max_left _ _)
  · exact (hg.congr fun _ => ite_eq_right h).mono (le_max_right _ _)

@[gate_rule] theorem fixed_dite {P : Prop} {_ : Decidable P} {f : α → P → β} {g : α → ¬P → β}
    (hf : ∀ h, HasCirc (fun x => f x h) s) (hg : ∀ h, HasCirc (fun x => g x h) t) :
    HasCirc (fun x => if h : P then f x h else g x h) (max s t) := by
  by_cases h : P
  · exact ((hf h).congr fun _ => dite_eq_left h).mono (le_max_left _ _)
  · exact ((hg h).congr fun _ => dite_eq_right h).mono (le_max_right _ _)

/-! ## Arithmetic modulo 2 -/

attribute [gate_rule] HasCirc.prodMk HasCirc.add HasCirc.mul HasCirc.smul HasCirc.sum HasCirc.prod

@[gate_rule] protected theorem dotProduct [Fintype ι] {f g : α → ι → F2} (hf : HasCirc f s) (hg : HasCirc g t) :
    HasCirc (fun x => f x ⬝ᵥ g x) (s + t + 2 * Fintype.card ι) :=
  HasCirc.comp₂ (φ := fun a b : ι → F2 => ∑ i, a i * b i) (by gates) hf hg

/-! ## Tests -/

variable {P Q : α → Prop}

theorem of_iff (hP : HasCirc P s) (h : ∀ x, Q x ↔ P x) : HasCirc Q s := hP.congr fun x => propext (h x)

@[gate_rule] theorem indicator {_ : ∀ x, Decidable (P x)} (h : HasCirc P s) :
    HasCirc (fun x => if P x then (1 : F2) else 0) s :=
  rewire h fun _ => ⟨(), fun _ => @if_congr F2 _ _ _ (Classical.propDecidable _) _ _ _ _ Iff.rfl rfl rfl⟩

theorem of_indicator {_ : ∀ x, Decidable (P x)} (h : HasCirc (fun x => if P x then (1 : F2) else 0) s) : HasCirc P s :=
  rewire h fun _ => ⟨(), fun _ => @if_congr F2 _ _ (Classical.propDecidable _) _ _ _ _ _ Iff.rfl rfl rfl⟩

@[gate_rule] theorem eq_one {f : α → F2} (h : HasCirc f s) : HasCirc (fun x => f x = 1) s :=
  of_indicator (h.congr fun x => (F2.eq_ite (f x)).symm)

@[gate_rule] protected theorem eq_true {f : α → Bool} (h : HasCirc f s) : HasCirc (fun x => f x = true) s :=
  of_indicator (Circ.bit (j := ()) h)

@[gate_rule] protected theorem decide {_ : ∀ x, Decidable (P x)} (h : HasCirc P s) :
    HasCirc (fun x => decide (P x)) s :=
  rewire (indicator h) fun _ => ⟨(), fun _ => if_congr decide_eq_true_iff rfl rfl⟩

/-- A multiplexer takes three gates for each bit. -/
@[gate_rule] protected theorem ite {_ : ∀ x, Decidable (P x)} {f g : α → β} (hP : HasCirc P u) (hf : HasCirc f s)
    (hg : HasCirc g t) : HasCirc (fun x => if P x then f x else g x) (u + s + t + 3 * len β) :=
  (HasCirc.ite (c := fun x => if P x then 1 else 0) (indicator hP) hf hg).congr fun x => by
    by_cases h : P x <;> simp [h]

/-- Any connective is one gate. -/
theorem connective (op : Prop → Prop → Prop) (hP : HasCirc P s) (hQ : HasCirc Q t) :
    HasCirc (fun x => op (P x) (Q x)) (s + t + 1) := by
  classical
  have gate := HasCirc.op (f := fun x => if P x then 1 else 0) (g := fun x => if Q x then 1 else 0)
    (fun a b => if op (a = 1) (b = 1) then 1 else 0) (indicator hP) (indicator hQ)
  have isOne (R : Prop) : (if R then (1 : F2) else 0) = 1 ↔ R := by by_cases h : R <;> simp [h]
  exact of_iff (eq_one gate) fun x => by rw [isOne, isOne, isOne]

@[gate_rule] protected theorem not (h : HasCirc P s) : HasCirc (fun x => ¬P x) (s + 1) :=
  connective (fun a _ => ¬a) h (const True)

@[gate_rule] protected theorem and (hP : HasCirc P s) (hQ : HasCirc Q t) : HasCirc (fun x => P x ∧ Q x) (s + t + 1) :=
  connective And hP hQ

@[gate_rule] protected theorem or (hP : HasCirc P s) (hQ : HasCirc Q t) : HasCirc (fun x => P x ∨ Q x) (s + t + 1) :=
  connective Or hP hQ

@[gate_rule] protected theorem iff (hP : HasCirc P s) (hQ : HasCirc Q t) : HasCirc (fun x => P x ↔ Q x) (s + t + 1) :=
  connective Iff hP hQ

@[gate_rule] theorem imp (hP : HasCirc P s) (hQ : HasCirc Q t) : HasCirc (fun x => P x → Q x) (s + t + 1) :=
  connective (· → ·) hP hQ

@[gate_rule] protected theorem eq [Faithful β] {f g : α → β} (hf : HasCirc f s) (hg : HasCirc g t) :
    HasCirc (fun x => f x = g x) (s + t + 2 * len β) := by
  classical
  exact of_indicator (hf.eqTest hg)

@[gate_rule] protected theorem ne [Faithful β] {f g : α → β} (hf : HasCirc f s) (hg : HasCirc g t) :
    HasCirc (fun x => f x ≠ g x) (s + t + 2 * len β + 1) := Circ.not (Circ.eq hf hg)

variable {R : α → ι → Prop} {S : Finset ι}

@[gate_rule] theorem all_mem (h : ∀ i ∈ S, HasCirc (fun x => R x i) s) :
    HasCirc (fun x => ∀ i ∈ S, R x i) (S.card * (s + 1)) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact (of_iff (const True) (by simp)).mono (Nat.zero_le _)
  | insert i S hi ih =>
    refine (of_iff (Circ.and (h i (by simp)) (ih fun j hj => h j (by simp [hj]))) (by simp)).mono ?_
    rw [card_insert_of_notMem hi, Nat.succ_mul S.card]
    omega

@[gate_rule] theorem all [Fintype ι] (h : ∀ i, HasCirc (fun x => R x i) s) :
    HasCirc (fun x => ∀ i, R x i) (Fintype.card ι * (s + 1)) := of_iff (all_mem (S := univ) fun i _ => h i) (by simp)

@[gate_rule] theorem any_mem (h : ∀ i ∈ S, HasCirc (fun x => R x i) s) :
    HasCirc (fun x => ∃ i ∈ S, R x i) (S.card * (s + 2) + 1) :=
  of_iff (Circ.not (all_mem fun i hi => Circ.not (h i hi))) (by simp)

@[gate_rule] theorem any [Fintype ι] (h : ∀ i, HasCirc (fun x => R x i) s) :
    HasCirc (fun x => ∃ i, R x i) (Fintype.card ι * (s + 2) + 1) :=
  of_iff (any_mem (S := univ) fun i _ => h i) (by simp)

/-- All marked entries of a list are compared with one value of `f`. The tactic sees that `f` is needed only once. -/
example (k n : ℕ) (f : Word k → Word k) (hf : HasCirc f s) :
    HasCirc (fun x : Word k × (Fin n → Bool × Word k) => ∀ i, (x.2 i).1 → f x.1 = (x.2 i).2)
      (s + n * (2 * k + 1 + 1)) := by
  gates

end Circ
end Superlinear
