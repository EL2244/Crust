import EKEX.Cost.Sizes

/-! # Building Boolean circuits

The rules for tuples, tables, case distinctions, logic and loops. -/

noncomputable section
namespace EKEX
open Complexity
open Fintype (card)

/-- `f a`, marked to be computed by going through all values of `a`. -/
def caseOn {ν β : Type} (a : ν) (f : ν → β) : β := f a

namespace Circuit
variable {α β : Type} [Bits α] [Bits β]

/-! ## The structural rules -/

theorem mono {f : α → β} {s t : ℕ} (h : HasCirc f s) (le : s ≤ t) : HasCirc f t := h.mono le
theorem congr {f : α → β} {s : ℕ} {g : α → β} (h : HasCirc f s) (e : ∀ x, g x = f x) : HasCirc g s := h.congr e

variable {γ ι κ ν : Type} [Bits γ] [Bits ν] {s t u l m n : ℕ}

theorem const (c : β) : HasCirc (fun _ : α => c) 0 := (IsProj.const c).hasCirc
theorem input : HasCirc (fun x : α => x) 0 := IsProj.id.hasCirc
theorem first {f : α → β × γ} (h : HasCirc f s) : HasCirc (fun x => (f x).1) s := IsProj.id.fst.comp_circ h
theorem second {f : α → β × γ} (h : HasCirc f s) : HasCirc (fun x => (f x).2) s := IsProj.id.snd.comp_circ h

theorem after {g : β → γ} (hg : HasCirc g s) (f : α → β) (hf : HasCirc f t) : HasCirc (fun x => g (f x)) (s + t) := hg.comp hf

theorem share (f : α → β) (g : α × β → γ) (hf : HasCirc f s) (hg : HasCirc g t) : HasCirc (fun x => g (x, f x)) (s + t) :=
  hf.share hg

theorem table [Fintype ι] {δ : ι → Type} [∀ i, Bits (δ i)] (f : α → ∀ i, δ i) (size : card ι ≤ n)
    (h : ∀ i, HasCirc (fun x => f x i) s) : HasCirc f (n * s) := (HasCirc.pi_const h).mono (by gcongr)

theorem entry [Finite ι] {δ : ι → Type} [∀ i, Bits (δ i)] {f : α → ∀ i, δ i} (h : HasCirc f s) (i : ι) :
    HasCirc (fun x => f x i) s := (IsProj.apply i).comp_circ h

/-- Bits that have been computed may be read as an element of another type. -/
theorem recode {f : α → β} {g : α → γ} (h : HasCirc f s) (e : ∀ j, ∃ i, ∀ x, bit j (g x) = bit i (f x)) : HasCirc g s := by
  obtain ⟨n, hn, S, hS, out⟩ := h
  exact ⟨n, hn, S, hS, fun j => by obtain ⟨i, hi⟩ := e j; simpa only [hi] using out i⟩

/-! ## Tuples and tables -/

theorem fst : HasCirc (fun x : α × β => x.1) 0 := first input
theorem snd : HasCirc (fun x : α × β => x.2) 0 := second input

attribute [circuit] first second

@[circuit] theorem pair {f : α → β} {g : α → γ} (hf : HasCirc f s) (hg : HasCirc g t) : HasCirc (fun x => (f x, g x)) (s + t) :=
  hf.prodMk hg

@[circuit] theorem join [Finite ι] [Finite κ] : HasCirc (fun x : (ι → α) × (κ → α) => Sum.elim x.1 x.2) 0 :=
  (IsProj.id.fst.sumElim IsProj.id.snd).hasCirc

@[circuit] theorem cons : HasCirc (fun x : α × (Fin n → α) => Matrix.vecCons x.1 x.2) 0 := (IsProj.id.fst.cons IsProj.id.snd).hasCirc

@[circuit] theorem append : HasCirc (fun x : (Fin m → α) × (Fin n → α) => Fin.append x.1 x.2) 0 :=
  (IsProj.id.fst.append IsProj.id.snd).hasCirc

attribute [circuit] Function.comp_def Prod.swap Prod.map id Function.comp_apply Function.update_apply Pi.single_apply

/-! ## Logic -/

theorem decides_iff {P : α → Prop} [DecidablePred P] : HasCirc P s ↔ HasCirc (fun x => if P x then (1 : F2) else 0) s :=
  ⟨fun h => recode h fun _ => ⟨(), fun _ => (bit_prop () _).symm⟩, fun h => recode h fun i => ⟨(), fun _ => bit_prop i _⟩⟩

/-- Every connective is one gate. -/
theorem connective (op : Prop → Prop → Prop) {P Q : α → Prop} (hP : HasCirc P s) (hQ : HasCirc Q t) :
    HasCirc (fun x => op (P x) (Q x)) (s + t + 1) := by
  classical
  rw [decides_iff] at hP hQ ⊢
  exact (HasCirc.op (fun a b => if op (a = 1) (b = 1) then 1 else 0) hP hQ).congr fun x => by
    by_cases p : P x <;> by_cases q : Q x <;> simp [p, q]

section
variable {P Q : α → Prop} (hP : HasCirc P s) (hQ : HasCirc Q t)
include hP

@[circuit] theorem not : HasCirc (fun x => ¬P x) (s + 1) := connective (fun a _ => ¬a) hP (const True)

@[circuit] theorem decide {_ : ∀ x, Decidable (P x)} : HasCirc (fun x => Decidable.decide (P x)) s :=
  recode hP fun i => ⟨i, fun x => by rw [bit_prop, bit_bool]; simp⟩

@[circuit] theorem ite {_ : ∀ x, Decidable (P x)} {f g : α → β} (hf : HasCirc f t) (hg : HasCirc g u) (size : len β ≤ l) :
    HasCirc (fun x => if P x then f x else g x) (s + t + u + 3 * l) :=
  ((HasCirc.ite (decides_iff.1 hP) hf hg).mono (by omega)).congr fun x => by by_cases p : P x <;> simp [p]

include hQ

@[circuit] theorem and : HasCirc (fun x => P x ∧ Q x) (s + t + 1) := connective And hP hQ
@[circuit] theorem or : HasCirc (fun x => P x ∨ Q x) (s + t + 1) := connective Or hP hQ
@[circuit] theorem iff : HasCirc (fun x => P x ↔ Q x) (s + t + 1) := connective Iff hP hQ
@[circuit] theorem imp : HasCirc (fun x => P x → Q x) (s + t + 1) := connective (· → ·) hP hQ
end

theorem all_mem (T : Finset ι) {P : α → ι → Prop} (h : ∀ i ∈ T, HasCirc (fun x => P x i) s) :
    HasCirc (fun x => ∀ i ∈ T, P x i) (T.card * (s + 1)) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using const True
  | insert a T new ih =>
    simp only [Finset.forall_mem_insert] at h ⊢
    exact (and h.1 (ih h.2)).mono (by rw [Finset.card_insert_of_notMem new]; linarith)

@[circuit] theorem all [Fintype ι] {P : α → ι → Prop} (size : card ι ≤ n) (h : ∀ i, HasCirc (fun x => P x i) s) :
    HasCirc (fun x => ∀ i, P x i) (n * (s + 1)) :=
  ((all_mem .univ fun i _ => h i).mono (Nat.mul_le_mul_right _ size)).congr (by simp)

@[circuit] theorem all_lt {P : α → ℕ → Prop} (size : m ≤ n) (h : ∀ i, HasCirc (fun x => P x i) s) :
    HasCirc (fun x => ∀ i < m, P x i) (n * (s + 1)) :=
  ((all_mem (.range m) fun i _ => h i).mono (Nat.mul_le_mul_right _ (Size.card_range size))).congr (by simp)

@[circuit] theorem any [Fintype ι] {P : α → ι → Prop} (size : card ι ≤ n) (h : ∀ i, HasCirc (fun x => P x i) s) :
    HasCirc (fun x => ∃ i, P x i) (n * (s + 2) + 1) := (not (all size fun i => not (h i))).congr (by simp)

@[circuit] theorem eq [Faithful β] (size : len β ≤ l) : HasCirc (fun x : β × β => x.1 = x.2) (2 * l) := by
  classical
  exact decides_iff.2 ((fst.eqTest snd).mono (by omega))

attribute [circuit] Ne Function.Injective Function.Surjective Function.Bijective Bool.cond_eq_ite

/-! ## Case distinctions -/

@[circuit] theorem cases [Fintype ν] [Faithful ν] {a : α → ν} {f : α → ν → β} (ha : HasCirc a t) (size : card ν ≤ n)
    (sizes : len ν + 2 * len β ≤ l) (h : ∀ v, HasCirc (fun x => f x v) s) :
    HasCirc (fun x => caseOn (a x) (f x)) (t + n * (s + l)) :=
  (HasCirc.cases ha h).mono (by rw [add_assoc]; gcongr)

/-- A value of a small type can be found by testing all candidates. -/
theorem of_graph [Fintype ν] {f : α → ν} (size : card ν ≤ n) (length : len ν ≤ l) (h : ∀ v, HasCirc (fun x => f x = v) s) :
    HasCirc f (l * (n * (s + 3) + 1)) := by
  classical
  refine (HasCirc.of_bits fun j => ?_).mono (Nat.mul_le_mul_right _ length)
  refine (decides_iff.1 (any size fun v => and (h v) (const (bit j v = 1)))).congr fun x => ?_
  have : ∀ b : F2, b = if b = 1 then 1 else 0 := by decide
  simpa using this (bit j (f x))

/-- A condition that does not depend on the input. -/
@[circuit] theorem dite {c : Prop} {_ : Decidable c} {f : α → c → β} {g : α → ¬c → β} (hf : ∀ h, HasCirc (fun x => f x h) s)
    (hg : ∀ h, HasCirc (fun x => g x h) t) : HasCirc (fun x => _root_.dite c (f x) (g x)) (s + t) := by
  by_cases h : c
  · simpa only [dite_eq_left h] using (hf h).mono (Nat.le_add_right s t)
  · simpa only [dite_eq_right h] using (hg h).mono (Nat.le_add_left t s)

@[circuit] theorem side {c : ι ⊕ κ} {f : α → ι → β} {g : α → κ → β} (hf : ∀ i, HasCirc (fun x => f x i) s)
    (hg : ∀ k, HasCirc (fun x => g x k) t) : HasCirc (fun x => Sum.elim (f x) (g x) c) (s + t) :=
  match c with
  | .inl i => (hf i).mono (by omega)
  | .inr k => (hg k).mono (by omega)

@[circuit] theorem some : HasCirc (fun x : α => Option.some x) 0 :=
  recode (pair (const (1 : F2)) input) fun | .inl _ => ⟨.inl (), fun _ => rfl⟩ | .inr i => ⟨.inr i, fun _ => rfl⟩

@[circuit] theorem isSome : HasCirc (fun x : Option α => x.isSome) 0 := recode input fun _ => ⟨.inl (), by rintro (_ | _) <;> rfl⟩

@[circuit] theorem getD (size : len α ≤ l) : HasCirc (fun x : Option α × α => x.1.getD x.2) (l * 2) := by
  refine (HasCirc.of_bits fun j => ?_).mono (Nat.mul_le_mul_right _ size)
  have wire (i : Idx (Option α × α)) : HasCirc (bit i) 0 := (IsProj.id.bit i).hasCirc
  refine (HasCirc.op (· + ·) (wire (.inl (.inr j))) (.op (fun a b => (1 - a) * b) (wire (.inl (.inl ()))) (wire (.inr j)))).congr ?_
  rintro ⟨_ | a, d⟩
  · change bit j d = 0 + (1 - 0) * bit j d; ring
  · change bit j a = bit j a + (1 - 1) * bit j d; ring

@[circuit] theorem getLeft : HasCirc (fun x : α ⊕ β => x.getLeft?) 0 := recode input fun j => ⟨.inl j, fun _ => rfl⟩
@[circuit] theorem getRight : HasCirc (fun x : α ⊕ β => x.getRight?) 0 := recode input fun j => ⟨.inr j, fun _ => rfl⟩
@[circuit] theorem inl : HasCirc (fun x : α => (.inl x : α ⊕ β)) 0 := recode (pair some (const (none : Option β))) fun j => ⟨j, fun _ => rfl⟩
@[circuit] theorem inr : HasCirc (fun x : β => (.inr x : α ⊕ β)) 0 := recode (pair (const (none : Option α)) some) fun j => ⟨j, fun _ => rfl⟩

@[circuit] theorem elim_eq [Nonempty ι] (o : Option ι) (a : κ) (f : ι → κ) :
    o.elim a f = if o.isSome then f (o.getD (Classical.arbitrary ι)) else a := by cases o <;> rfl

@[circuit] theorem map_eq (o : Option ι) (f : ι → κ) : o.map f = o.elim none fun a => .some (f a) := by cases o <;> rfl
@[circuit] theorem bind_eq (o : Option ι) (f : ι → Option κ) : o.bind f = o.elim none f := by cases o <;> rfl

/-! ## Loops -/

@[circuit] theorem sum [AddCommMonoid β] {T : Finset ι} {f : α → ι → β} (add : HasCirc (fun y : β × β => y.1 + y.2) t)
    (size : T.card ≤ n) (h : ∀ i, HasCirc (fun x => f x i) s) : HasCirc (fun x => T.sum (f x)) (n * (s + t)) := by
  classical
  refine HasCirc.mono ?_ (Nat.mul_le_mul_right _ size)
  clear size
  induction T using Finset.induction_on with
  | empty => simpa using const (0 : β)
  | insert a T new ih =>
    simp only [Finset.sum_insert new, Finset.card_insert_of_notMem new]
    exact (add.comp₂ (h a) ih).mono (by linarith)

@[circuit] theorem foldl {L : List ι} {f : α → β → ι → β} {start : α → β} (hs : HasCirc start t) (size : L.length ≤ n)
    (h : ∀ i, HasCirc (fun y : α × β => f y.1 y.2 i) s) : HasCirc (fun x => L.foldl (f x) (start x)) (t + n * s) := by
  refine HasCirc.mono (s := t + L.length * s) ?_ (by gcongr)
  clear size
  induction L generalizing start t with
  | nil => simpa using hs
  | cons i L ih => exact (ih (hs.share (h i))).mono (by rw [List.length_cons]; linarith)

@[circuit] theorem _root_.EKEX.Size.finRange (h : m ≤ n) : (List.finRange m).length ≤ n := by simpa using h
@[circuit] theorem _root_.EKEX.Size.range (h : m ≤ n) : (List.range m).length ≤ n := by simpa using h
@[circuit] theorem _root_.EKEX.Size.toList {T : Finset ι} (h : T.card ≤ n) : T.toList.length ≤ n := by simpa using h

end Circuit
end EKEX
