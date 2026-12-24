import SearchToDecision.Circuits.Composition

/-!
# Computations of polynomial size

Let `d` bound the dimensions of the matrices, the size of the field and the length of its elements. We write `M.Poly f e` if
`f` has a circuit of size `d^e` that does not call the oracle. Each way of combining circuits raises the exponent by one or
two, and Lean keeps the count. A computation whose exponent is at most 40 is one operation of the machine.
-/

noncomputable section
namespace SearchToDecision
open Complexity
open Fintype (card)

namespace Machine
variable {F α β γ δ τ : Type} [Fintype F] [Bits F] [Bits α] [Bits β] [Bits γ] [Bits δ] (M : Machine F)

/-- The base `d` of the polynomial bounds. -/
def size : ℕ := M.width + card F + len F

theorem unit_eq : M.unit = M.size ^ 40 := by unfold unit; rfl

theorem card_le_size : card F ≤ M.size := by unfold size; omega

theorem len_le_size : len F ≤ M.size := by unfold size; omega

variable (τ) in
theorem le_size [Fintype τ] [fits : M.Fits τ] : card τ ≤ M.size := fits.card_le.trans (by unfold size; omega)

/-- `f` has a circuit of size `d^e` that does not call the oracle. -/
structure Poly (f : α → β) (e : ℕ) : Prop where
  hasCirc : HasCirc f (M.size ^ e)

theorem three_le_size [Nontrivial F] : 3 ≤ M.size := by
  have := M.faithful
  have two : 1 < card F := Fintype.one_lt_card
  have one : len F ≠ 0 := fun empty => by
    have := card_le_two_pow_len (α := F)
    rw [empty] at this
    omega
  unfold size
  omega

namespace Poly
variable {M} {a b c : ℕ} {f : α → β}

/-! ## Wiring is free -/

theorem congr {g : α → β} (hf : M.Poly f a) (same : ∀ x, g x = f x) : M.Poly g a := ⟨hf.hasCirc.congr same⟩

theorem wiring (hf : IsProj f) : M.Poly f 0 := ⟨hf.hasCirc⟩

protected theorem id : M.Poly (fun x : α => x) 0 := wiring .id

theorem const (b : β) : M.Poly (fun _ : α => b) 0 := wiring (.const b)

theorem then_wiring {g : β → γ} (hf : M.Poly f a) (hg : IsProj g) : M.Poly (fun x => g (f x)) a := ⟨hg.comp_circ hf.hasCirc⟩

theorem after_wiring {g : γ → α} (hf : M.Poly f a) (hg : IsProj g) : M.Poly (fun x => f (g x)) a := ⟨hf.hasCirc.comp_proj hg⟩

theorem fst {f : α → β × γ} (hf : M.Poly f a) : M.Poly (fun x => (f x).1) a := hf.then_wiring IsProj.id.fst

theorem snd {f : α → β × γ} (hf : M.Poly f a) : M.Poly (fun x => (f x).2) a := hf.then_wiring IsProj.id.snd

theorem apply [Finite τ] {f : α → τ → β} (hf : M.Poly f a) (i : τ) : M.Poly (fun x => f x i) a := hf.then_wiring (.apply i)

/-! ## Composition and repetition -/

theorem pi [Fintype τ] [M.Fits τ] {f : α → τ → β} (hf : ∀ i, M.Poly (fun x => f x i) a) : M.Poly f (a + 1) :=
  ⟨(HasCirc.pi_const fun i => (hf i).hasCirc).mono (by grw [M.le_size τ, pow_succ'])⟩

/-- A loop that makes one step for each element of `τ`. -/
theorem foldr [Fintype τ] [M.Fits τ] {step : α → τ → β → β} (hstep : ∀ i, M.Poly (fun x : α × β => step x.1 i x.2) a)
    (start : β) : M.Poly (fun x => Finset.univ.toList.foldr (step x) start) (a + 1) := by
  have unrolled (l : List τ) : HasCirc (fun x => l.foldr (step x) start) (l.length * M.size ^ a) := by
    induction l with
    | nil => exact (IsProj.const start).hasCirc
    | cons i l ih => exact (ih.share (hstep i).hasCirc).mono (Nat.succ_mul ..).ge
  exact ⟨(unrolled _).mono (by grw [Finset.length_toList, Finset.card_univ, M.le_size τ, pow_succ'])⟩

variable [Nontrivial F]

theorem mono (hf : M.Poly f a) (le : a ≤ b := by first | decide | omega) : M.Poly f b :=
  ⟨hf.hasCirc.mono (Nat.pow_le_pow_right (by have := M.three_le_size; omega) le)⟩

/-- A computation of polynomial size is one operation. -/
theorem computes (hf : M.Poly f a) (le : a ≤ 40 := by first | decide | omega) : M.Computes f 1 :=
  .of_hasCirc (hf.mono le).hasCirc (by rw [unit_eq, one_mul])

/-- Three circuits together need an exponent that is larger by one. -/
theorem of_three {e : ℕ} (hf : HasCirc f (M.size ^ a + M.size ^ b + M.size ^ c)) (le : a ≤ e ∧ b ≤ e ∧ c ≤ e) :
    M.Poly f (e + 1) := by
  have three := M.three_le_size
  have ha := Nat.pow_le_pow_right (show 0 < M.size by omega) le.1
  have hb := Nat.pow_le_pow_right (show 0 < M.size by omega) le.2.1
  have hc := Nat.pow_le_pow_right (show 0 < M.size by omega) le.2.2
  exact ⟨hf.mono (le_trans (by omega) (Nat.mul_le_mul_left (M.size ^ e) three))⟩

theorem comp {g : β → γ} (hg : M.Poly g a) (hf : M.Poly f b) : M.Poly (fun x => g (f x)) (max a b + 1) :=
  of_three (c := 0) ((hg.hasCirc.comp hf.hasCirc).mono (Nat.le_add_right ..)) (by omega)

theorem pair {g : α → γ} (hf : M.Poly f a) (hg : M.Poly g b) : M.Poly (fun x => (f x, g x)) (max a b + 1) :=
  of_three (c := 0) ((hf.hasCirc.prodMk hg.hasCirc).mono (Nat.le_add_right ..)) (by omega)

theorem comp₂ (φ : β → γ → δ) {g : α → γ} (hφ : M.Poly (fun x : β × γ => φ x.1 x.2) c) (hf : M.Poly f a) (hg : M.Poly g b) :
    M.Poly (fun x => φ (f x) (g x)) (max c (max a b) + 1) :=
  of_three (hφ.hasCirc.comp₂ hf.hasCirc hg.hasCirc) (by omega)

/-! ## Arithmetic in the field -/

/-- Any operation on two field elements can be looked up in a table. -/
protected theorem table (φ : F × F → F) : M.Poly φ 5 := by
  have := M.faithful
  refine ⟨(HasCirc.table φ).mono ?_⟩
  calc card (F × F) * (len (F × F) + 2 * len F) = 2 ^ 2 * card F ^ 2 * len F := by rw [Fintype.card_prod, len_prod]; ring
    _ ≤ M.size ^ 2 * M.size ^ 2 * M.size := by gcongr; exacts [Nat.le_of_succ_le M.three_le_size, M.card_le_size, M.len_le_size]
    _ = M.size ^ 5 := by ring

theorem op (φ : F → F → F) {f g : α → F} (hf : M.Poly f a) (hg : M.Poly g b) :
    M.Poly (fun x => φ (f x) (g x)) (max 5 (max a b) + 1) :=
  comp₂ φ (.table _) hf hg

theorem sum [AddCommMonoid F] [Fintype τ] [M.Fits τ] {f : τ → α → F} (hf : ∀ i, M.Poly (f i) a) :
    M.Poly (fun x => ∑ i, f i x) (max 5 a + 2) := by
  have step (i : τ) : M.Poly (fun x : α × F => f i x.1 + x.2) (max 5 a + 1) :=
    (op (· + ·) ((hf i).after_wiring IsProj.id.fst) Poly.id.snd).mono
  refine (foldr (step := fun x i b => f i x + b) step 0).congr fun x => ?_
  rw [← Finset.sum_map_toList, List.sum_eq_foldr, List.foldr_map]

end Poly
end Machine

end SearchToDecision
