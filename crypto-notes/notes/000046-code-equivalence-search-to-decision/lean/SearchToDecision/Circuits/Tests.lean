import SearchToDecision.Circuits.Matrices
import SearchToDecision.Circuits.Counting

/-!
# Tests of polynomial size

The conditions that a circuit of polynomial size can test are closed under the connectives, under quantifiers over rows or
columns, and under counting.
-/

noncomputable section
namespace SearchToDecision
open Complexity Matrix
open Fintype (card)
open scoped Finset

namespace Machine
variable {F α β τ ρ ι : Type} [Fintype F] [Bits F] [Bits α] [Bits β] [Fintype τ] [Fintype ρ] [Fintype ι]

/-- A circuit of size `d^e` tests the condition `p`. -/
structure Decides (M : Machine F) (p : α → Prop) (e : ℕ) : Prop where
  exists_test : ∃ f : α → Bool, M.Poly f e ∧ ∀ x, f x = true ↔ p x

variable {M : Machine F} {a b c : ℕ} {p q : α → Prop}

theorem Poly.isTrue {f : α → Bool} (hf : M.Poly f a) : M.Decides (fun x => f x = true) a := ⟨f, hf, fun _ => .rfl⟩

namespace Decides

theorem poly [DecidablePred p] (hp : M.Decides p a) : M.Poly (fun x => decide (p x)) a := by
  obtain ⟨f, hf, tests⟩ := hp
  exact hf.congr fun x => by simp [← tests]

theorem congr (hp : M.Decides p a) (same : ∀ x, q x ↔ p x) : M.Decides q a :=
  funext (fun x => propext (same x)) ▸ hp

theorem const (P : Prop) : M.Decides (fun _ : α => P) 0 := by
  classical
  exact ⟨_, .const (decide P), by simp⟩

variable [Nontrivial F]

theorem mono (hp : M.Decides p a) (le : a ≤ b := by first | decide | omega) : M.Decides p b := by
  obtain ⟨f, hf, tests⟩ := hp
  exact ⟨f, hf.mono le, tests⟩

theorem comp {g : β → α} (hp : M.Decides p a) (hg : M.Poly g b) : M.Decides (fun x => p (g x)) (max a b + 1) := by
  obtain ⟨f, hf, tests⟩ := hp
  exact ⟨_, hf.comp hg, fun _ => tests _⟩

/-- Any connective. -/
theorem connective (op : Prop → Prop → Prop) (hp : M.Decides p a) (hq : M.Decides q b) :
    M.Decides (fun x => op (p x) (q x)) (max a b + 1) := by
  classical
  let gate (u v : Bool) : Bool := decide (op (u = true) (v = true))
  exact ⟨_, (Poly.comp₂ (c := 0) gate ⟨hasCirc_gate gate⟩ hp.poly hq.poly).mono, by simp [gate]⟩

protected theorem and (hp : M.Decides p a) (hq : M.Decides q b) : M.Decides (fun x => p x ∧ q x) (max a b + 1) :=
  connective And hp hq

theorem imp (hp : M.Decides p a) (hq : M.Decides q b) : M.Decides (fun x => p x → q x) (max a b + 1) :=
  connective (fun P Q => P → Q) hp hq

protected theorem not (hp : M.Decides p a) : M.Decides (fun x => ¬p x) (a + 1) := (hp.imp (const False)).mono

/-- At least `t` of the conditions hold. -/
theorem le_card [M.Fits τ] {p : τ → α → Prop} [∀ i x, Decidable (p i x)] (hp : ∀ i, M.Decides (p i) a) (t : ℕ) :
    M.Decides (fun x => t ≤ #{i | p i x}) (max 5 a + 2) := by
  have count : M.Poly (fun b : τ → Bool => decide (t ≤ #{i | b i})) 6 :=
    ⟨(hasCirc_le_ones t).mono (Nat.mul_le_mul (show 84 ≤ M.size ^ 5 by grw [← M.three_le_size]; decide) (M.le_size τ))⟩
  exact ⟨_, (count.comp (Poly.pi (f := fun x i => decide (p i x)) fun i => (hp i).poly)).mono, by simp⟩

theorem any [M.Fits τ] {p : τ → α → Prop} (hp : ∀ i, M.Decides (p i) a) : M.Decides (fun x => ∃ i, p i x) (max 5 a + 2) := by
  classical
  exact (le_card hp 1).congr fun x => by simp [Finset.filter_nonempty_iff]

theorem all [M.Fits τ] {p : τ → α → Prop} (hp : ∀ i, M.Decides (p i) a) : M.Decides (fun x => ∀ i, p i x) (max 5 a + 2) := by
  classical
  refine (le_card hp (card τ)).congr fun x => ?_
  rw [(Finset.card_le_univ _).ge_iff_eq, Finset.card_eq_iff_eq_univ]
  simp

end Decides

/-! ## Comparing and choosing field elements and matrices -/

variable [Nontrivial F]

theorem Poly.eq {f g : α → F} (hf : M.Poly f a) (hg : M.Poly g b) : M.Decides (fun x => f x = g x) (max 5 (max a b) + 2) := by
  classical
  have := M.faithful
  have compare : M.Poly (fun x : F × F => decide (x.1 = x.2)) 2 :=
    ⟨(HasCirc.decideEq (s := 0) (t := 0) IsProj.id.fst.hasCirc IsProj.id.snd.hasCirc).mono
      (by nlinarith [M.three_le_size, M.len_le_size])⟩
  exact ⟨_, (compare.comp (hf.pair hg)).mono, by simp⟩

theorem Decides.ite [DecidablePred p] {f g : α → F} (hp : M.Decides p c) (hf : M.Poly f a) (hg : M.Poly g b) :
    M.Poly (fun x => if p x then f x else g x) (max (max 5 c) (max a b) + 3) := by
  have choose : M.Poly (fun x : F2 × F × F => if x.1 = 1 then x.2.1 else x.2.2) 2 :=
    ⟨(HasCirc.ite (u := 0) (s := 0) (t := 0) IsProj.id.fst.hasCirc IsProj.id.snd.fst.hasCirc IsProj.id.snd.snd.hasCirc).mono
      (by nlinarith [M.three_le_size, M.len_le_size])⟩
  exact .congr (choose.comp (.pair ⟨hp.poly.hasCirc.ofBool⟩ (hf.pair hg))).mono fun x => by simp

variable [M.Fits ρ] [M.Fits ι] {A B : α → Matrix ρ ι F}

theorem Poly.matrix_eq (hA : M.Poly A a) (hB : M.Poly B b) : M.Decides (fun x => A x = B x) (max 10 (max a b) + 2) := by
  have entries : M.Decides (fun x : Matrix ρ ι F × Matrix ρ ι F => ∀ i j, x.1 i j = x.2 i j) 11 :=
    Decides.all (a := 9) fun i => .all (a := 7) fun j => ((Poly.id.fst.entry i j).eq (Poly.id.snd.entry i j)).mono
  exact Decides.congr (entries.comp (hA.pair hB)).mono fun x => Matrix.ext_iff.symm

theorem Decides.matrix_ite [DecidablePred p] (hp : M.Decides p c) (hA : M.Poly A a) (hB : M.Poly B b) :
    M.Poly (fun x => if p x then A x else B x) (max (max 5 c) (max a b) + 5) :=
  Poly.of_entries (a := max (max 5 c) (max a b) + 3) fun i j =>
    (hp.ite (hA.entry i j) (hB.entry i j)).congr fun x => by split <;> rfl

end Machine

end SearchToDecision
