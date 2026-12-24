import RefutingSat.Circuits.Budget
import Shared.Cryptography.Indist
import Shared.Cryptography.Spaces

/-!
# Circuits that are built from lookup tables

A quantity with polynomially many possible values needs no encoding: a circuit of polynomial size can apply any function
to it, by a table. We call it *easy* if a circuit can answer every question about it. Easy quantities are closed under
case distinctions and under running a small automaton, hence under counting, sums, searches and quantifiers. This covers
nearly all the circuits of the paper. Maps with long outputs are called *cheap*.
-/

noncomputable section
namespace RefutingSat
open Complexity Finset
open Classical

/-- The truth value of a statement, as a bit. -/
def truth (P : Prop) : F2 := if P then 1 else 0

theorem truth_eq_ite (P : Prop) [Decidable P] : truth P = if P then 1 else 0 := by unfold truth; congr

@[simp] theorem truth_eq_one {P : Prop} : truth P = 1 ↔ P := by by_cases h : P <;> simp [truth, h]

@[simp] theorem truth_eq_zero {P : Prop} : truth P = 0 ↔ ¬P := by by_cases h : P <;> simp [truth, h]

@[simp] theorem truth_true : truth True = 1 := truth_eq_one.2 trivial

@[simp] theorem truth_false : truth False = 0 := truth_eq_zero.2 id

@[simp] theorem truth_bit (b : F2) : truth (b = 1) = b := by rw [truth_eq_ite]; revert b; decide

theorem truth_and (P Q : Prop) : truth (P ∧ Q) = truth P * truth Q := by by_cases h : P <;> simp [h]

theorem truth_forall {ι : Type} [Fintype ι] (P : ι → Prop) : truth (∀ i, P i) = ∏ i, truth (P i) :=
  (truth_eq_ite _).trans Fintype.prod_boole.symm

variable {X Y Z α β γ δ ι : Type} [Bits X] [Bits Y] [Bits Z] {N N' d e : ℕ}

/-- `f` has a circuit of size polynomial in `N`. -/
def Cheap (N d : ℕ) (f : X → Y) : Prop := HasCirc f (budget N d)

/-- `f` takes polynomially many values, and each property of its value is decided in polynomial size. -/
structure Easy (N d : ℕ) (f : X → α) : Prop where
  few : ∃ T : Finset α, T.card ≤ budget N d ∧ ∀ x, f x ∈ T
  decide (Q : α → Prop) : HasCirc (fun x => truth (Q (f x))) (budget N d)

namespace Easy
variable {f : X → α} {g : X → β}

theorem of_le (h : Easy N' e f) (le : budget N' e ≤ budget N d) : Easy N d f :=
  ⟨h.few.imp fun _ hT => ⟨hT.1.trans le, hT.2⟩, fun Q => (h.decide Q).mono le⟩

theorem mono (h : Easy N e f) (le : e ≤ d := by omega) : Easy N d f := h.of_le (budget_mono le_rfl le)

theorem congr {f' : X → α} (h : Easy N d f) (eq : ∀ x, f' x = f x) : Easy N d f' := funext eq ▸ h

theorem of_iff {P Q : X → Prop} (h : Easy N d P) (iff : ∀ x, Q x ↔ P x) : Easy N d Q :=
  h.congr fun x => propext (iff x)

theorem const (a : α) : Easy N d fun _ : X => a :=
  ⟨⟨{a}, le_budget (by simp), by simp⟩, fun _ => (IsProj.const _).hasCirc⟩

theorem map (h : Easy N d f) (φ : α → β) : Easy N d fun x => φ (f x) :=
  have ⟨T, card, mem⟩ := h.few
  ⟨⟨T.image φ, card_image_le.trans card, fun x => mem_image_of_mem φ (mem x)⟩, fun Q => h.decide fun a => Q (φ a)⟩

/-- Case distinction on an easy quantity. -/
theorem bind {g : α → X → β} (hf : Easy N d f) (hg : ∀ a, Easy N d (g a)) : Easy N (d + 1) fun x => g (f x) x := by
  obtain ⟨T, card, mem⟩ := hf.few
  choose U cardU memU using fun a => (hg a).few
  refine ⟨⟨T.biUnion U, ?_, fun x => mem_biUnion.2 ⟨_, mem x, memU _ x⟩⟩, fun Q => ?_⟩
  · exact (card_biUnion_le.trans (sum_le_card_nsmul _ _ _ fun a _ => cardU a)).trans (mul_le_budget card le_rfl)
  · refine ((HasCirc.sum T fun a _ => (hf.decide (· = a)).mul ((hg a).decide Q)).congr fun x => ?_).mono ?_
    · rw [sum_eq_single_of_mem (f x) (mem x) fun a _ ne => by simp [ne.symm]]
      simp
    · rw [len_F2]
      nlinarith [sq_le_budget_succ N d, sixteen_le_budget N d, Nat.mul_le_mul_right (budget N d) card]

theorem map₂ (hf : Easy N d f) (hg : Easy N d g) (φ : α → β → γ) : Easy N (d + 1) fun x => φ (f x) (g x) :=
  hf.bind (g := fun a x => φ a (g x)) fun a => hg.map (φ a)

theorem map₃ {h : X → γ} (hf : Easy N d f) (hg : Easy N d g) (hh : Easy N d h) (φ : α → β → γ → δ) :
    Easy N (d + 2) fun x => φ (f x) (g x) (h x) :=
  (hf.map₂ hg φ).map₂ hh.mono fun ψ c => ψ c

theorem pair (hf : Easy N d f) (hg : Easy N d g) : Easy N (d + 1) fun x => (f x, g x) := hf.map₂ hg Prod.mk

/-- A part of the input that lies in a small set. -/
theorem proj [Faithful Y] [Fintype Y] {f : X → Y} (h : IsProj f) (card : Fintype.card Y ≤ N + 2)
    (short : len Y ≤ N + 2) : Easy N d f := by
  refine ⟨⟨univ, le_budget card, fun _ => mem_univ _⟩,
    fun Q => ((HasCirc.table fun y => truth (Q y)).comp_proj h).mono ?_⟩
  calc _ ≤ (N + 2) * (N + 2) ^ 2 := Nat.mul_le_mul card (by rw [len_F2]; nlinarith)
    _ ≤ (N + 2) ^ (d + 4) := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ _ := pow_le_budget N d

theorem bit {f : X → F2} (h : IsProj f) : Easy N d f := proj h (by simp) (by simp [len_F2])

theorem fin {n : ℕ} {f : X → Fin n} (h : IsProj f) (small : n ≤ N) : Easy N d f :=
  have : Nat.clog 2 n ≤ n := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  proj h (by simp; omega) (by rw [Cryptography.len_fin]; omega)

theorem comp_proj {g : Y → α} {f : X → Y} (hg : Easy N d g) (hf : IsProj f) : Easy N d fun x => g (f x) :=
  ⟨hg.few.imp fun _ hT => ⟨hT.1, fun _ => hT.2 _⟩, fun Q => (hg.decide Q).comp_proj hf⟩

theorem comp {g : Y → α} {f : X → Y} (hg : Easy N d g) (hf : Cheap N d f) : Easy N (d + 1) fun x => g (f x) :=
  ⟨(hg.mono d.le_succ).few.imp fun _ hT => ⟨hT.1, fun _ => hT.2 _⟩,
    fun Q => ((hg.decide Q).comp hf).mono (add_le_budget le_rfl le_rfl)⟩

theorem hasCirc {f : X → F2} (h : Easy N d f) : HasCirc f (budget N d) :=
  (h.decide (· = 1)).congr fun _ => (truth_bit _).symm

theorem cheap {f : X → Y} (h : Easy N d f) (short : len Y ≤ N + 2) : Cheap N (d + 1) f :=
  (HasCirc.of_bits fun j => (h.map (Bits.bit j)).hasCirc).mono (mul_le_budget (le_budget short) le_rfl)

end Easy

namespace Cheap
variable {f : X → Y}

theorem mono (h : Cheap N e f) (le : e ≤ d := by omega) : Cheap N d f := HasCirc.mono h (budget_mono le_rfl le)

theorem proj (h : IsProj f) : Cheap N d f := h.hasCirc

theorem comp {g : Y → Z} (hg : Cheap N d g) (hf : Cheap N d f) : Cheap N (d + 1) fun x => g (f x) :=
  (HasCirc.comp hg hf).mono (add_le_budget le_rfl le_rfl)

theorem pair {g : X → Z} (hf : Cheap N d f) (hg : Cheap N d g) : Cheap N (d + 1) fun x => (f x, g x) :=
  (HasCirc.prodMk hf hg).mono (add_le_budget le_rfl le_rfl)

theorem pi [Fintype ι] {f : X → ι → Y} (small : Fintype.card ι ≤ N) (h : ∀ i, Cheap N d fun x => f x i) :
    Cheap N (d + 1) f :=
  (HasCirc.pi_const h).mono (mul_le_budget (le_budget (by omega)) le_rfl)

theorem easy {f : X → F2} (h : Cheap N d f) : Easy N (d + 1) f := (Easy.bit IsProj.id).comp h

/-- A loop with polynomially many turns. -/
theorem loop {state : ℕ → X → Y} {step : ℕ → X × Y → Y} {n : ℕ} (small : n ≤ N) (start : Cheap N d (state 0))
    (cheap : ∀ i < n, Cheap N d (step i)) (next : ∀ i < n, ∀ x, state (i + 1) x = step i (x, state i x)) :
    Cheap N (d + 1) (state n) := by
  refine (HasCirc.iterate start cheap next).mono ?_
  have := mul_le_budget (a := n + 1) (le_budget (N := N) (d := d) (by omega)) le_rfl
  linarith

end Cheap

end RefutingSat
