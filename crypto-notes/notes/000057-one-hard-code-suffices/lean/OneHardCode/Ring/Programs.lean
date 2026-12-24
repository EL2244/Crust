import OneHardCode.Ring.Sums
import OneHardCode.Objects.Conditions

/-!
# Sparse branching programs

Both the ring and the garbling evaluate a parity branching program, on a key and on public data. Its *size* is the number of its
nodes, and becomes the length of a list. Its *cost* is the number of nodes that are active on one input, and becomes the length of
a relation. Looking up a table needs a large size but only a small cost.
-/

noncomputable section
namespace OneHardCode.Planting
open Complexity Fintype

variable {P K α β ι : Type} [AddCommGroup P] [Fintype α] [Fintype β] {s c s' c' w : ℕ}

/-- What an edge of a program can read: an affine function of the public data, or one bit of the key. -/
inductive Literal : (P × (K → F2) → F2) → Prop
  | data {a : P → F2} : Affine a → Literal fun x => a x.1
  | key (i : K) : Literal fun x => x.2 i

theorem Literal.const (b : F2) : Literal fun _ : P × (K → F2) => b := .data (.const b)

/-- `Program F size cost`: a program computes the vector `F`. It is one node with two edges, or a program each of whose outputs is
continued by another program. Only the continuations that are reached add to the cost. -/
inductive Program : ∀ {α : Type} [Fintype α], (P × (K → F2) → α → F2) → ℕ → ℕ → Prop
  | node {α : Type} [Fintype α] {label : Bool → P × (K → F2) → F2} (target : Bool → α) :
    (∀ e, Literal (label e)) → Program (fun x => ∑ e, label e x • unit (target e)) 1 1
  | bind {α β : Type} [Fintype α] [Fintype β] {F : P × (K → F2) → β → F2} {G : β → P × (K → F2) → α → F2}
    {s c total : ℕ} {s' c' : β → ℕ} :
    Program F s c → (∀ b, Program (G b) (s' b) (c' b)) → (∀ x, ∑ b with F x b ≠ 0, c' b ≤ total) →
    Program (fun x => codeword (fun b => G b x) (F x)) (s + ∑ b, s' b) (c + total)
  | mono {α : Type} [Fintype α] {F : P × (K → F2) → α → F2} {s c s' c' : ℕ} : Program F s c → s ≤ s' → c ≤ c' → Program F s' c'

/-- A program with one output. -/
def Bit (f : P × (K → F2) → F2) (s c : ℕ) : Prop := Program (fun x (_ : Unit) => f x) s c

namespace Program
variable {F G : P × (K → F2) → α → F2} {f : P × (K → F2) → F2}

theorem congr (h : Program F s c) (e : ∀ x, F x = G x) : Program G s c := funext e ▸ h

theorem read (h : Literal f) (a : α) : Program (fun x => f x • unit a) 1 1 :=
  (node (label := fun e => cond e f fun _ => 0) (fun _ => a) (Bool.rec (.const 0) h)).congr (by simp)

theorem output (a : α) : Program (fun _ : P × (K → F2) => unit a) 1 1 := (read (.const 1) a).congr (by simp)

theorem two_outputs (a b : α) : Program (fun _ : P × (K → F2) => unit a + unit b) 1 1 :=
  (node (fun e => cond e a b) fun _ => .const 1).congr (by simp)

/-- Continue from a sparse state. -/
theorem continue_sparse {F : P × (K → F2) → β → F2} {G : β → P × (K → F2) → α → F2} (hF : Program F s c)
    (sparse : ∀ x, Sparse w (F x)) (hG : ∀ b, Program (G b) s' c') :
    Program (fun x => codeword (fun b => G b x) (F x)) (s + card β * s') (c + w * c') :=
  (hF.bind hG fun x => by simpa [hammingNorm] using Nat.mul_le_mul_right c' (sparse_iff.1 (sparse x))).mono (by simp)
    (le_refl (c + w * c'))

theorem add (hF : Program F s c) (hG : Program G s' c') : Program (fun x => F x + G x) (s + s' + 1) (c + c' + 1) :=
  (((two_outputs true false).bind (G := fun e => cond e F G) (s' := fun e => cond e s s') (c' := fun e => cond e c c')
    (Bool.rec hG hF) fun _ => Finset.sum_le_sum_of_subset (Finset.subset_univ _)).mono (by simp; omega) (by simp; omega)).congr
    (by simp [codeword_add])

theorem sum [Nonempty α] (T : Finset ι) {F : ι → P × (K → F2) → α → F2} (h : ∀ i, Program (F i) s c) :
    Program (fun x => ∑ i ∈ T, F i x) (T.card * (s + 1) + 1) (T.card * (c + 1) + 1) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using read (P := P) (K := K) (.const 0) (Classical.arbitrary α)
  | insert i T hi ih =>
    simp only [Finset.card_insert_of_notMem hi, Nat.succ_mul, Finset.sum_insert hi]
    exact ((h i).add ih).mono (by omega) (by omega)

theorem guard (hF : Program F s' c') (hf : Bit f s c) : Program (fun x => f x • F x) (s + s') (c + c') :=
  ((bind hf (fun _ => hF) fun _ => Finset.sum_le_sum_of_subset (Finset.subset_univ _)).mono (by simp) (by simp)).congr
    (by simp [codeword_def])

/-- Branch on a bit. Only one of the two continuations is paid for. -/
theorem branch {F : F2 → P × (K → F2) → α → F2} (hf : Bit f s c) (hF : ∀ b, Program (F b) s' c') :
    Program (fun x => F (f x) x) (s + 3 + 2 * s') (c + 3 + c') := by
  have indicator : Program (fun x => unit (f x)) _ _ := ((output 0).add ((two_outputs 0 1).guard hf)).congr fun x => by
    rcases F2.eq_zero_or_one (f x) with e | e <;> simp [e, add_add_cancel_left]
  exact ((indicator.continue_sparse (fun _ => sparse_unit _) hF).mono (by simp; omega) (by omega)).congr (by simp)

/-- **Table lookup.** Choose among `2 ^ n` continuations by an address of `n` bits. -/
theorem select {n : ℕ} {address : P × (K → F2) → Fin n → F2} {F : (Fin n → F2) → P × (K → F2) → α → F2}
    (bits : ∀ i, Bit (fun x => address x i) s c) (hF : ∀ v, Program (F v) s' c') :
    Program (fun x => F (address x) x) (2 ^ n * (s + 3 + s')) (n * (c + 3) + c') := by
  suffices ∃ size, size + (s + 3) ≤ 2 ^ n * (s + 3 + s') ∧ Program (fun x => F (address x) x) size (n * (c + 3) + c') from
    let ⟨_, le, h⟩ := this
    h.mono (by omega) le_rfl
  induction n with
  | zero => exact ⟨s', by omega, ((hF 0).mono le_rfl (by omega)).congr fun x => congrArg (F · x) (funext (·.elim0))⟩
  | succ n ih =>
    choose size le h using fun b =>
      ih (address := fun x => Fin.tail (address x)) (F := fun v => F (Fin.cons b v)) (fun i => bits i.succ) fun _ => hF _
    have both (b) := (h b).mono (Nat.le_sub_of_add_le (le b)) le_rfl
    refine ⟨_, ?_, ((branch (F := fun b x => F (Fin.cons b (Fin.tail (address x))) x) (bits 0) both).mono le_rfl ?_).congr
      fun x => by rw [Fin.cons_self_tail]⟩
    · have := le 0
      rw [pow_succ', mul_assoc]
      omega
    · rw [Nat.succ_mul]
      omega

/-- Programs can be substituted for the bits of the key. -/
theorem subst {P' K' : Type} [AddCommGroup P'] (h : Program F s c) {data : P' → P} {key : P' × (K' → F2) → K → F2} {m : ℕ}
    (affine : Affine data) (bits : ∀ i, Bit (fun x => key x i) m m) :
    Program (fun x => F (data x.1, key x)) (s * (2 * m + 3)) (c * (2 * m + 3)) := by
  induction h with
  | @node α _ label target literal =>
    have edge {f} (h : Literal f) (a : α) : Program (fun x => f (data x.1, key x) • unit a) (m + 1) (m + 1) := by
      cases h with
      | data h => exact (read (.data (affine.map h)) a).mono (by omega) (by omega)
      | key i => exact (output a).guard (bits i)
    exact (((edge (literal true) (target true)).add (edge (literal false) (target false))).mono (by omega) (by omega)).congr
      (by simp)
  | bind _ _ total ih ih' =>
    exact (ih.bind ih' fun x => (Finset.sum_mul _ _ _).ge.trans (Nat.mul_le_mul_right _ (total _))).mono
      (by rw [← Finset.sum_mul, ← add_mul]) (add_mul _ _ _).ge
  | mono _ hs hc ih => exact ih.mono (Nat.mul_le_mul_right _ hs) (Nat.mul_le_mul_right _ hc)

/-- The public data may be an affine function of other data, for instance one part of it. -/
theorem read_part {P' : Type} [AddCommGroup P'] (h : Program F s c) (data : P' → P) (linear : Affine data := by affine) :
    Program (fun x : P' × (K → F2) => F (data x.1, x.2)) (s * 5) (c * 5) :=
  h.subst (key := fun x => x.2) linear fun i => (read (.key i) ()).congr fun _ => funext fun _ => by simp [unit_apply]

end Program

/-! ## Formulas are programs -/

/-- An affine function of a bit string, in coordinates. -/
theorem affine_eq [Fintype K] {V : Type} [AddCommGroup V] [Module F2 V] {f : (K → F2) → V} (h : Affine f) :
    ∃ G b, ∀ y, f y = codeword G y + b :=
  let ⟨ℓ, b, h⟩ := h
  ⟨fun i => ℓ (unit i), b, fun y => by rw [h, ← map_codeword, codeword_units]⟩

namespace Bit
variable {f g : P × (K → F2) → F2}

theorem congr (h : Bit f s c) (e : ∀ x, f x = g x) : Bit g s c := funext e ▸ h

theorem mono (h : Bit f s c) (hs : s ≤ s') (hc : c ≤ c') : Bit f s' c' := Program.mono h hs hc

theorem read (h : Literal f) : Bit f 1 1 := (Program.read h ()).congr fun _ => funext fun _ => by simp [unit_apply]

theorem add (hf : Bit f s c) (hg : Bit g s' c') : Bit (fun x => f x + g x) (s + s' + 1) (c + c' + 1) := Program.add hf hg

theorem mul (hf : Bit f s c) (hg : Bit g s' c') : Bit (fun x => f x * g x) (s + s') (c + c') := Program.guard hg hf

theorem sum [Fintype ι] {f : ι → P × (K → F2) → F2} (h : ∀ i, Bit (f i) s c) :
    Bit (fun x => ∑ i, f i x) (card ι * (s + 1) + 1) (card ι * (c + 1) + 1) :=
  (Program.sum Finset.univ h).congr fun _ => funext fun _ => Finset.sum_apply _ _ _

theorem prod {n : ℕ} (place : Fin n → K) : Bit (fun x : P × (K → F2) => ∏ i, x.2 (place i)) (n + 1) (n + 1) := by
  induction n with
  | zero => exact (read (.const 1)).congr (by simp)
  | succ n ih => exact ((ih fun i => place i.succ).mul (read (.key (place 0)))).congr fun _ => by rw [Fin.prod_univ_succ, mul_comm]

theorem of_formula [Fintype K] {n : ℕ} (h : Formula f n) : Bit f (n * (3 * card K + 4)) (n * (3 * card K + 4)) := by
  suffices ∃ m < n * (3 * card K + 4), Bit f m m from let ⟨_, lt, h⟩ := this; h.mono lt.le lt.le
  induction h with
  | leaf h =>
    obtain ⟨ℓ, b, h⟩ := h
    obtain ⟨G, b', key⟩ := affine_eq (f := fun y : K → F2 => ℓ (0, y) + b) (by affine)
    refine ⟨_, ?_, ((sum fun i => (read (.key i)).mul (read (.const (G i)))).add
      (read (.data (a := fun p => b' + ℓ (p, 0)) (by affine)))).congr fun x => ?_⟩
    · omega
    · rw [← add_assoc]
      refine (congrArg (· + _) (key x.2).symm).trans ?_
      rw [h, add_right_comm, ← map_add]
      simp
  | add _ _ ih ih' => exact let ⟨_, _, h⟩ := ih; let ⟨_, _, h'⟩ := ih'; ⟨_, by rw [add_mul]; omega, h.add h'⟩
  | mul _ _ ih ih' => exact let ⟨_, _, h⟩ := ih; let ⟨_, _, h'⟩ := ih'; ⟨_, by rw [add_mul]; omega, h.mul h'⟩
  | mono _ le ih => exact ih.imp fun _ h => ⟨h.1.trans_le (Nat.mul_le_mul_right _ le), h.2⟩

end Bit
end OneHardCode.Planting
