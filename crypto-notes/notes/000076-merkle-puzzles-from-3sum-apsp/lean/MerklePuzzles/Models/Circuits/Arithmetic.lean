import MerklePuzzles.Models.Circuits.Wires

/-!
# Arithmetic on words

All numbers now have `w` bits, and the cost of a circuit is counted in subtractions. Addition is subtraction from the
largest word, and multiplication and division are done as in school.
-/

noncomputable section
namespace MerklePuzzles.Circuits
open Complexity

variable {Γ : Type} {A C D : Set (Γ → ℕ)} {w s t u m : ℕ} {f g : Γ → ℕ}

/-- The numbers have `w` bits. -/
def Fit (w : ℕ) (A : Set (Γ → ℕ)) : Prop := ∀ f ∈ A, ∀ γ, f γ < 2 ^ w

/-- `s` subtractions lead from the words `A` to the words `C`. -/
def Steps (w : ℕ) (A : Set (Γ → ℕ)) (s : ℕ) (C : Set (Γ → ℕ)) : Prop :=
  Fit w A → Fit w C ∧ Yields A (s * stepSize w) C

/-- The first `m` entries of an array. -/
def entries (m : ℕ) (x : Γ → ℕ → ℕ) : Set (Γ → ℕ) := {f | ∃ i < m, f = fun γ => x γ i}

namespace Steps

theorem of_subset (h : C ⊆ A) : Steps w A 0 C := fun fit => ⟨fun f hf => fit f (h hf), .of_subset h⟩

theorem of_mem (h : f ∈ A) : Steps w A 0 {f} := of_subset (Set.singleton_subset_iff.2 h)

theorem mono (h : Steps w A s C) (le : s ≤ t) : Steps w A t C :=
  fun fit => ⟨(h fit).1, (h fit).2.mono (Nat.mul_le_mul_right _ le)⟩

theorem trans (h : Steps w A s C) (h' : Steps w C t D) : Steps w A (s + t) D :=
  fun fit => ⟨(h' (h fit).1).1, Nat.add_mul .. ▸ (h fit).2.trans (h' (h fit).1).2⟩

theorem union (h : Steps w A s C) (h' : Steps w A t D) : Steps w A (s + t) (C ∪ D) :=
  fun fit => ⟨fun f hf => hf.elim ((h fit).1 f) ((h' fit).1 f), Nat.add_mul .. ▸ (h fit).2.union (h' fit).2⟩

theorem subset (h : Steps w A s C) (le : D ⊆ C) : Steps w A s D := h.trans (of_subset le)

/-- What has been computed can be used again at no cost. -/
theorem share (h : Steps w A s C) (h' : Steps w (C ∪ A) t D) : Steps w A (s + t) D :=
  (h.union (of_subset subset_rfl)).trans h'

theorem congr (h : Steps w A s {f}) (e : ∀ γ, f γ = g γ) : Steps w A s {g} := funext e ▸ h

theorem lt (h : Steps w A s {f}) (fit : Fit w A) (γ : Γ) : f γ < 2 ^ w := (h fit).1 f rfl γ

theorem const {c : ℕ} (lt : c < 2 ^ w) : Steps w A 0 {fun _ => c} :=
  fun _ => ⟨by rintro _ rfl _; exact lt, .of_const fun _ h => ⟨c, h⟩⟩

/-- An array is computed one entry at a time. -/
theorem array {x : Γ → ℕ → ℕ} (h : ∀ i < m, Steps w A s {fun γ => x γ i}) : Steps w A (m * s) (entries m x) :=
  fun fit => ⟨by rintro _ ⟨i, hi, rfl⟩; exact (h i hi).lt fit,
    (Yields.iUnion fun i hi => (h i hi fit).2).mono (Nat.mul_assoc ..).ge⟩

theorem of_hasCirc {ι κ : Type} [Finite ι] [Finite κ] {φ : (ι → Fin w → F2) → κ → Fin w → F2}
    (h : HasCirc φ (s * stepSize w)) (x : ι → Γ → ℕ) (mem : ∀ i, x i ∈ A) :
    Steps w A s (Set.range fun j γ => num (φ (fun i => bin w (x i γ)) j)) :=
  fun _ => ⟨Set.forall_mem_range.2 fun _ _ => num_lt _, .of_hasCirc h x mem⟩

/-! ## Adding and comparing -/

theorem sub (hf : Steps w A s {f}) (hg : Steps w A t {g}) : Steps w A (s + t + 1) {fun γ => f γ - g γ} := by
  have circuit : HasCirc (fun (x : Fin 2 → Fin w → F2) (_ : Unit) => bin w (num (x 0) - num (x 1))) (stepSize w) :=
    ((IsProj.pi fun _ : Unit => .id).comp_circ (hasCirc_sub w)).comp_proj
      (f := fun x : Fin 2 → Fin w → F2 => (x 0, x 1)) (by fun_prop)
  refine (hf.union hg).trans fun fit => (of_hasCirc (circuit.mono (one_mul _).ge) ![f, g] (by simp)).subset ?_ fit
  exact Set.singleton_subset_iff.2 ⟨(), funext fun γ => by
    simp [num_bin, fit f (.inl rfl) γ, fit g (.inr rfl) γ, Nat.sub_lt_of_lt]⟩

theorem add (hf : Steps w A s {f}) (hg : Steps w A t {g}) (lt : ∀ γ, f γ + g γ < 2 ^ w) :
    Steps w A (s + t + 3) {fun γ => f γ + g γ} :=
  have top : Steps w A 0 {fun _ => 2 ^ w - 1} := const (Nat.sub_lt w.two_pow_pos one_pos)
  ((top.sub ((top.sub hf).sub hg)).congr fun γ => by have := lt γ; omega).mono (by omega)

protected theorem min (hf : Steps w A s {f}) (hg : Steps w A t {g}) :
    Steps w A (s + t + 2) {fun γ => min (f γ) (g γ)} :=
  have left : Steps w ({f} ∪ {g}) 0 {f} := of_mem (.inl rfl)
  (hf.union hg).trans ((left.sub (left.sub (of_mem (f := g) (.inr rfl)))).congr fun γ => by omega)

protected theorem max (hf : Steps w A s {f}) (hg : Steps w A t {g}) :
    Steps w A (s + t + 4) {fun γ => max (f γ) (g γ)} := by
  have left : Steps w ({f} ∪ {g}) 0 {f} := of_mem (.inl rfl)
  have right : Steps w ({f} ∪ {g}) 0 {g} := of_mem (.inr rfl)
  refine (hf.union hg).trans fun fit => (left.add (right.sub left) fun γ => ?_).congr (fun γ => by omega) fit
  have := left.lt fit γ
  have := right.lt fit γ
  omega

/-! ## Multiplying and dividing -/

/-- Dropping the low digits is free. -/
theorem shift (hf : Steps w A s {f}) (k : ℕ) : Steps w A s {fun γ => f γ / 2 ^ k} :=
  hf.trans (t := 0) fun fit => ⟨by rintro _ rfl γ; exact (Nat.div_le_self ..).trans_lt (fit f rfl γ),
    (Yields.rewire (A := {f}) fun l => .inr ⟨f, rfl, l + k, fun γ => Nat.testBit_div_two_pow ..⟩).mono (Nat.zero_le _)⟩

/-- One digit, copied to every place of a word. -/
theorem spread (hf : Steps w A s {f}) (k : ℕ) : Steps w A s {fun γ => if (f γ).testBit k then 2 ^ w - 1 else 0} := by
  refine hf.trans (t := 0) fun _ => ⟨?_, (Yields.rewire fun l => ?_).mono (Nat.zero_le _)⟩
  · rintro _ rfl γ
    have := w.two_pow_pos
    dsimp only
    split <;> omega
  · by_cases hl : l < w
    · exact .inr ⟨f, rfl, k, fun γ => by cases (f γ).testBit k <;> simp [hl]⟩
    · exact .inl fun γ => by cases (f γ).testBit k <;> simp [hl]

/-- A recursion from the top digit down. -/
theorem descend {v : ℕ → Γ → ℕ} (top : ∀ γ, v w γ = 0) (step : ∀ k, Steps w ({v (k + 1)} ∪ A) s {v k}) :
    Steps w A (w * s) {v 0} := by
  have down (d : ℕ) : ∀ k, k + d = w → Steps w A (d * s) {v k} := by
    induction d with
    | zero => rintro k rfl; exact ((const (Nat.two_pow_pos _)).congr fun γ => (top γ).symm).mono (Nat.zero_le _)
    | succ d ih => exact fun k hk => ((ih (k + 1) (by omega)).share (step k)).mono (Nat.succ_mul ..).ge
  exact down w 0 (Nat.zero_add w)

/-- Double and add, once for each digit of `g`. -/
theorem mul (hf : f ∈ A) (hg : g ∈ A) (lt : ∀ γ, f γ * g γ < 2 ^ w) : Steps w A (w * 8) {fun γ => f γ * g γ} := by
  refine fun fit => (descend (v := fun k γ => f γ * (g γ / 2 ^ k)) (fun γ => ?_) fun k => ?_).congr (by simp) fit
  · simp [Nat.div_eq_of_lt (fit g hg γ)]
  have next (γ : Γ) : f γ * (g γ / 2 ^ (k + 1)) + f γ * (g γ / 2 ^ (k + 1)) +
      min (f γ) (if (g γ).testBit k then 2 ^ w - 1 else 0) = f γ * (g γ / 2 ^ k) := by
    have := fit f hf γ
    rw [Nat.testBit_eq_decide_div_mod_eq, pow_succ, ← Nat.div_div_eq_div_mul]
    generalize g γ / 2 ^ k = y
    conv_rhs => rw [← Nat.div_add_mod y 2, two_mul, mul_add, mul_add]
    rcases Nat.mod_two_eq_zero_or_one y with h | h
    · simp [h]
    · simp only [h, decide_true, ite_true]; omega
  have small (γ : Γ) := (next γ).trans_lt ((Nat.mul_le_mul_left _ (Nat.div_le_self ..)).trans_lt (lt γ))
  have last : Steps w ({fun γ => f γ * (g γ / 2 ^ (k + 1))} ∪ A) 0 {fun γ => f γ * (g γ / 2 ^ (k + 1))} :=
    of_mem (.inl rfl)
  exact ((last.add last fun γ => (Nat.le_add_right ..).trans_lt (small γ)).add
    ((of_mem (.inr hf)).min ((of_mem (.inr hg)).spread k)) small).congr next

/-- One step of long division. The last term is the next digit: it is 1 if twice the previous quotient leaves a
remainder of at least `b > 0`. -/
theorem long_division (a b : ℕ) :
    a / 2 / b + a / 2 / b + min (min b 1) (a - (a / 2 / b + a / 2 / b) * b - (b - 1)) = a / b := by
  rcases Nat.eq_zero_or_pos b with rfl | pos
  · simp
  rw [Nat.div_div_eq_div_mul, mul_comm 2, ← Nat.div_div_eq_div_mul]
  have whole := Nat.div_add_mod' a b
  have := Nat.mod_lt a pos
  generalize a / b = q at whole ⊢
  obtain h | h : q = q / 2 + q / 2 ∨ q = q / 2 + q / 2 + 1 := by omega
  · rw [← h]; omega
  · rw [h, Nat.succ_mul] at whole; omega

/-- Long division, with one multiplication for each digit of `f`. -/
theorem div (hf : f ∈ A) (hg : g ∈ A) (pos : 0 < w) : Steps w A (w * (w * 8 + 16)) {fun γ => f γ / g γ} := by
  refine fun fit => (descend (v := fun k γ => f γ / 2 ^ k / g γ) (fun γ => ?_) fun k => ?_).congr (by simp) fit
  · simp [Nat.div_eq_of_lt (fit f hf γ)]
  simp only [pow_succ, ← Nat.div_div_eq_div_mul]
  set q : Γ → ℕ := fun γ => f γ / 2 ^ k / 2 / g γ
  have next (γ : Γ) : q γ + q γ + min (min (g γ) 1) (f γ / 2 ^ k - (q γ + q γ) * g γ - (g γ - 1)) = f γ / 2 ^ k / g γ :=
    long_division ..
  have top (γ : Γ) : f γ / 2 ^ k < 2 ^ w := (Nat.div_le_self ..).trans_lt (fit f hf γ)
  have le (γ : Γ) : q γ + q γ ≤ f γ / 2 ^ k / g γ := (Nat.le_add_right ..).trans (next γ).le
  -- Double the previous quotient `q`,
  have last : Steps w ({q} ∪ A) 0 {q} := of_mem (.inl rfl)
  have double := last.add last fun γ => ((le γ).trans (Nat.div_le_self ..)).trans_lt (top γ)
  refine (double.share (t := w * 8 + 13) ?_).mono (by omega)
  -- and add the next digit.
  set A' := {fun γ => q γ + q γ} ∪ ({q} ∪ A)
  have twice : (fun γ => q γ + q γ) ∈ A' := .inl rfl
  have hf : f ∈ A' := .inr (.inr hf)
  have hg : g ∈ A' := .inr (.inr hg)
  have one : Steps w A' 0 {fun _ => 1} := const (Nat.one_lt_two_pow pos.ne')
  have product := mul (w := w) twice hg fun γ =>
    ((Nat.mul_le_mul_right _ (le γ)).trans (Nat.div_mul_le_self ..)).trans_lt (top γ)
  exact (((of_mem twice).add (((of_mem hg).min one).min ((((of_mem hf).shift k).sub product).sub ((of_mem hg).sub one)))
    fun γ => (next γ).trans_lt ((Nat.div_le_self ..).trans_lt (top γ))).congr next).mono (by omega)

/-! ## Arrays -/

variable {x y z : Γ → ℕ → ℕ}

theorem entry {i : ℕ} (h : entries m x ⊆ A) (hi : i < m) : Steps w A 0 {fun γ => x γ i} := of_mem (h ⟨i, hi, rfl⟩)

/-- Each entry of `z` is computed from the same entry of `x` and of `y`. -/
theorem zip (hx : Steps w A s (entries m x)) (hy : Steps w A t (entries m y))
    (h : ∀ i < m, ∀ A, Steps w A 0 {fun γ => x γ i} → Steps w A 0 {fun γ => y γ i} → Steps w A u {fun γ => z γ i}) :
    Steps w A (s + t + m * u) (entries m z) :=
  (hx.union hy).trans (array fun i hi => h i hi _ (entry Set.subset_union_left hi) (entry Set.subset_union_right hi))

/-- All partial sums of an array. -/
theorem partialSums (hx : Steps w A s (entries m x)) (lt : ∀ γ, ∀ i ≤ m, ∑ k ∈ Finset.range i, x γ k < 2 ^ w) :
    Steps w A (s + m * 3) (entries m fun γ i => ∑ k ∈ Finset.range i, x γ k) := by
  have upTo (l : ℕ) (le : l ≤ m) :
      Steps w (entries m x) (l * 3) (entries (l + 1) fun γ i => ∑ k ∈ Finset.range i, x γ k) := by
    induction l with
    | zero => exact array (m := 1) (s := 0) fun i hi => (const w.two_pow_pos).congr (by simp [Nat.lt_one_iff.1 hi])
    | succ l ih =>
      rw [Nat.succ_mul]
      refine (ih (by omega)).share (((of_subset Set.subset_union_left).union
        ((entry Set.subset_union_left l.lt_succ_self).add (entry (i := l) Set.subset_union_right le)
          fun γ => Finset.sum_range_succ (x γ) l ▸ lt γ _ le)).subset ?_)
      rintro _ ⟨i, hi, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      exacts [.inl ⟨i, hi, rfl⟩, .inr (funext fun γ => Finset.sum_range_succ ..)]
  exact hx.trans ((upTo m le_rfl).subset fun f ⟨i, hi, e⟩ => ⟨i, by omega, e⟩)

end Steps
end MerklePuzzles.Circuits
