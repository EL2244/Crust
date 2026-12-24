import KRW.Formulas.Calculus

/-! # Arithmetic modulo 2 in formulas (Fact 8.1(b), (c))

A sum of `N` bits adds `2 log N` to the cost, twice as much as an AND of `N` bits. -/

noncomputable section

namespace KRW.Measure

open Complexity Finset Matrix

variable {α β ι : Type} [Bits α] [Bits β] {M : Measure} {d a b : ℝ}

theorem Decides.eq [Faithful β] {φ ψ : α → β} (hβ : lg (len β) ≤ b) (hφ : M.Computes d φ) (hψ : M.Computes d ψ) :
    M.Decides (d + b + 3) fun x => φ x = ψ x := by
  have same : ∀ s t : F2, (s = 1 ↔ t = 1) → s = t := by decide
  exact ((Decides.all (by linarith [hφ.nonneg]) (card_idx (α := β) ▸ hβ) fun j => (hφ.bit j).iff (hψ.bit j)).mono
    (by linarith)).congr fun x => ⟨fun h => Faithful.inj (funext fun j => same _ _ (h j)), fun h j => by rw [h]⟩

namespace Computes

section Additive
variable [AddCommGroup β] [LinearBits β] {φ ψ : α → β}

theorem add (hφ : M.Computes d φ) (hψ : M.Computes d ψ) : M.Computes (d + 2) fun x => φ x + ψ x := by
  have xor : ∀ s t : F2, ¬ (s = 1 ↔ t = 1) ↔ s + t = 1 := by decide
  exact ⟨by linarith [hφ.nonneg], fun j => ((hφ.bit j).iff (hψ.bit j)).not.congr fun x => by rw [LinearBits.bit_add, xor]⟩

theorem add_const (hφ : M.Computes d φ) (c : β) : M.Computes d fun x => φ x + c := by
  refine ⟨hφ.nonneg, fun j => ?_⟩
  rcases F2.eq_zero_or_one (Bits.bit j c) with h | h
  · simpa only [LinearBits.bit_add, h, add_zero] using hφ.bit j
  · simpa only [LinearBits.bit_add, h, F2.add_one_eq_one_iff] using (hφ.bit j).not

theorem smul [Module F2 β] {f : α → F2} (hf : M.Computes d f) (hφ : M.Computes d φ) :
    M.Computes (d + 1) fun x => f x • φ x :=
  ⟨by linarith [hφ.nonneg], fun j => (hf.eq_one.and (hφ.bit j)).congr fun x => by rw [bit_smul, F2.mul_eq_one_iff]⟩

theorem sum_of_card_le {φ : ι → α → β} {s : Finset ι} {k : ℕ} (hd : 0 ≤ d) (hs : #s ≤ 2 ^ k)
    (h : ∀ i ∈ s, M.Computes d (φ i)) : M.Computes (d + 2 * k) fun x => ∑ i ∈ s, φ i x := by
  classical
  induction k generalizing s with
  | zero =>
    rcases s.eq_empty_or_nonempty with rfl | ne
    · exact const (by simpa) 0
    · obtain ⟨i, rfl⟩ := card_eq_one.1 (le_antisymm hs ne.card_pos)
      simpa using h
  | succ k ih =>
    obtain ⟨t, sub, ht⟩ := exists_subset_card_eq (Nat.div_le_self #s 2)
    have left := ih (s := t) (by omega) fun i hi => h i (sub hi)
    have right := ih (s := s \ t) (by have := card_sdiff_add_card_eq_card sub; omega) fun i hi => h i (mem_sdiff.1 hi).1
    exact ((right.add left).mono (by push_cast; linarith)).congr fun x => sum_sdiff sub

theorem sum {φ : ι → α → β} {s : Finset ι} (hd : 0 ≤ d) (hs : lg #s ≤ b) (h : ∀ i ∈ s, M.Computes d (φ i)) :
    M.Computes (d + 2 * b + 2) fun x => ∑ i ∈ s, φ i x :=
  (sum_of_card_le hd (le_two_pow_ceil hs) h).mono (by linarith [Nat.ceil_lt_add_one ((lg_nonneg _).trans hs)])

end Additive

theorem mul {f g : α → F2} (hf : M.Computes d f) (hg : M.Computes d g) : M.Computes (d + 1) fun x => f x * g x := hf.smul hg

variable {m n : Type} [Fintype ι] [Finite m] [Finite n]

theorem dotProduct {v w : α → ι → F2} (hι : lg (Fintype.card ι) ≤ b) (hv : M.Computes d v) (hw : M.Computes d w) :
    M.Computes (d + 2 * b + 3) fun x => v x ⬝ᵥ w x :=
  (sum (s := univ) (by linarith [hv.nonneg]) hι fun i _ => (hv.apply i).mul (hw.apply i)).mono (by linarith)

theorem mulVec {A : α → Matrix m ι F2} {w : α → ι → F2} (hι : lg (Fintype.card ι) ≤ b) (hA : M.Computes d A)
    (hw : M.Computes d w) : M.Computes (d + 2 * b + 3) fun x => A x *ᵥ w x :=
  pi (by linarith [hA.nonneg, lg_nonneg (Fintype.card ι)]) fun i => dotProduct hι (pi hA.nonneg (hA.entry i)) hw

theorem vecMul {v : α → ι → F2} {B : α → Matrix ι n F2} (hι : lg (Fintype.card ι) ≤ b) (hv : M.Computes d v)
    (hB : M.Computes d B) : M.Computes (d + 2 * b + 3) fun x => v x ᵥ* B x :=
  pi (by linarith [hB.nonneg, lg_nonneg (Fintype.card ι)]) fun j => dotProduct hι hv (pi hB.nonneg (hB.entry · j))

theorem matMul {A : α → Matrix m ι F2} {B : α → Matrix ι n F2} (hι : lg (Fintype.card ι) ≤ b) (hA : M.Computes d A)
    (hB : M.Computes d B) : M.Computes (d + 2 * b + 3) fun x => A x * B x :=
  matrix (by linarith [hA.nonneg, lg_nonneg (Fintype.card ι)]) fun i j =>
    dotProduct hι (pi hA.nonneg (hA.entry i)) (pi hB.nonneg (hB.entry · j))

variable [DecidableEq ι]

/-- A product of `2ᵏ` matrices is multiplied along a balanced tree. -/
theorem listProd (hι : lg (Fintype.card ι) ≤ b) (hd : 0 ≤ d) {k : ℕ} {l : List (α → Matrix ι ι F2)} (hl : l.length ≤ 2 ^ k)
    (h : ∀ A ∈ l, M.Computes d A) : M.Computes (d + k * (2 * b + 3)) fun x => (l.map (· x)).prod := by
  induction k generalizing l with
  | zero =>
    match l, hl with
    | [], _ => exact const (by simpa) 1
    | [A], _ => simpa using h
  | succ k ih =>
    have left := ih (l := l.take (2 ^ k)) (List.length_take_le _ _) fun A hA => h A (List.mem_of_mem_take hA)
    have right := ih (l := l.drop (2 ^ k)) (by rw [List.length_drop]; omega) fun A hA => h A (List.mem_of_mem_drop hA)
    exact ((left.matMul hι right).mono (by push_cast; linarith)).congr fun x => by
      rw [← List.prod_append, ← List.map_append, List.take_append_drop]

/-- **Fact 8.1(c).** A product of `j` matrices of dimension `ℓ` adds `O(log j · log ℓ)`. -/
theorem matProd {j : ℕ} {A : Fin j → α → Matrix ι ι F2} (hj : lg j ≤ a) (hι : lg (Fintype.card ι) ≤ b) (hd : 0 ≤ d)
    (h : ∀ i, M.Computes d (A i)) : M.Computes (d + (a + 1) * (2 * b + 3)) fun x => (List.ofFn fun i => A i x).prod := by
  refine ((listProd hι hd (l := List.ofFn A) (by simpa using le_two_pow_ceil hj) (by simpa using h)).mono ?_).congr
    fun x => by rw [List.map_ofFn]; rfl
  have := (lg_nonneg _).trans hι
  gcongr
  exact (Nat.ceil_lt_add_one ((lg_nonneg _).trans hj)).le

end Computes

end KRW.Measure
