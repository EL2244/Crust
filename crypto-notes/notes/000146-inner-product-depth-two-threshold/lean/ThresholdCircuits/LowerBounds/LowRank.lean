import Shared.LinearAlgebra.Rank
import Shared.Algebra.MvPolynomial.Functions

/-!
# Functions of low rank

Rank is measured by the number of terms `a(x) b(y)` in a sum. This makes sense over any commutative ring, and also for
functions whose values are matrices: then `a(x)` is a matrix and `b(y)` is a scalar. Ranks add when functions are added,
and multiply when functions are multiplied entry by entry.
-/

noncomputable section

namespace ThresholdCircuits.LowerBounds

open Finset

variable {K A X Y X' Y' ι : Type} [CommRing K] [Ring A] [Algebra K A] {R R' : ℕ}

variable (K) in
/-- `M` is a sum of at most `R` products of a function of `x` and a scalar function of `y`. -/
def LowRank (M : X → Y → A) (R : ℕ) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (a : κ → X → A) (b : κ → Y → K),
    Fintype.card κ ≤ R ∧ ∀ x y, M x y = ∑ i, b i y • a i x

namespace LowRank

variable {M M' : X → Y → A} {f : X → Y → K}

theorem mono : LowRank K M R → R ≤ R' → LowRank K M R'
  | ⟨κ, _, a, b, le, eq⟩, h => ⟨κ, inferInstance, a, b, le.trans h, eq⟩

theorem congr (h : LowRank K M R) (eq : ∀ x y, M' x y = M x y) : LowRank K M' R := by
  rwa [show M' = M from funext fun x => funext (eq x)]

theorem zero : LowRank K (fun (_ : X) (_ : Y) => (0 : A)) 0 :=
  ⟨Fin 0, inferInstance, Fin.elim0, Fin.elim0, by simp, by simp⟩

theorem left (a : X → A) : LowRank K (fun x (_ : Y) => a x) 1 :=
  ⟨Fin 1, inferInstance, fun _ => a, fun _ _ => 1, by simp, by simp⟩

theorem right (b : Y → K) : LowRank K (fun (_ : X) y => b y) 1 :=
  ⟨Fin 1, inferInstance, fun _ _ => 1, fun _ => b, by simp, by simp⟩

theorem const (c : A) : LowRank K (fun (_ : X) (_ : Y) => c) 1 := left _

theorem add : LowRank K M R → LowRank K M' R' → LowRank K (fun x y => M x y + M' x y) (R + R')
  | ⟨κ, _, a, b, le, eq⟩, ⟨κ', _, a', b', le', eq'⟩ =>
    ⟨κ ⊕ κ', inferInstance, Sum.elim a a', Sum.elim b b', by simpa using Nat.add_le_add le le',
      by simp [eq, eq', Fintype.sum_sum_type]⟩

theorem mul : LowRank K M R → LowRank K M' R' → LowRank K (fun x y => M x y * M' x y) (R * R')
  | ⟨κ, _, a, b, le, eq⟩, ⟨κ', _, a', b', le', eq'⟩ =>
    ⟨κ × κ', inferInstance, fun i x => a i.1 x * a' i.2 x, fun i y => b i.1 y * b' i.2 y,
      by simpa using Nat.mul_le_mul le le',
      fun x y => by simp only [eq, eq', Fintype.sum_prod_type, sum_mul_sum, smul_mul_smul_comm]⟩

theorem const_mul (h : LowRank K M R) (c : A) : LowRank K (fun x y => c * M x y) R :=
  ((const c).mul h).mono (one_mul R).le

theorem sub (h : LowRank K M R) (h' : LowRank K M' R') : LowRank K (fun x y => M x y - M' x y) (R + R') :=
  (h.add (h'.const_mul (-1))).congr (by simp [sub_eq_add_neg])

theorem smul_const : LowRank K f R → ∀ c : A, LowRank K (fun x y => f x y • c) R
  | ⟨κ, _, a, b, le, eq⟩, c =>
    ⟨κ, inferInstance, fun i x => a i x • c, b, le, fun x y => by simp only [eq, sum_smul, smul_eq_mul, mul_smul]⟩

theorem smul (h : LowRank K f R) (h' : LowRank K M R') : LowRank K (fun x y => f x y • M x y) (R * R') :=
  ((h.smul_const (1 : A)).mul h').congr (by simp)

theorem comp : LowRank K M R → ∀ (u : X' → X) (v : Y' → Y), LowRank K (fun x y => M (u x) (v y)) R
  | ⟨κ, _, a, b, le, eq⟩, u, v => ⟨κ, inferInstance, fun i x => a i (u x), fun i y => b i (v y), le, fun _ _ => eq _ _⟩

theorem map {K' : Type} [CommRing K'] : LowRank K f R → ∀ φ : K →+* K', LowRank K' (fun x y => φ (f x y)) R
  | ⟨κ, _, a, b, le, eq⟩, φ => ⟨κ, inferInstance, fun i x => φ (a i x), fun i y => φ (b i y), le, by simp [eq]⟩

theorem sum (s : Finset ι) {M : ι → X → Y → A} (h : ∀ i, LowRank K (M i) R) :
    LowRank K (fun x y => ∑ i ∈ s, M i x y) (#s * R) := by
  induction s using Finset.cons_induction with
  | empty => simpa using zero
  | cons i s hi ih => exact (((h i).add ih).congr fun _ _ => sum_cons hi).mono (by rw [card_cons]; linarith)

theorem prod (s : Finset ι) {f : ι → X → Y → K} (h : ∀ i, LowRank K (f i) R) :
    LowRank K (fun x y => ∏ i ∈ s, f i x y) (R ^ #s) := by
  induction s using Finset.cons_induction with
  | empty => simpa using const 1
  | cons i s hi ih => exact (((h i).mul ih).congr fun _ _ => prod_cons hi).mono (by rw [card_cons, pow_succ'])

theorem pow (h : LowRank K f R) (d : ℕ) : LowRank K (fun x y => f x y ^ d) (R ^ d) := by
  simpa using prod (range d) fun _ => h

/-- A polynomial of degree `d`, applied to each entry, raises the rank to about its `d`-th power. -/
theorem polynomial (h : LowRank K f R) (d : ℕ) (c : ℕ → A) :
    LowRank K (fun x y => ∑ i ∈ range (d + 1), f x y ^ i • c i) ((R + 1) ^ d) := by
  induction d generalizing c with
  | zero => simpa using const (c 0)
  | succ d ih =>
    refine (((h.smul (ih fun i => c (i + 1))).add (const (c 0))).congr fun x y => ?_).mono ?_
    · rw [sum_range_succ', smul_sum]
      simp only [pow_succ', mul_smul, pow_zero, one_smul]
    · have := Nat.one_le_pow d (R + 1) R.succ_pos
      rw [pow_succ]; linarith

/-- The same for a polynomial in many functions. -/
theorem of_degree [Fintype ι] {v : X × Y → ι → K} (hv : ∀ i, LowRank K (fun x y => v (x, y) i) R) {d : ℕ}
    {g : X × Y → K} (hg : HasDegreeLEIn v g d) : LowRank K (fun x y => g (x, y)) ((Fintype.card ι * R + 1) ^ d) := by
  classical
  have peel {g d} (hg : HasDegreeLEIn v g d) :
      ∃ (c : K) (q : ι → X × Y → K), (∀ i, HasDegreeLEIn v (q i) (d - 1)) ∧ ∀ p, g p = ∑ i, v p i * q i p + c := by
    refine HasDegreeLEIn.induction (motive := fun g d _ => ∃ (c : K) (q : ι → X × Y → K),
      (∀ i, HasDegreeLEIn v (q i) (d - 1)) ∧ ∀ p, g p = ∑ i, v p i * q i p + c) ?_ ?_ ?_ hg
    · exact fun a _ => ⟨a, fun _ _ => 0, fun _ => .const 0, by simp⟩
    · rintro f g d - - ⟨c, q, hq, eq⟩ ⟨c', q', hq', eq'⟩
      refine ⟨c + c', fun i p => q i p + q' i p, fun i => (hq i).add (hq' i), fun p => ?_⟩
      simp only [eq, eq', mul_add, sum_add_distrib]; ring
    · refine fun f d j hf _ => ⟨0, fun i p => (if i = j then 1 else 0) * f p, fun i => hf.const_mul _, fun p => ?_⟩
      simp [mul_comm]
  induction d generalizing g with
  | zero =>
    obtain ⟨a, ha⟩ := hasDegreeLEIn_zero_iff.1 hg
    exact (const a).congr fun _ _ => ha _
  | succ d ih =>
    obtain ⟨c, q, hq, eq⟩ := peel hg
    refine (((sum univ fun i => (hv i).mul (ih (hq i))).add (const c)).congr fun _ _ => eq _).mono ?_
    have := Nat.one_le_pow d (Fintype.card ι * R + 1) (Nat.succ_pos _)
    rw [pow_succ, card_univ]; linarith

/-- The sum can be padded to exactly `R` terms. -/
theorem exists_fin (h : LowRank K M R) :
    ∃ (a : Fin R → X → A) (b : Fin R → Y → K), ∀ x y, M x y = ∑ i, b i y • a i x := by
  obtain ⟨κ, _, a, b, le, eq⟩ := h
  have e : κ ⊕ Fin (R - Fintype.card κ) ≃ Fin R := Fintype.equivOfCardEq (by simp; omega)
  refine ⟨fun i => Sum.elim a 0 (e.symm i), fun i => Sum.elim b 0 (e.symm i), fun x y => ?_⟩
  rw [← e.sum_comp]
  simp [eq, Fintype.sum_sum_type]

end LowRank

theorem lowRank_iff_rank_le {F : Type} [Field F] [Fintype Y] {L : Matrix X Y F} :
    LowRank F (fun x y => L x y) R ↔ L.rank ≤ R := by
  rw [Matrix.rank_le_iff_exists_sum]
  refine ⟨fun h => ?_, fun ⟨a, b, eq⟩ => ⟨Fin R, inferInstance, a, b, by simp, by simp [eq, mul_comm]⟩⟩
  obtain ⟨a, b, eq⟩ := h.exists_fin
  exact ⟨a, b, by simp [eq, mul_comm]⟩

end ThresholdCircuits.LowerBounds
