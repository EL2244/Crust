import DecodingToLWE.Preliminaries.Programs.Rules

/-! # The cost of arithmetic

The rules for ring elements, vectors and matrices, when each ring operation has cost one, and for sums in an abelian group. -/

noncomputable section
namespace DecodingToLWE
open Classical Matrix
open Fintype (card)
variable {B : Prims} {X Y Z W : Type} [Layout X] [Layout Y] [Layout Z] [Layout W] {c d e : ℕ}

/-- Proves an inequality between costs. -/
macro "cost" : tactic => `(tactic| (
  try simp only [cells_atom, cells_prod, cells_array, cells_matrix, Finset.card_univ, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_unit, Nat.card_eq_fintype_card,
    Nat.sub_self, mul_zero, add_zero]
  first | omega | (ring_nf; first | done | omega) | nlinarith))

/-! ## Ring elements -/

section
variable {R : Type} [Ring R] [Finite R] [Arith B R] {l m n : Type} [Fintype l] [Fintype m] [Fintype n]

theorem Fn.add {f g : X → R} (hf : Fn B f c) (hg : Fn B g d) : Fn B (fun x => f x + g x) (c + d + 1) :=
  Prog.call Arith.add (hf.pair hg)

theorem Fn.sub {f g : X → R} (hf : Fn B f c) (hg : Fn B g d) : Fn B (fun x => f x - g x) (c + d + 1) :=
  Prog.call Arith.sub (hf.pair hg)

theorem Fn.mul {f g : X → R} (hf : Fn B f c) (hg : Fn B g d) : Fn B (fun x => f x * g x) (c + d + 1) :=
  Prog.call Arith.mul (hf.pair hg)

theorem Fn.neg {f : X → R} (hf : Fn B f c) : Fn B (fun x => - f x) (c + 2) :=
  Fn.congr (((Fn.const (y := 0)).sub hf).le (by simp; omega)) (by simp)

theorem Fn.eq {f g : X → R} [∀ x, Decidable (f x = g x)] (hf : Fn B f c) (hg : Fn B g d) :
    Fn B (fun x => decide (f x = g x)) (c + d + 1) :=
  (Prog.call Arith.eq (hf.pair hg)).congr fun x => by by_cases h : f x = g x <;> simp [h]

theorem Fn.sum {ι : Type} {s : Finset ι} {f : X → ι → R} (h : ∀ i, Fn B (fun x => f x i) c) :
    Fn B (fun x => ∑ i ∈ s, f x i) (s.card * (c + 1) + 1) := by
  induction s using Finset.induction_on with
  | empty => exact Fn.congr ((Fn.const (y := 0)).le (by simp)) (by simp)
  | insert a s ha ih =>
    exact Fn.congr (((h a).add ih).le (by rw [Finset.card_insert_of_notMem ha]; nlinarith))
      fun _ => Finset.sum_insert ha

/-! ## Vectors and matrices -/

/-- An operation is applied to two results, each of which is computed only once. -/
theorem Fn.op₂ {k : ℕ} (op : Y → Z → W) (h : Fn B (fun p : Y × Z => op p.1 p.2) k) {f : X → Y} {g : X → Z}
    (hf : Fn B f c) (hg : Fn B g d) : Fn B (fun x => op (f x) (g x)) (c + d + k) := Prog.call h (hf.pair hg)

theorem Fn.entry {m n : Type} [Finite m] [Finite n] {f : X → Matrix m n Y} {i j} (h : Fn B f c) :
    Fn B (fun x => f x i j) c := Fn.get (Fn.get (Y := n → Y) h)

theorem Fn.row {m n : Type} [Finite m] [Finite n] {f : X → Matrix m n Y} {i} (h : Fn B f c) :
    Fn B (fun x => f x i) c := Fn.get (Y := n → Y) h

theorem Fn.of {m n : Type} [Finite m] [Finite n] {f : X → m → n → Y} (h : Fn B f c) :
    Fn B (fun x => Matrix.of (f x)) c := h

theorem Fn.matrix {f : X → Matrix m n Y} (h : ∀ i j, Fn B (fun x => f x i j) c) :
    Fn B f (card m * (card n * (c + 1) + 1)) := Fn.array (Y := n → Y) fun i => Fn.array fun j => h i j

theorem Fn.addVec {f g : X → n → R} (hf : Fn B f c) (hg : Fn B g d) : Fn B (fun x => f x + g x) (c + d + card n * 2) :=
  Fn.op₂ (· + ·) (Fn.array fun _ => Fn.id.fst.get.add Fn.id.snd.get) hf hg

theorem Fn.subVec {f g : X → n → R} (hf : Fn B f c) (hg : Fn B g d) : Fn B (fun x => f x - g x) (c + d + card n * 2) :=
  Fn.op₂ (· - ·) (Fn.array fun _ => Fn.id.fst.get.sub Fn.id.snd.get) hf hg

theorem Fn.mulVecs {f g : X → n → R} (hf : Fn B f c) (hg : Fn B g d) : Fn B (fun x => f x * g x) (c + d + card n * 2) :=
  Fn.op₂ (· * ·) (Fn.array fun _ => Fn.id.fst.get.mul Fn.id.snd.get) hf hg

theorem Fn.negVec {f : X → n → R} (hf : Fn B f c) : Fn B (fun x => - f x) (c + card n * 3) :=
  Prog.call (g := fun v : n → R => pure (-v)) (Fn.array fun _ => Fn.id.get.neg) hf

theorem Fn.smulVec {f : X → R} {g : X → n → R} (hf : Fn B f c) (hg : Fn B g d) :
    Fn B (fun x => f x • g x) (c + d + card n * 2) :=
  Fn.op₂ (· • ·) (Fn.array fun _ => Fn.id.fst.mul Fn.id.snd.get) hf hg

theorem Fn.sumVec {ι : Type} {s : Finset ι} {f : X → ι → n → R} (h : ∀ i, Fn B (fun x => f x i) c) :
    Fn B (fun x => ∑ i ∈ s, f x i) (s.card * (c + card n * 2) + card n) := by
  induction s using Finset.induction_on with
  | empty => exact Fn.congr ((Fn.const (y := 0)).le (by simp)) (by simp)
  | insert a s ha ih =>
    exact Fn.congr (((h a).addVec ih).le (by rw [Finset.card_insert_of_notMem ha]; exact le_of_eq (by ring)))
      fun _ => Finset.sum_insert ha

theorem Fn.eqVec {f g : X → n → R} [∀ x, Decidable (f x = g x)] (hf : Fn B f c) (hg : Fn B g d) :
    Fn B (fun x => decide (f x = g x)) (c + d + (card n * 6 + 1)) := by
  have h := Fn.forall_mem (B := B) (P := fun (p : (n → R) × (n → R)) i => p.1 i = p.2 i) Finset.univ
    fun _ => Fn.eq Fn.id.fst.get Fn.id.snd.get
  refine ((Prog.call₂ h hf hg).le (by simp)).congr fun x => congrArg pure (decide_eq_decide.2 ?_)
  simp [funext_iff]

theorem Fn.dot {f g : X → n → R} (hf : Fn B f c) (hg : Fn B g d) :
    Fn B (fun x => f x ⬝ᵥ g x) (c + d + (card n * 2 + 1)) :=
  Fn.op₂ (· ⬝ᵥ ·) (Fn.sum (c := 1) (s := Finset.univ) (f := fun (p : (n → R) × (n → R)) i => p.1 i * p.2 i) fun _ =>
    Fn.id.fst.get.mul Fn.id.snd.get) hf hg

theorem Fn.mulVec {f : X → Matrix m n R} {g : X → n → R} (hf : Fn B f c) (hg : Fn B g d) :
    Fn B (fun x => f x *ᵥ g x) (c + d + card m * (card n * 2 + 2)) :=
  Fn.op₂ (· *ᵥ ·) (Fn.array (c := card n * 2 + 1) fun i =>
    Fn.sum (c := 1) (s := Finset.univ) (f := fun (p : Matrix m n R × (n → R)) j => p.1 i j * p.2 j) fun _ =>
      Fn.id.fst.entry.mul Fn.id.snd.get) hf hg

theorem Fn.vecMul {f : X → m → R} {g : X → Matrix m n R} (hf : Fn B f c) (hg : Fn B g d) :
    Fn B (fun x => f x ᵥ* g x) (c + d + card n * (card m * 2 + 2)) :=
  Fn.op₂ (· ᵥ* ·) (Fn.array (c := card m * 2 + 1) fun i =>
    Fn.sum (c := 1) (s := Finset.univ) (f := fun (p : (m → R) × Matrix m n R) j => p.1 j * p.2 j i) fun _ =>
      Fn.id.fst.get.mul Fn.id.snd.entry) hf hg

theorem Fn.addMat {f g : X → Matrix m n R} (hf : Fn B f c) (hg : Fn B g d) :
    Fn B (fun x => f x + g x) (c + d + card m * (card n * 2 + 1)) :=
  Fn.op₂ (· + ·) (Fn.matrix fun _ _ => Fn.id.fst.entry.add Fn.id.snd.entry) hf hg

theorem Fn.subMat {f g : X → Matrix m n R} (hf : Fn B f c) (hg : Fn B g d) :
    Fn B (fun x => f x - g x) (c + d + card m * (card n * 2 + 1)) :=
  Fn.op₂ (· - ·) (Fn.matrix fun _ _ => Fn.id.fst.entry.sub Fn.id.snd.entry) hf hg

theorem Fn.negMat {f : X → Matrix m n R} (hf : Fn B f c) : Fn B (fun x => - f x) (c + card m * (card n * 3 + 1)) :=
  Prog.call (g := fun A : Matrix m n R => pure (-A)) (Fn.matrix fun _ _ => Fn.id.entry.neg) hf

theorem Fn.mulMat {f : X → Matrix l m R} {g : X → Matrix m n R} (hf : Fn B f c) (hg : Fn B g d) :
    Fn B (fun x => f x * g x) (c + d + card l * (card n * (card m * 2 + 2) + 1)) :=
  Fn.op₂ (· * ·) (Fn.matrix (c := card m * 2 + 1) fun i k =>
    Fn.sum (c := 1) (s := Finset.univ) (f := fun (p : Matrix l m R × Matrix m n R) j => p.1 i j * p.2 j k) fun _ =>
      Fn.id.fst.entry.mul Fn.id.snd.entry) hf hg

theorem Fn.transpose {f : X → Matrix m n Y} (hf : Fn B f c) : Fn B (fun x => (f x)ᵀ) (c + card n * (card m * 1 + 1)) :=
  Prog.call (g := fun A : Matrix m n Y => pure Aᵀ) (Fn.matrix fun _ _ => Fn.id.entry) hf

theorem Fn.submatrix {m' n' : Type} [Finite m'] [Finite n'] {f : X → Matrix m' n' Y} {r : m → m'} {s : n → n'}
    (hf : Fn B f c) : Fn B (fun x => (f x).submatrix r s) (c + card m * (card n * 1 + 1)) :=
  Prog.call (g := fun A : Matrix m' n' Y => pure (A.submatrix r s)) (Fn.matrix fun _ _ => Fn.id.entry) hf

end

/-! ## Abelian groups -/

/-- An element of `G` has at most `c` cells, and addition and subtraction have cost `c`. -/
structure Adds (G : Type) [AddCommGroup G] (B : Prims) [Layout G] (c : ℕ) : Prop where
  add : Fn B (fun p : G × G => p.1 + p.2) c
  sub : Fn B (fun p : G × G => p.1 - p.2) c
  size : cells G ≤ c

namespace Adds
variable {G K : Type} [AddCommGroup G] [Layout G] [AddCommGroup K] [Layout K] (h : Adds G B c) {f g : X → G}
include h

theorem le (k : c ≤ d) : Adds G B d := ⟨h.add.le k, h.sub.le k, h.size.trans k⟩

theorem fnConst (y : G) : Fn B (fun _ : X => y) c := Fn.const.le h.size

theorem fnAdd (hf : Fn B f d) (hg : Fn B g e) : Fn B (fun x => f x + g x) (d + e + c) := Fn.op₂ (· + ·) h.add hf hg

theorem fnSub (hf : Fn B f d) (hg : Fn B g e) : Fn B (fun x => f x - g x) (d + e + c) := Fn.op₂ (· - ·) h.sub hf hg

theorem fnSum {ι : Type} (s : Finset ι) {f : X → ι → G} (k : ∀ i, Fn B (fun x => f x i) d) :
    Fn B (fun x => ∑ i ∈ s, f x i) (s.card * (d + c) + c) := by
  induction s using Finset.induction_on with
  | empty => exact Fn.congr ((h.fnConst 0).le (by simp)) (by simp)
  | insert a s ha ih =>
    exact Fn.congr ((h.fnAdd (k a) ih).le (by rw [Finset.card_insert_of_notMem ha]; exact le_of_eq (by ring)))
      fun _ => Finset.sum_insert ha

protected theorem total (I : Type) [Fintype I] : Fn B (fun v : I → G => ∑ i, v i) (card I * c + c) :=
  (h.fnSum (f := fun (v : I → G) i => v i) Finset.univ fun _ => Fn.id.get).le (by simp)

/-- The sum of one chosen entry from each list. -/
theorem chosen (I J : Type) [Fintype I] [Fintype J] :
    Fn B (fun p : (I × J → G) × (I → J) => ∑ i, p.1 (i, p.2 i)) (card I * (card J * c + card J + 2 + c) + c) :=
  h.fnSum (f := fun (p : (I × J → G) × (I → J)) i => p.1 (i, p.2 i)) Finset.univ fun i =>
    (Fn.lookupWide (f := fun (p : (I × J → G) × (I → J)) j => p.1 (i, j)) (g := fun p => p.2 i)
      (Fn.array (c := 0) fun _ => Fn.id.fst.get) Fn.id.snd.get).le (by
        have := Nat.mul_le_mul_left (card J) h.size
        simp only [cells_atom]; omega)

theorem array (r : Type) [Fintype r] : Adds (r → G) B (card r * (c + 1)) where
  add := Fn.array fun _ => (h.fnAdd Fn.id.fst.get Fn.id.snd.get).le (by omega)
  sub := Fn.array fun _ => (h.fnSub Fn.id.fst.get Fn.id.snd.get).le (by omega)
  size := by rw [cells_array]; exact Nat.mul_le_mul_left _ (h.size.trans c.le_succ)

theorem prod (k : Adds K B d) : Adds (G × K) B (c + d) where
  add := ((h.fnAdd Fn.id.fst.fst Fn.id.snd.fst).pair (k.fnAdd Fn.id.fst.snd Fn.id.snd.snd)).le (by omega)
  sub := ((h.fnSub Fn.id.fst.fst Fn.id.snd.fst).pair (k.fnSub Fn.id.fst.snd Fn.id.snd.snd)).le (by omega)
  size := Nat.add_le_add h.size k.size

end Adds

theorem Adds.ring (B : Prims) (R : Type) [Ring R] [Finite R] [Arith B R] : Adds R B 1 := ⟨Arith.add, Arith.sub, le_rfl⟩

theorem Adds.vec (B : Prims) (R r : Type) [Ring R] [Finite R] [Arith B R] [Fintype r] : Adds (r → R) B (2 * card r) :=
  ((Adds.ring B R).array r).le (by omega)

end DecodingToLWE
