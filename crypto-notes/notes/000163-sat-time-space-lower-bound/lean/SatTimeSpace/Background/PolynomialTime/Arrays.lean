import SatTimeSpace.Background.PolynomialTime.Decoding
/-!
# Random access

The code of an array is a complete binary tree. A program finds a bit by moving a pointer down that
tree, in time polynomial in the logarithm of the length.
-/
namespace SatTimeSpace

variable {α : Type} [Enc α]

/-! ## Pointers -/

/-- A pointer to a tree. The tree may be large, and counts for nothing in the size. -/
structure Pointer where
  tree : Tree

namespace Pointer

instance : Enc Pointer := ⟨tree, fun _ => 0⟩

def hd (p : Pointer) : Pointer := ⟨p.tree.left⟩

def tl (p : Pointer) : Pointer := ⟨p.tree.right⟩

def IsNil (p : Pointer) : Prop := p.tree = .nil

/-- Go down one level, as the lowest bit of `i` says. -/
def down (p : Pointer) (i : ℕ) : Pointer := if i % 2 = 0 then p.hd else p.tl

/-- Go down `k` levels. -/
def follow (p : Pointer) (i : ℕ) : (k : ℕ) → Pointer
  | 0 => p
  | k + 1 => (p.down i).follow (i / 2) k

theorem down_full (d : ℕ) (f : ℕ → Bool) (i : ℕ) :
    down ⟨full (d + 1) f⟩ i = ⟨full d fun j => f (2 * j + i % 2)⟩ := by
  rcases Nat.mod_two_eq_zero_or_one i with parity | parity <;> rw [down, parity] <;> rfl

theorem follow_full (d : ℕ) (f : ℕ → Bool) (i : ℕ) (hi : i < 2 ^ d) :
    follow ⟨full d f⟩ i d = ⟨enc (f i)⟩ := by
  induction d generalizing f i with
  | zero => rw [Nat.lt_one_iff.1 hi]; rfl
  | succ d ih => rw [follow, down_full, ih _ _ (by omega), Nat.div_add_mod]

variable {p : α → Pointer} {i k : α → ℕ}

@[pt] theorem hd_pt (hp : PolyTime p) : PolyTime fun x => (p x).hd :=
  hp.of_hd (fun _ => rfl) (Poly.const (c := 0))

@[pt] theorem tl_pt (hp : PolyTime p) : PolyTime fun x => (p x).tl :=
  hp.of_tl (fun _ => rfl) (Poly.const (c := 0))

@[pt] theorem isNil_pt (hp : PolyTime p) : PolyPred fun x => (p x).IsNil := .enc_eq_nil hp

@[pt] theorem follow_pt (hp : PolyTime p) (hi : PolyTime i) (hk : Small k) :
    PolyTime fun x => (p x).follow (i x) (k x) := by
  let round (z : Pointer × ℕ) := (z.1.down z.2, z.2 / 2)
  have state (k p i) : (round^[k] (p, i)).1 = p.follow i k ∧ (round^[k] (p, i)).2 ≤ i := by
    induction k generalizing p i with
    | zero => exact ⟨rfl, le_rfl⟩
    | succ k ih => exact (ih _ _).imp_right fun le => le.trans (Nat.div_le_self _ _)
  suffices loop : PolyTime fun x => round^[k x] (p x, i x) from
    loop.fst.congr fun x => (state ..).1.symm
  refine PolyTime.iterate (f := fun _ => round) (B := fun x => 0 + 2 * sz (i x) + 1)
    (by dsimp only [round, down]; pt) (by pt) hk (Small.poly (by pt)) fun x k _ => ?_
  exact Nat.succ_le_succ (Nat.add_le_add_left (sz_nat_mono (state ..).2) 0)

end Pointer

/-! ## Arrays -/

variable {A : α → BitArray} {i j S : α → ℕ}

/-- The code of an array is that of its depth and a pointer to its tree. -/
theorem PolyTime.unpack (hA : PolyTime A) :
    PolyTime fun x => (Unary.mk (A x).logLength, Pointer.mk (full (A x).logLength (A x).bit)) :=
  hA.of_enc (fun _ => rfl) hA.poly

@[pt] theorem Small.logLength (hA : PolyTime A) : Small fun x => (A x).logLength :=
  val hA.unpack.fst

@[pt] theorem PolyTime.bit (hA : PolyTime A) (hi : PolyTime i) : PolyTime fun x => (A x).bit (i x) := by
  have inside : PolyPred fun x => i x < 2 ^ (A x).logLength := by pt
  have leaf := Pointer.follow_pt hA.unpack.snd hi (.logLength hA)
  refine PolyTime.congr (inside.and (Pointer.isNil_pt leaf).not) fun x => ?_
  rw [Bool.eq_iff_iff, @decide_eq_true_iff _ (_)]
  by_cases inside : i x < 2 ^ (A x).logLength
  · simp only [Pointer.follow_full (A x).logLength (A x).bit (i x) inside]
    cases (A x).bit (i x) <;> simp [inside, Pointer.IsNil, enc]
  · simp [inside, (A x).out _ (Nat.le_of_not_lt inside)]

@[pt] theorem PolyTime.row {σ : Type} [Enc σ] [Data σ] (hA : PolyTime A) (hS : Small S)
    (hj : PolyTime j) : PolyTime fun x => ((A x).row (S x) (j x) : σ) := by
  unfold BitArray.row; pt

@[pt] protected theorem Small.rowDepth (hj : Small j) (hS : PolyTime S) :
    Small fun x => rowDepth (j x) (S x) := by
  unfold rowDepth; pt

/-! ## Recognizing the tree of an array

A program that has guessed a tree checks its paths one by one. -/

/-- The path of the index `i` has `d` branchings and ends in the code of a bit. -/
def Pointer.HasPath (p : Pointer) (d i : ℕ) : Prop :=
  (∀ k < d, ¬ (p.follow i k).IsNil) ∧ (p.follow i d).hd.IsNil ∧ (p.follow i d).tl.IsNil

@[pt] theorem Pointer.hasPath_pt {p : α → Pointer} {d : α → ℕ} (hp : PolyTime p) (hd : Small d)
    (hi : PolyTime i) : PolyPred fun x => (p x).HasPath (d x) (i x) := by
  have branches : PolyPred fun x => ∀ k < d x, ¬ ((p x).follow (i x) (min k (d x))).IsNil := by pt
  refine PolyPred.and (branches.congr fun x => ?_) (by pt)
  simp +contextual only [Nat.min_eq_left, le_of_lt]

theorem Pointer.hasPath_succ {p : Pointer} {d i : ℕ} :
    p.HasPath (d + 1) i ↔ ¬ p.IsNil ∧ (p.down i).HasPath d (i / 2) := by
  simp only [HasPath, Nat.forall_lt_succ_left, follow, and_assoc]

theorem hasPath_full (d : ℕ) (f : ℕ → Bool) (i : ℕ) : Pointer.HasPath ⟨full d f⟩ d i := by
  induction d generalizing f i with
  | zero => rw [full]; cases f 0 <;> exact ⟨nofun, rfl, rfl⟩
  | succ d ih => rw [Pointer.hasPath_succ, Pointer.down_full]; exact ⟨nofun, ih _ _⟩

theorem exists_array {d : ℕ} {t : Tree} (paths : ∀ i < 2 ^ d, Pointer.HasPath ⟨t⟩ d i) :
    ∃ f : ℕ → Bool, (∀ i, 2 ^ d ≤ i → f i = false) ∧ t = full d f := by
  induction d generalizing t with
  | zero =>
    obtain ⟨-, left, right⟩ := paths 0 (by decide)
    rcases t with _ | ⟨_, a, b⟩
    · exact ⟨fun _ => false, fun _ _ => rfl, rfl⟩
    obtain rfl : a = .nil := left
    obtain rfl : b = .nil := right
    exact ⟨fun i => decide (i = 0), fun i hi => decide_eq_false (by omega), rfl⟩
  | succ d ih =>
    simp only [Pointer.hasPath_succ] at paths
    rcases t with _ | ⟨_, a, b⟩
    · exact absurd rfl (paths 0 (Nat.two_pow_pos _)).1
    have half (i : ℕ) : (2 * i + 1) / 2 = i := by omega
    obtain ⟨even, evenBeyond, rfl⟩ := ih (t := a) fun i hi => by
      simpa [Pointer.down, Pointer.hd] using (paths (2 * i) (by omega)).2
    obtain ⟨odd, oddBeyond, rfl⟩ := ih (t := b) fun i hi => by
      simpa [Pointer.down, Pointer.tl, half] using (paths (2 * i + 1) (by omega)).2
    refine ⟨fun i => if i % 2 = 0 then even (i / 2) else odd (i / 2), fun i hi => ?_,
      by simp [full, half]⟩
    simp [evenBeyond (i / 2) (by omega), oddBeyond (i / 2) (by omega)]

theorem numNodes_full (d : ℕ) (f : ℕ → Bool) : (full d f).numNodes < 2 * 2 ^ d := by
  induction d generalizing f with
  | zero => rw [full]; cases f 0 <;> decide
  | succ d ih =>
    have := ih fun i => f (2 * i)
    have := ih fun i => f (2 * i + 1)
    rw [full, BinaryTree.numNodes]; omega

end SatTimeSpace
