import Shared.Complexity.Definitions.BranchingProgram
import Shared.Complexity.Boolean.Formula

/-!
# Barrington's theorem

A circuit of depth `d` is computed by a permutation branching program of width 5 and length `4 ^ d`. This holds even over
the full binary basis: the induction treats five-cycles, three-cycles and double transpositions together, and then XOR,
like AND, is a product of four programs of the level below. The instructions are any permutations of five points. For other
groups see `BarringtonGroups`. The converse, from programs to circuits, is not proved here.
-/

noncomputable section

namespace Complexity

variable {ι G : Type} [Group G] {Φ Ψ : (ι → Bool) → G} {m n : ℕ}

namespace HasGroupProgram

theorem congr (h : HasGroupProgram Φ n) (eq : ∀ x, Ψ x = Φ x) : HasGroupProgram Ψ n := (funext eq : Ψ = Φ) ▸ h

theorem single (i : ι) (g : Bool → G) : HasGroupProgram (fun x => g (x i)) 1 := ⟨[(i, g)], rfl, by simp⟩

theorem mul (hΦ : HasGroupProgram Φ m) (hΨ : HasGroupProgram Ψ n) : HasGroupProgram (fun x => Φ x * Ψ x) (m + n) :=
  let ⟨A, a, hA⟩ := hΦ
  let ⟨B, b, hB⟩ := hΨ
  ⟨A ++ B, by simp [a, b], fun x => by rw [List.map_append, List.prod_append, hA, hB]⟩

theorem mono [Nonempty ι] (h : HasGroupProgram Φ m) (le : m ≤ n) : HasGroupProgram Φ n := by
  induction n, le using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact (ih.mul (single (Classical.arbitrary ι) fun _ => 1)).congr (by simp)

theorem map {H : Type} [Group H] (φ : G →* H) (h : HasGroupProgram Φ n) : HasGroupProgram (fun x => φ (Φ x)) n :=
  let ⟨B, b, hB⟩ := h
  ⟨B.map fun l => (l.1, fun v => φ (l.2 v)), by simpa using b, fun x => by
    simp only [← hB, map_list_prod, List.map_map]; rfl⟩

/-- Constants at the two ends are absorbed into the instructions. -/
theorem const_mul_const (h : HasGroupProgram Φ n) (pos : 0 < n) (a b : G) : HasGroupProgram (fun x => a * Φ x * b) n := by
  obtain ⟨_ | ⟨l, B⟩, length, hB⟩ := h.map (.mk' (fun g => b⁻¹ * g * b) (by simp [mul_assoc]))
  · exact absurd length pos.ne
  · refine ⟨(l.1, fun v => a * b * l.2 v) :: B, length, fun x => ?_⟩
    have : l.2 (x l.1) * (B.map fun l => l.2 (x l.1)).prod = b⁻¹ * Φ x * b := List.prod_cons.symm.trans (hB x)
    simp [mul_assoc, this]

/-- A program over permutations is an oblivious branching program, read from right to left. -/
theorem exists_oblivious {S : Type} {Φ : (ι → Bool) → Equiv.Perm S} (h : HasGroupProgram Φ n) :
    ∃ B : ObliviousProgram ι S, B.length = n ∧ B.IsPermutation ∧ ∀ x s, B.run x s = Φ x s := by
  obtain ⟨B, length, hB⟩ := h
  refine ⟨(B.map fun l : ι × (Bool → Equiv.Perm S) => (l.1, fun v s => l.2 v s)).reverse, by simpa using length,
    fun l hl v => ?_, fun x s => ?_⟩
  · obtain ⟨l, -, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hl)
    exact (l.2 v).injective
  · rw [← hB, ObliviousProgram.run, List.foldl_reverse]
    clear hB length
    induction B with
    | nil => rfl
    | cons l B ih => simp [ih]

end HasGroupProgram

namespace Barrington

/-- The permutation of five points with a given table. -/
def perm (f : Fin 5 → Fin 5)
    (h : ∀ i, ((List.finRange 5).find? (f · = f i)).getD 0 = i ∧ f (((List.finRange 5).find? (f · = i)).getD 0) = i := by decide) :
    Equiv.Perm (Fin 5) := ⟨f, fun i => ((List.finRange 5).find? (f · = i)).getD 0, fun i => (h i).1, fun i => (h i).2⟩

/-- A five-cycle, a three-cycle and a double transposition. -/
def shape : Fin 3 → Equiv.Perm (Fin 5) := ![perm ![1, 2, 3, 4, 0], perm ![1, 2, 0, 3, 4], perm ![1, 0, 3, 2, 4]]

/-- The bit `v`, written as a permutation: `shape c` for 1 and the identity for 0. -/
def code (c : Fin 3) (v : Bool) : Equiv.Perm (Fin 5) := bif v then shape c else 1

/-- Each code of `op u v` is a product of conjugates of codes of `u`, `v`, `u` and `v`. -/
def FourFactors (op : Bool → Bool → Bool) : Prop := ∀ c, ∃ (c' : Fin 3) (p : Fin 4 → Equiv.Perm (Fin 5)), ∀ u v s,
  code c (op u v) s = (p 0 * code c' u * (p 0)⁻¹ * (p 1 * code c' v * (p 1)⁻¹) * (p 2 * code c' u * (p 2)⁻¹) *
    (p 3 * code c' v * (p 3)⁻¹)) s

theorem fourFactors_and : FourFactors (· && ·)
  | 0 => ⟨0, ![perm ![0, 2, 1, 4, 3], perm ![0, 1, 4, 2, 3], perm ![0, 3, 4, 1, 2], perm ![0, 3, 2, 4, 1]], by decide +kernel⟩
  | 1 => ⟨1, ![perm ![0, 1, 3, 2, 4], perm ![0, 2, 4, 1, 3], perm ![0, 3, 1, 2, 4], perm ![0, 4, 2, 1, 3]], by decide +kernel⟩
  | 2 => ⟨1, ![perm ![0, 1, 2, 3, 4], perm ![0, 1, 3, 2, 4], perm ![0, 2, 1, 3, 4], perm ![0, 3, 1, 2, 4]], by decide +kernel⟩

theorem fourFactors_xor : FourFactors (· ^^ ·)
  | 0 => ⟨2, ![perm ![0, 1, 2, 4, 3], perm ![0, 1, 2, 4, 3], perm ![1, 4, 2, 3, 0], perm ![1, 4, 2, 3, 0]], by decide +kernel⟩
  | 1 => ⟨2, ![perm ![0, 1, 3, 4, 2], perm ![0, 1, 3, 4, 2], perm ![1, 2, 3, 4, 0], perm ![1, 2, 3, 4, 0]], by decide +kernel⟩
  | 2 => ⟨2, ![perm ![0, 2, 1, 3, 4], perm ![0, 2, 1, 3, 4], perm ![0, 3, 1, 2, 4], perm ![0, 3, 1, 2, 4]], by decide +kernel⟩

/-- Each code of `f` has a program of length `4 ^ d`. -/
def Computes (d : ℕ) (f : (ι → Bool) → Bool) : Prop := ∀ c, HasGroupProgram (fun x => code c (f x)) (4 ^ d)

variable [Nonempty ι] {f g : (ι → Bool) → Bool} {d : ℕ}

theorem computes_literal (i : ι) (φ : Bool → Bool) : Computes d fun x => φ (x i) := fun c =>
  (HasGroupProgram.single i fun v => code c (φ v)).mono (Nat.pow_pos (by omega))

theorem computes_const (b : Bool) : Computes d fun _ : ι → Bool => b := computes_literal (Classical.arbitrary ι) fun _ => b

/-- A negation is free, because each shape is conjugate to its inverse. -/
theorem Computes.map (h : Computes d f) (φ : Bool → Bool) : Computes d fun x => φ (f x) := by
  cases h0 : φ false <;> cases h1 : φ true
  · exact fun c => (computes_const false c).congr fun x => by dsimp only; cases f x <;> simp only [h0, h1]
  · exact fun c => (h c).congr fun x => by dsimp only; cases f x <;> simp only [h0, h1]
  · let p : Fin 3 → Equiv.Perm (Fin 5) := ![perm ![0, 4, 3, 2, 1], perm ![0, 2, 1, 3, 4], 1]
    have flip : ∀ c v s, code c (!v) s = (p c * code c v * ((p c)⁻¹ * shape c)) s := by decide +kernel
    exact fun c => ((h c).const_mul_const (Nat.pow_pos (by omega)) _ _).congr fun x =>
      Eq.trans (by dsimp only; cases f x <;> simp [h0, h1]) (Equiv.ext (flip c (f x)))
  · exact fun c => (computes_const true c).congr fun x => by dsimp only; cases f x <;> simp only [h0, h1]

theorem Computes.of_fourFactors {op : Bool → Bool → Bool} (four : FourFactors op) (hf : Computes d f) (hg : Computes d g) :
    Computes (d + 1) fun x => op (f x) (g x) := fun c => by
  obtain ⟨c', p, eq⟩ := four c
  have conj {f : (ι → Bool) → Bool} (h : Computes d f) (j) := (h c').const_mul_const (Nat.pow_pos (by omega)) (p j) (p j)⁻¹
  exact (((((conj hf 0).mul (conj hg 1)).mul (conj hf 2)).mul (conj hg 3)).mono (by omega)).congr fun x => Equiv.ext (eq _ _)

theorem Computes.op (op : Bool → Bool → Bool) (hf : Computes d f) (hg : Computes d g) :
    Computes (d + 1) fun x => op (f x) (g x) := by
  have : (∃ a b c, ∀ u v, op u v = (c ^^ ((a ^^ u) && (b ^^ v)))) ∨ ∃ a b c, ∀ u v, op u v = (c ^^ ((a && u) ^^ (b && v))) := by
    simp only [Bool.forall_bool]
    generalize op false false = p, op false true = q, op true false = r, op true true = s
    revert p q r s
    decide
  rcases this with ⟨a, b, c, eq⟩ | ⟨a, b, c, eq⟩ <;> simp only [eq]
  exacts [(of_fourFactors fourFactors_and (hf.map (a ^^ ·)) (hg.map (b ^^ ·))).map (c ^^ ·),
    (of_fourFactors fourFactors_xor (hf.map (a && ·)) (hg.map (b && ·))).map (c ^^ ·)]

end Barrington

/-- The five-cycle `s ↦ s + 1`. -/
def fiveCycle : Equiv.Perm (Fin 5) := Barrington.shape 0

@[simp] theorem fiveCycle_apply : ∀ s, fiveCycle s = s + 1 := by decide

variable [Nonempty ι] {f : (ι → Bool) → Bool} {s d L : ℕ}

open Barrington in
/-- **Barrington's theorem**, for circuits. Another five-cycle is obtained from `const_mul_const`. -/
theorem InSizeDepth.barrington (h : InSizeDepth .binary f s d) : HasGroupProgram (fun x => bif f x then fiveCycle else 1) (4 ^ d) :=
  h.binary_induction (P := Computes) (fun _ i => computes_literal i id) (fun _ => computes_const)
    (fun _ op _ _ => Computes.op op) 0

open Barrington in
/-- **Barrington's theorem**, for formulas. -/
theorem InFormula.barrington (h : InFormula f L d) : HasGroupProgram (fun x => bif f x then fiveCycle else 1) (4 ^ d) := by
  obtain ⟨F, -, depth, rfl⟩ := h
  suffices Computes d F.eval from this 0
  induction F generalizing d with
  | const b => exact computes_const b
  | lit i b => exact computes_literal i (· == b)
  | and _ _ a b | or _ _ a b =>
    simp only [DeMorganFormula.depth] at depth
    obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    exact Computes.op _ (a (by omega)) (b (by omega))

/-- **Barrington's theorem**, as a branching program of width 5 that adds `f x` to its state. -/
theorem InSizeDepth.exists_obliviousProgram (h : InSizeDepth .binary f s d) : ∃ B : ObliviousProgram ι (Fin 5),
    B.length = 4 ^ d ∧ B.IsPermutation ∧ ∀ x q, B.run x q = if f x then q + 1 else q :=
  let ⟨B, length, perm, run⟩ := h.barrington.exists_oblivious
  ⟨B, length, perm, fun x q => by rw [run]; cases f x <;> simp⟩

end Complexity
