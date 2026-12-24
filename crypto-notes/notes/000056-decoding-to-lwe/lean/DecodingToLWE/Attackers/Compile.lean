import DecodingToLWE.Attackers.Steps
import DecodingToLWE.Preliminaries.Reductions.Hardness

/-! # Compiling a program

First fix the random advice of the program, so that it has constants in its place. Its cells can then hold only polynomially many
values, and each rule for building programs has a counterpart for circuits that hold their cells in unary. A call to an attacker
converts its input to binary and its output back. -/

noncomputable section
namespace DecodingToLWE
open Classical Complexity Cryptography

/-- Programs may call any attacker of the kind `𝒜`. A call costs the attacker's size plus that of its input and output. -/
@[reducible] def Attackers.subroutines (𝒜 : Attackers) : Subroutines where
  ops X Y _ _ f c :=
    ∃ (_ : Bits X) (_ : Bits Y) (s t S : ℕ), UnarySize X s ∧ UnarySize Y t ∧ 𝒜.Computes f S ∧ s + t + S < c

variable {𝒜 : Attackers} {X Y Y' ι : Type} [Layout X] [Layout Y] [Layout Y'] {f : X → Law Y} {s t c d S K L N : ℕ}

/-- `f` can be applied, in `c` steps, to any value that a circuit holds in unary. Each step needs `L` values of its own in the
alphabet, which has at most `N` values in all. -/
def Compiles (𝒜 : Attackers) (L N : ℕ) (f : X → Law Y) (c : ℕ) : Prop :=
  WithValues (c * L) fun D => D.card ≤ N →
    ∀ (Z : Type) [Bits Z] [Nonempty Z] (v : Z → X), Unary D 0 v → Yields 𝒜 D (fun z => f (v z)) (c * stepCost N)

namespace Compiles

theorem mono (h : Compiles 𝒜 L N f c) (le : c ≤ d) : Compiles 𝒜 L N f d :=
  WithValues.mono h (Nat.mul_le_mul_right _ le) fun _ h few Z _ _ v hv => (h few Z v hv).mono (Nat.mul_le_mul_right _ le)

/-- Selecting cells is free. -/
theorem wires {g : X → Y} (h : ∀ (D : Alphabet) (Z : Type) [Bits Z] (v : Z → X), Unary D 0 v → Unary D 0 fun z => g (v z)) :
    Compiles 𝒜 L N (fun x => .pure (g x)) 0 := WithValues.none fun D _ Z _ _ v hv => .wires (h D Z v hv)

theorem const (pos : 0 < L) (one : 0 < N) (y : Y) : Compiles 𝒜 L N (fun _ : X => .pure y) (cells Y) :=
  (WithValues.spelt y).mono (Nat.le_mul_of_pos_right _ pos) fun _ spelt few Z _ _ _ _ =>
    .of_unary (Unary.table (s := 0) (v := fun _ : Z => ()) (fun x => .const (() = x)) fun _ => spelt) few
      (by rw [Fintype.card_unit]; exact Nat.mul_le_mul one (by omega))

theorem comp {g : Y → Law Y'} (hf : Compiles 𝒜 L N f c) (hg : Compiles 𝒜 L N g d) :
    Compiles 𝒜 L N (fun x => (f x).bind g) (c + d) := by
  refine (WithValues.and hf hg).mono (Nat.add_mul _ _ _).ge fun D h few Z _ _ v hv => ?_
  obtain ⟨T, _, k, u, runs, unary, same⟩ := h.1 few Z v hv
  have : Nonempty T := (k (Classical.arbitrary Z)).nonempty
  exact ((Yields.after runs (h.2 few _ u unary)).congr fun z => congrArg (Law.bind · g) (same z)).mono (Nat.add_mul _ _ _).ge

theorem pair {g : X → Law Y'} (hf : Compiles 𝒜 L N f c) (hg : Compiles 𝒜 L N g d) :
    Compiles 𝒜 L N (fun x => (f x).prod (g x)) (c + d) :=
  (WithValues.and hf hg).mono (Nat.add_mul _ _ _).ge fun _ h few Z _ _ v hv =>
    ((h.1 few Z v hv).pair (h.2 few Z v hv)).mono (Nat.add_mul _ _ _).ge

theorem array [Fintype ι] {f : ι → X → Law Y} {c : ι → ℕ} (h : ∀ i, Compiles 𝒜 L N (f i) (c i)) :
    Compiles 𝒜 L N (fun x => Law.pi fun i => f i x) (∑ i, c i) :=
  (WithValues.all h).mono (Finset.sum_mul ..).ge fun _ h few Z _ _ v hv =>
    (Yields.array fun i => h i few Z v hv).mono (Finset.sum_mul ..).ge

/-- Reading an array at an index that is part of the input. -/
theorem lookup [Finite ι] :
    Compiles 𝒜 L N (fun p : (ι → Y) × ι => .pure (p.1 p.2)) (cells ι + 1 + Nat.card ι * (cells Y - 1)) := by
  refine WithValues.none fun D few Z _ _ v hv => ?_
  have : Nonempty ι := ⟨(v (Classical.arbitrary Z)).2⟩
  have := Nat.le_mul_of_pos_left (cells Y - 1) (Nat.card_pos (α := ι))
  exact (Yields.of_unary (Unary.lookup (v := fun i z => (v z).1 i) hv.1 hv.2) few (Nat.mul_le_mul few (by omega))).mono
    (Nat.mul_le_mul_right _ (by omega))

/-- A gate. Its possible outputs join the alphabet. -/
theorem gate (h : gates L X Y f c) (tables : L ≤ N) : Compiles 𝒜 L N f c := by
  obtain ⟨_, _, inputs, outputs, narrow, one, cost⟩ := h
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  rw [Nat.card_eq_fintype_card] at inputs outputs
  refine (WithValues.all fun y : Y => .spelt y).mono ?_ fun D spelt few Z _ _ v hv => ?_
  · simpa [mul_comm] using Nat.mul_le_mul (one.trans cost) outputs
  · exact (Yields.gate f hv spelt few (by omega) (by omega) narrow).mono (Nat.mul_le_mul_right _ (by omega))

/-- A call. Write its input in binary, run the attacker, and write the answer in unary. -/
theorem call [Bits X] [Bits Y] (input : UnarySize X s) (output : UnarySize Y t) (attacker : 𝒜.Computes f S) (cost : s + t + S < c)
    (pos : 0 < L) (short : c ≤ N) : Compiles 𝒜 L N f c := by
  refine (output.unary (T := N) (by omega)).mono ((Nat.le_mul_of_pos_right c pos).trans' (by omega))
    fun D unary few Z _ _ v hv => ?_
  have := output.nonempty
  have room : N * 2 ≤ N * (4 * N + 2) := Nat.mul_le_mul_left _ (by omega)
  have run := Attackers.Runs.of_call (input.binary (T := N) (by omega) hv) attacker
  refine ((Yields.after run (.of_unary (unary (Z × Y) _ IsProj.id.snd) few (by omega))).congr fun _ => rfl).mono ?_
  -- The run costs one step, and each cell of the answer one more.
  have := input.len_le
  have := output.len_le
  have := output.cells_le
  have reading : len X * N ≤ N * N := Nat.mul_le_mul_right _ (by omega)
  have step : N * (N + 1) < stepCost N := Nat.lt_succ_of_le (Nat.mul_le_mul_left _ (by omega))
  have total : (cells Y + 1) * stepCost N ≤ c * stepCost N := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.mul_succ] at step
  rw [Nat.succ_mul] at total
  omega

/-- With its input and output in binary, the result is a circuit that calls attackers. -/
theorem runs [Bits X] [Bits Y] (h : Compiles 𝒜 K (K + K * K) f K) (input : UnarySize X s) (output : UnarySize Y t) (two : 2 ≤ K)
    (hs : s ≤ K) (ht : t ≤ K) : 𝒜.Runs f (K ^ 25) := by
  have := input.nonempty
  obtain ⟨D, few, spec⟩ := (input.unary hs).and h
  replace few : D.card ≤ K + K * K := by omega
  obtain ⟨toUnary, compiled⟩ := spec D subset_rfl
  obtain ⟨T, _, k, u, reads, unary, same⟩ := Yields.of_unary (𝒜 := 𝒜) (toUnary X _ .id) few
    ((Nat.mul_comm _ _).le.trans (Nat.mul_le_mul (by omega) (by omega)))
  have : Nonempty T := (k (Classical.arbitrary X)).nonempty
  obtain ⟨_, _, _, _, runs, result, same⟩ :=
    (Yields.after reads (compiled few _ u unary)).congr (g := f) fun x => congrArg (Law.bind · f) (same x)
  have := input.cells_le.trans hs
  have := output.len_le.trans ht
  exact ((runs.bind (.of_circ (output.binary ht result))).congr same).mono (by unfold stepCost; poly)

end Compiles

/-- Every program compiles, once its advice is fixed. -/
theorem Prog.compiles (h : Prog (@attackOps 𝒜.subroutines L) f c) (pos : 0 < L) (tables : L ≤ N) (short : c ≤ N) :
    MixtureOf (Compiles 𝒜 L N · c) f := by
  induction h with
  | prim op =>
    obtain gate | ⟨_, _, _, _, _, input, output, attacker, cost⟩ := op
    · exact .single (Compiles.gate gate tables)
    · exact .single (Compiles.call input output attacker cost pos short)
  | draw μ => exact .draw μ fun y => Compiles.const pos (pos.trans_le tables) y
  | le _ le ih => exact (ih (by omega)).mono fun _ h => Compiles.mono h le
  | comp _ _ first second => exact (first (by omega)).comp (second (by omega)) fun _ _ => Compiles.comp
  | pair _ _ left right => exact (left (by omega)).pair (right (by omega)) fun _ _ => Compiles.pair
  | @array _ _ _ _ _ _ _ c _ ih =>
    have total : ∑ i, c i ≤ ∑ i, (c i + 1) := Finset.sum_le_sum fun _ _ => Nat.le_succ _
    have each (i) : c i ≤ N := (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (total.trans short)
    exact .array (fun i => ih i (each i)) fun _ h => (Compiles.array h).mono total
  | id => exact .single (Compiles.wires fun _ _ _ _ hv => hv)
  | fst => exact .single (Compiles.wires fun _ _ _ _ hv => hv.1)
  | snd => exact .single (Compiles.wires fun _ _ _ _ hv => hv.2)
  | get i => exact .single (Compiles.wires fun _ _ _ _ hv => hv i)
  | lookup => exact .single Compiles.lookup

/-- **A program is a mixture of attackers,** of polynomially larger size. -/
theorem Prog.mixture [Bits X] [Bits Y] (h : Prog (@attackOps 𝒜.subroutines K) f K) (input : UnarySize X s)
    (output : UnarySize Y t) (two : 2 ≤ K) (hs : s ≤ K) (ht : t ≤ K) : MixtureOf (𝒜.Computes · (K ^ 70)) f :=
  have := input.len_le.trans hs
  have := output.len_le.trans ht
  (h.compiles (N := K + K * K) (by omega) (by omega) (by omega)).trans fun _ compiled =>
    (Compiles.runs compiled input output two hs ht).mixture (by poly)

end DecodingToLWE
